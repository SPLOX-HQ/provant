import Glue
/-
The entry points of the library build: the core linked into the Go host as a C library (cgo). `call`
is `app <cmd>` for one command: what it prints on stdout, or an IO error carrying the usage line it
prints on stderr when it exits 2. `load`, `unload` and every `*_h` command are lines of
`app session` instead, against the one handle registry of this process (Glue.registry): the answer
is what the session writes for the line, a JSON string line read back as its string. A stream
session is `app stream` one line at a time: `streamOpen` takes the first line, `streamStep` every
later one (a `{"report": ...}` line among them: the session's report, the state kept); each answers
what the process writes for that line, and the state to pass to the next step (none: the process
would end). The state stays a Lean object between steps (the C side holds it and frees it at close),
so a feed costs what a line costs in the process, without reading the state back. A first line may
name a handle instead of a config ({"handle": id, "deployment", ...}).
-/

/-- Commands answered by the registry, as `app session` answers them. -/
def sessionCommand (cmd : String) : Bool :=
  cmd = "load" || cmd = "unload" || cmd.endsWith "_h"

@[export provant_call]
def call (cmd : String) (input : String) : IO String :=
  if sessionCommand cmd then
    match readJsonC input with
    | none => pure "{\"usage_error\":\"not JSON\"}\n"
    | some x => do
      let (_, t) ← sessionStep cmd x
      pure (t ++ "\n")
  else
    match dispatch [cmd] input with
    | .ok s => pure (s ++ "\n")
    | .error e => throw (IO.userError (usageText e))

/-- One `app session` line, answered as the session process writes it (with its newline). -/
@[export provant_session_line]
def sessionLineExport (line : String) : IO String := do
  pure ((← sessionLine line) ++ "\n")

/-- One stream step: the state to go on with (none: ended), what was written on stdout, and the
usage line and exit status 2 when the line could not be read (0 otherwise). -/
structure StreamStep where
  state : Option EdgeGlue.Open
  out : String
  err : String
  code : Nat

@[export provant_stream_open]
def streamOpen (line : String) : IO StreamStep := do
  let refused : StreamStep := ⟨none, "", streamFirstUsage ++ "\n", 2⟩
  let some j := readJsonC line | return refused
  let named := (j.field? "profile").isNone && (j.getNat "handle").isSome
  let some i ← if named then startOfHandle j else pure (startOf j) | return refused
  let (t, st) := emitText (Impl.run i)
  let some st := st | return ⟨none, t, "", 0⟩
  let edge ← if named then edgeOfHandle j else pure none
  let some opened := EdgeGlue.openOf (edge.getD {}) j st | return refused
  return ⟨some opened, t, "", 0⟩

/-- A later line, as `app stream` reads it: `{"report": ...}` answers the session's report and
keeps the state (the session goes on); any other line is a step (`stepOf`, or `EdgeGlue.step` for a
session with a public side). -/
@[export provant_stream_step]
def streamStep (opened : EdgeGlue.Open) (line : String) : IO StreamStep :=
  let j := readJsonC line
  let refused : StreamStep := ⟨none, "", streamLineUsage ++ "\n", 2⟩
  if (j.bind (·.field? "report")).isSome then pure ⟨some opened, reportText opened.report, "", 0⟩
  else match opened with
  | .core st =>
    match j.bind (stepOf · st) with
    | none => pure refused
    | some i =>
      let (t, s) := emitText (Impl.run i)
      pure ⟨s.map .core, t, "", 0⟩
  | .edge v =>
    match j.bind (EdgeGlue.lineOf bytesOf) with
    | none => pure refused
    | some l =>
      let (v, answer) := EdgeGlue.step readJsonC v l
      pure ⟨some (.edge v), showJsonC answer ++ "\n.\n", "", 0⟩

@[export provant_error_text]
def errorText (e : IO.Error) : String := toString e
