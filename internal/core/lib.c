//go:build cgo

// The C side of the in-process core: the Lean runtime started once, and calls into the
// exports of corelib/Export.lean, each answering plain C strings the Go side copies.
#include <stdlib.h>
#include <string.h>
#include <lean/lean.h>
#include "lib.h"

lean_object* initialize_provant_Export(uint8_t builtin);
lean_object* provant_call(lean_object* cmd, lean_object* input);
lean_object* provant_session_line(lean_object* line);
lean_object* provant_stream_open(lean_object* line);
lean_object* provant_stream_step(lean_object* state, lean_object* line);
lean_object* provant_error_text(lean_object* err);
void lean_initialize_thread(void);
lean_object* provant_num_text(lean_object* m, lean_object* e);
lean_object* provant_json_check(lean_object* text);
lean_object* provant_read_number(lean_object* text);
lean_object* provant_read_json_core(lean_object* text);

static char* copy_string(lean_object* s, size_t* n) {
  size_t len = lean_string_size(s) - 1;
  char* p = malloc(len + 1);
  memcpy(p, lean_string_cstr(s), len);
  p[len] = 0;
  *n = len;
  return p;
}

// Every OS thread that calls into Lean is registered with the runtime once (its own heap), before
// its first call: lazily, here. Calls and stream steps run on the calling thread, on a slot's
// stack (slot.c, which registers the thread before switching); only the cost benchmark and the
// tests (SetDirectForBench) run them on the thread's own stack, registered by the entry points.
static __thread int env_thread_ready = 0;
static void env_ensure_thread(void) {
  if (!env_thread_ready) {
    lean_initialize_thread();
    env_thread_ready = 1;
  }
}

int env_init(void) {
  env_thread_ready = 1;
  lean_object* res = initialize_provant_Export(1);
  lean_io_mark_end_initialization();
  if (!lean_io_result_is_ok(res)) {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    return 1;
  }
  lean_dec_ref(res);
  lean_init_task_manager();
  return 0;
}

void env_thread_init(void) { env_ensure_thread(); }

void env_result_free(env_result* r) {
  free(r->out);
  free(r->err);
  r->out = r->err = NULL;
}

// in_chars: the number of characters of in when the caller checked it is valid UTF-8, else -1
// (the runtime reads it, replacing what is not UTF-8, as it reads any bytes).
void env_call(const char* cmd, size_t cmd_len, const char* in, size_t in_len, long in_chars, env_result* r) {
  env_ensure_thread();
  memset(r, 0, sizeof(*r));
  lean_object* input = in_chars >= 0 ? lean_mk_string_unchecked(in, in_len, (size_t)in_chars)
                                     : lean_mk_string_from_bytes(in, in_len);
  lean_object* res = provant_call(lean_mk_string_from_bytes(cmd, cmd_len), input);
  if (lean_io_result_is_ok(res)) {
    r->out = copy_string(lean_io_result_get_value(res), &r->out_len);
    r->code = 0;
  } else {
    lean_object* e = lean_io_result_get_error(res);
    lean_inc(e);
    lean_object* t = provant_error_text(e);
    r->err = copy_string(t, &r->err_len);
    lean_dec(t);
    r->code = 2;
  }
  lean_dec(res);
}

// One `app session` line through the library's handle registry: what the session writes back.
void env_session_line(const char* line, size_t len, env_result* r) {
  env_ensure_thread();
  memset(r, 0, sizeof(*r));
  lean_object* res = provant_session_line(lean_mk_string_from_bytes(line, len));
  if (lean_io_result_is_ok(res)) {
    r->out = copy_string(lean_io_result_get_value(res), &r->out_len);
  } else {
    lean_object* e = lean_io_result_get_error(res);
    lean_inc(e);
    lean_object* t = provant_error_text(e);
    r->err = copy_string(t, &r->err_len);
    lean_dec(t);
    r->code = 1;
  }
  lean_dec(res);
}

// StreamStep: state (Option StreamState), out, err, code (Nat).
static void step_result(lean_object* res, env_result* r) {
  if (!lean_io_result_is_ok(res)) {
    lean_object* e = lean_io_result_get_error(res);
    lean_inc(e);
    lean_object* t = provant_error_text(e);
    r->err = copy_string(t, &r->err_len);
    lean_dec(t);
    r->code = 1;
    lean_dec(res);
    return;
  }
  lean_object* v = lean_io_result_get_value(res);
  lean_object* st = lean_ctor_get(v, 0);
  if (lean_is_scalar(st)) {
    r->state = NULL;
  } else {
    lean_object* s = lean_ctor_get(st, 0);
    lean_inc(s);
    r->state = s;
  }
  r->out = copy_string(lean_ctor_get(v, 1), &r->out_len);
  r->err = copy_string(lean_ctor_get(v, 2), &r->err_len);
  r->code = (int)lean_unbox(lean_ctor_get(v, 3));
  lean_dec(res);
}

void env_stream_open(const char* line, size_t len, env_result* r) {
  env_ensure_thread();
  memset(r, 0, sizeof(*r));
  step_result(provant_stream_open(lean_mk_string_from_bytes(line, len)), r);
}

// The state is consumed: the step owns it, and r->state is the one to go on with.
void env_stream_step(void* state, const char* line, size_t len, env_result* r) {
  env_ensure_thread();
  memset(r, 0, sizeof(*r));
  step_result(provant_stream_step((lean_object*)state, lean_mk_string_from_bytes(line, len)), r);
}

void env_stream_close(void* state) {
  env_ensure_thread();
  if (state != NULL) lean_dec((lean_object*)state);
}

// ---------------------------------------------------------------- the JSON printer of Glue.showJsonC
// Impl.showJson (Impl/Json.lean, Spec.Json.text) written in C, byte for byte: compact, members in
// order, strings with Spec.Json.escape (\" \\ \n \r \t \b \f, other controls \u00xx in lowercase
// hex, everything else as it is), numbers with Spec.Json.numText (mantissa digits padded to
// exponent + 1, a point before the last exponent digits, '-' when negative). Numbers beyond a
// machine word are written by the core's own numText (provant_num_text). Spec.Json's objects:
// null is lean_box(0); bool (tag 1, one uint8); num (tag 2: Int, Nat); str (3); arr (4: Items);
// obj (5: Members); numLit (6: String, a literal with a big exponent, written as it was
// read); Items/Members: nil lean_box(0), cons (tag 1: head, tail / key, value, tail).

typedef struct {
  char* p;
  size_t n, cap, chars;
} jbuf;

static void jgrow(jbuf* b, size_t more) {
  if (b->n + more <= b->cap) return;
  size_t c = b->cap ? b->cap : 256;
  while (c < b->n + more) c *= 2;
  b->p = realloc(b->p, c);
  b->cap = c;
}

static inline void jputc(jbuf* b, char c) {
  jgrow(b, 1);
  b->p[b->n++] = c;
  b->chars++;
}

static void jputs(jbuf* b, const char* s, size_t n) {
  jgrow(b, n);
  memcpy(b->p + b->n, s, n);
  b->n += n;
  b->chars += n;
}

static void jstr(jbuf* b, b_lean_obj_arg s) {
  const unsigned char* p = (const unsigned char*)lean_string_cstr(s);
  size_t n = lean_string_size(s) - 1;
  size_t j = 0;
  while (j < n && p[j] >= 32 && p[j] != '"' && p[j] != '\\') j++;
  if (j == n) {  // nothing to escape: the string as it is, its length known
    jgrow(b, n + 2);
    b->p[b->n++] = '"';
    memcpy(b->p + b->n, p, n);
    b->n += n;
    b->p[b->n++] = '"';
    b->chars += lean_string_len(s) + 2;
    return;
  }
  jgrow(b, n + 2);
  b->p[b->n++] = '"';
  b->chars++;
  size_t i = 0;
  while (i < n) {
    j = i;
    while (j < n && p[j] >= 32 && p[j] != '"' && p[j] != '\\') j++;
    if (j > i) {
      jgrow(b, j - i);
      memcpy(b->p + b->n, p + i, j - i);
      b->n += j - i;
      for (size_t k = i; k < j; k++) b->chars += (p[k] & 0xC0) != 0x80;
      i = j;
      continue;
    }
    unsigned char c = p[i++];
    switch (c) {
      case '"': jputs(b, "\\\"", 2); break;
      case '\\': jputs(b, "\\\\", 2); break;
      case '\n': jputs(b, "\\n", 2); break;
      case '\r': jputs(b, "\\r", 2); break;
      case '\t': jputs(b, "\\t", 2); break;
      case 8: jputs(b, "\\b", 2); break;
      case 12: jputs(b, "\\f", 2); break;
      default: {
        static const char hex[] = "0123456789abcdef";
        char u[6] = {'\\', 'u', '0', '0', hex[c >> 4], hex[c & 15]};
        jputs(b, u, 6);
      }
    }
  }
  jputc(b, '"');
}

static void jnum(jbuf* b, b_lean_obj_arg m, b_lean_obj_arg e) {
  if (lean_is_scalar(m) && lean_is_scalar(e) && lean_unbox(e) < 64) {
    int64_t v = lean_scalar_to_int64(m);
    size_t ex = lean_unbox(e);
    uint64_t a = v < 0 ? (uint64_t)(-(v + 1)) + 1 : (uint64_t)v;
    char d[96];
    int nd = 0;
    do {
      d[nd++] = (char)('0' + a % 10);
      a /= 10;
    } while (a);
    while ((size_t)nd < ex + 1) d[nd++] = '0';
    if (v < 0) jputc(b, '-');
    for (int k = nd - 1; k >= 0; k--) {
      if (ex > 0 && (size_t)k == ex - 1) jputc(b, '.');
      jputc(b, d[k]);
    }
    return;
  }
  lean_inc(m);
  lean_inc(e);
  lean_object* t = provant_num_text(m, e);
  jputs(b, lean_string_cstr(t), lean_string_size(t) - 1);
  lean_dec(t);
}

static void jval(jbuf* b, b_lean_obj_arg j) {
  if (lean_is_scalar(j)) {
    jputs(b, "null", 4);
    return;
  }
  switch (lean_obj_tag(j)) {
    case 1:
      if (lean_ctor_get_uint8(j, 0)) jputs(b, "true", 4);
      else jputs(b, "false", 5);
      return;
    case 2: jnum(b, lean_ctor_get(j, 0), lean_ctor_get(j, 1)); return;
    case 3: jstr(b, lean_ctor_get(j, 0)); return;
    case 4: {
      jputc(b, '[');
      lean_object* it = lean_ctor_get(j, 0);
      int first = 1;
      while (!lean_is_scalar(it)) {
        if (!first) jputc(b, ',');
        first = 0;
        jval(b, lean_ctor_get(it, 0));
        it = lean_ctor_get(it, 1);
      }
      jputc(b, ']');
      return;
    }
    case 5: {
      jputc(b, '{');
      lean_object* ms = lean_ctor_get(j, 0);
      int first = 1;
      while (!lean_is_scalar(ms)) {
        if (!first) jputc(b, ',');
        first = 0;
        jstr(b, lean_ctor_get(ms, 0));
        jputc(b, ':');
        jval(b, lean_ctor_get(ms, 1));
        ms = lean_ctor_get(ms, 2);
      }
      jputc(b, '}');
      return;
    }
    case 6: {  // numLit: the literal's text as it was written
      lean_object* s = lean_ctor_get(j, 0);
      jgrow(b, lean_string_size(s) - 1);
      memcpy(b->p + b->n, lean_string_cstr(s), lean_string_size(s) - 1);
      b->n += lean_string_size(s) - 1;
      b->chars += lean_string_len(s);
      return;
    }
  }
}

lean_object* provant_show_json(b_lean_obj_arg j) {
  jbuf b = {0};
  jval(&b, j);
  lean_object* s = lean_mk_string_unchecked(b.p ? b.p : "", b.n, b.chars);
  free(b.p);
  return s;
}

// For the tests: Glue.jsonCheck on a JSON text ("same", "differ\n<core>\n<C>", "" if not JSON).
void env_json_check(const char* text, size_t len, env_result* r) {
  env_ensure_thread();
  memset(r, 0, sizeof(*r));
  lean_object* t = provant_json_check(lean_mk_string_from_bytes(text, len));
  r->out = copy_string(t, &r->out_len);
  lean_dec(t);
}

// ---------------------------------------------------------------- the JSON reader of Glue.readJsonC
// Impl.readJson (Impl/Text.lean, Text.P) written in C, step for step: the same fuel (2 * length + 2
// for values, arrays and objects), the same whitespace (space, \t, \n, \r), literals, string escapes
// (\" \\ \/ \b \f \n \r \t, \uXXXX with surrogate pairs, a lone low surrogate refused, raw control
// characters refused) and numbers (no leading zero, a fraction and an exponent with at least one
// digit; the value m * 10^k or m with exponent -k). A number beyond 18 digits or with an exponent
// beyond 18 (the core keeps a literal with a big one as its text, Json.numLit), and a value nested
// deeper than JDEPTH, are handed to the core's own reader (provant_read_number,
// provant_read_json_core), so nothing here decides them differently.

#define JDEPTH 2000

typedef struct {
  const unsigned char* s;
  size_t n;
  int deep;  // set when nesting went past JDEPTH: the whole text goes to the core's reader
} jrd;

static inline size_t jws(const jrd* r, size_t p) {
  while (p < r->n && (r->s[p] == ' ' || r->s[p] == '\t' || r->s[p] == '\n' || r->s[p] == '\r')) p++;
  return p;
}

static int jhex(unsigned char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static long jhex4(const jrd* r, size_t p) {
  if (p + 4 > r->n) return -1;
  long v = 0;
  for (int i = 0; i < 4; i++) {
    int d = jhex(r->s[p + i]);
    if (d < 0) return -1;
    v = v * 16 + d;
  }
  return v;
}

static void jutf8(jbuf* b, unsigned long c) {
  char u[4];
  int k;
  if (c < 0x80) { u[0] = (char)c; k = 1; }
  else if (c < 0x800) { u[0] = (char)(0xC0 | (c >> 6)); u[1] = (char)(0x80 | (c & 0x3F)); k = 2; }
  else if (c < 0x10000) { u[0] = (char)(0xE0 | (c >> 12)); u[1] = (char)(0x80 | ((c >> 6) & 0x3F)); u[2] = (char)(0x80 | (c & 0x3F)); k = 3; }
  else { u[0] = (char)(0xF0 | (c >> 18)); u[1] = (char)(0x80 | ((c >> 12) & 0x3F)); u[2] = (char)(0x80 | ((c >> 6) & 0x3F)); u[3] = (char)(0x80 | (c & 0x3F)); k = 4; }
  jgrow(b, k);
  memcpy(b->p + b->n, u, k);
  b->n += k;
  b->chars++;
}

// A string's characters after its opening quote: the Lean string, *p after the closing quote;
// NULL when Text.P.str answers none.
static lean_object* jrstr(const jrd* r, size_t* pp) {
  size_t p = *pp, q = p;
  size_t chars = 0;
  while (q < r->n && r->s[q] != '"' && r->s[q] != '\\' && r->s[q] >= 0x20) {
    chars += (r->s[q] & 0xC0) != 0x80;
    q++;
  }
  if (q < r->n && r->s[q] == '"') {  // nothing escaped: the bytes as they are
    *pp = q + 1;
    return lean_mk_string_unchecked((const char*)r->s + p, q - p, chars);
  }
  jbuf b = {0};
  jgrow(&b, q - p + 16);
  memcpy(b.p, r->s + p, q - p);
  b.n = q - p;
  b.chars = chars;
  p = q;
  for (;;) {
    if (p >= r->n) goto fail;
    unsigned char c = r->s[p];
    if (c == '"') { p++; break; }
    if (c == '\\') {
      if (p + 1 >= r->n) goto fail;
      unsigned char e = r->s[p + 1];
      p += 2;
      if (e == 'u') {
        long u = jhex4(r, p);
        if (u < 0) goto fail;
        p += 4;
        if (u >= 0xD800 && u < 0xDC00) {
          if (p + 2 > r->n || r->s[p] != '\\' || r->s[p + 1] != 'u') goto fail;
          long l = jhex4(r, p + 2);
          if (l < 0) goto fail;
          p += 6;
          if (!(l >= 0xDC00 && l < 0xE000)) goto fail;
          jutf8(&b, 0x10000 + (u - 0xD800) * 0x400 + (l - 0xDC00));
        } else if (u >= 0xDC00 && u < 0xE000) {
          goto fail;
        } else {
          jutf8(&b, (unsigned long)u);
        }
        continue;
      }
      char x;
      switch (e) {
        case '"': x = '"'; break;
        case '\\': x = '\\'; break;
        case '/': x = '/'; break;
        case 'b': x = 8; break;
        case 'f': x = 12; break;
        case 'n': x = '\n'; break;
        case 'r': x = '\r'; break;
        case 't': x = '\t'; break;
        default: goto fail;
      }
      jputc(&b, x);
      continue;
    }
    if (c < 0x20) goto fail;
    size_t q2 = p;
    size_t ch = 0;
    while (q2 < r->n && r->s[q2] != '"' && r->s[q2] != '\\' && r->s[q2] >= 0x20) {
      ch += (r->s[q2] & 0xC0) != 0x80;
      q2++;
    }
    jgrow(&b, q2 - p);
    memcpy(b.p + b.n, r->s + p, q2 - p);
    b.n += q2 - p;
    b.chars += ch;
    p = q2;
  }
  *pp = p;
  lean_object* str = lean_mk_string_unchecked(b.p ? b.p : "", b.n, b.chars);
  free(b.p);
  return str;
fail:
  free(b.p);
  return NULL;
}

static inline int jdigit(unsigned char c) { return c >= '0' && c <= '9'; }

// Text.P.number at p: the value, *pp after it; NULL for none.
static lean_object* jrnum(const jrd* r, size_t* pp) {
  size_t p0 = *pp, p = p0;
  int neg = 0;
  if (p < r->n && r->s[p] == '-') { neg = 1; p++; }
  size_t i0 = p;
  while (p < r->n && jdigit(r->s[p])) p++;
  size_t ni = p - i0;
  if (ni == 0 || (ni >= 2 && r->s[i0] == '0')) return NULL;
  size_t f0 = p, nf = 0;
  if (p < r->n && r->s[p] == '.') {
    f0 = ++p;
    while (p < r->n && jdigit(r->s[p])) p++;
    nf = p - f0;
    if (nf == 0) return NULL;
  }
  int eneg = 0;
  long e = 0;  // its digits, beyond 18 not read on
  if (p < r->n && (r->s[p] == 'e' || r->s[p] == 'E')) {
    p++;
    if (p < r->n && r->s[p] == '-') { eneg = 1; p++; }
    else if (p < r->n && r->s[p] == '+') p++;
    size_t e0 = p;
    for (; p < r->n && jdigit(r->s[p]); p++)
      if (e <= 18) e = e * 10 + (r->s[p] - '0');
    if (p == e0) return NULL;
  }
  *pp = p;
  if (ni + nf <= 18 && e <= 18) {
    int64_t m = 0;
    for (size_t k = i0; k < i0 + ni; k++) m = m * 10 + (r->s[k] - '0');
    for (size_t k = f0; k < f0 + nf; k++) m = m * 10 + (r->s[k] - '0');
    long k = (eneg ? -e : e) - (long)nf;
    int ok = 1;
    if (k > 0) {
      for (long t = 0; t < k; t++) {
        if (m > INT64_MAX / 10) { ok = 0; break; }
        m *= 10;
      }
    }
    if (ok) {
      lean_object* o = lean_alloc_ctor(2, 2, 0);
      lean_ctor_set(o, 0, lean_int64_to_int(neg ? -m : m));
      lean_ctor_set(o, 1, lean_usize_to_nat(k >= 0 ? 0 : (size_t)(-k)));
      return o;
    }
  }
  return provant_read_number(lean_mk_string_unchecked((const char*)r->s + p0, p - p0, p - p0));
}

static lean_object* jrval(jrd* r, size_t fuel, size_t* pp, int depth);

// Text.P.items (fuel n) at p, after '['.
static lean_object* jritems(jrd* r, size_t fuel, size_t* pp, int depth) {
  lean_object* head = lean_box(0);
  lean_object* last = NULL;
  size_t p = *pp;
  for (;;) {
    if (fuel == 0) goto fail;
    size_t n = fuel - 1;
    lean_object* v = jrval(r, n, &p, depth);
    if (!v) goto fail;
    lean_object* cell = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(cell, 0, v);
    lean_ctor_set(cell, 1, lean_box(0));
    if (last) lean_ctor_set(last, 1, cell);
    else head = cell;
    last = cell;
    p = jws(r, p);
    if (p >= r->n) goto fail;
    if (r->s[p] == ',') { p++; fuel = n; continue; }
    if (r->s[p] == ']') { p++; break; }
    goto fail;
  }
  *pp = p;
  return head;
fail:
  lean_dec(head);
  return NULL;
}

// Text.P.members (fuel n) at p, after '{'.
static lean_object* jrmembers(jrd* r, size_t fuel, size_t* pp, int depth) {
  lean_object* head = lean_box(0);
  lean_object* last = NULL;
  size_t p = *pp;
  for (;;) {
    if (fuel == 0) goto fail;
    size_t n = fuel - 1;
    p = jws(r, p);
    if (p >= r->n || r->s[p] != '"') goto fail;
    p++;
    lean_object* k = jrstr(r, &p);
    if (!k) goto fail;
    p = jws(r, p);
    if (p >= r->n || r->s[p] != ':') { lean_dec(k); goto fail; }
    p++;
    lean_object* v = jrval(r, n, &p, depth);
    if (!v) { lean_dec(k); goto fail; }
    lean_object* cell = lean_alloc_ctor(1, 3, 0);
    lean_ctor_set(cell, 0, k);
    lean_ctor_set(cell, 1, v);
    lean_ctor_set(cell, 2, lean_box(0));
    if (last) lean_ctor_set(last, 2, cell);
    else head = cell;
    last = cell;
    p = jws(r, p);
    if (p >= r->n) goto fail;
    if (r->s[p] == ',') { p++; fuel = n; continue; }
    if (r->s[p] == '}') { p++; break; }
    goto fail;
  }
  *pp = p;
  return head;
fail:
  lean_dec(head);
  return NULL;
}

static int jlit(const jrd* r, size_t p, const char* l) {
  size_t k = strlen(l);
  return p + k <= r->n && memcmp(r->s + p, l, k) == 0;
}

// Text.P.value (fuel) at *pp: the value and *pp after it; NULL for none (or r->deep set).
static lean_object* jrval(jrd* r, size_t fuel, size_t* pp, int depth) {
  if (fuel == 0) return NULL;
  size_t n = fuel - 1;
  if (depth > JDEPTH) { r->deep = 1; return NULL; }
  size_t p = jws(r, *pp);
  if (p >= r->n) return NULL;
  unsigned char c = r->s[p];
  size_t q = p + 1;
  lean_object* o;
  switch (c) {
    case 'n':
      if (!jlit(r, q, "ull")) return NULL;
      *pp = q + 3;
      return lean_box(0);
    case 't':
    case 'f': {
      const char* rest = c == 't' ? "rue" : "alse";
      if (!jlit(r, q, rest)) return NULL;
      o = lean_alloc_ctor(1, 0, 1);
      lean_ctor_set_uint8(o, 0, c == 't');
      *pp = q + strlen(rest);
      return o;
    }
    case '"': {
      lean_object* s = jrstr(r, &q);
      if (!s) return NULL;
      o = lean_alloc_ctor(3, 1, 0);
      lean_ctor_set(o, 0, s);
      *pp = q;
      return o;
    }
    case '[':
    case '{': {
      size_t q1 = jws(r, q);
      lean_object* body;
      if (q1 < r->n && r->s[q1] == (c == '[' ? ']' : '}')) {
        body = lean_box(0);
        q = q1 + 1;
      } else {
        body = c == '[' ? jritems(r, n, &q, depth + 1) : jrmembers(r, n, &q, depth + 1);
        if (!body) return NULL;
      }
      o = lean_alloc_ctor(c == '[' ? 4 : 5, 1, 0);
      lean_ctor_set(o, 0, body);
      *pp = q;
      return o;
    }
    default:
      o = jrnum(r, &p);
      if (o) *pp = p;
      return o;
  }
}

// Glue.readJsonC: Impl.readJson s.
lean_object* provant_read_json(b_lean_obj_arg s) {
  jrd r = {(const unsigned char*)lean_string_cstr(s), lean_string_size(s) - 1, 0};
  size_t p = 0;
  lean_object* v = jrval(&r, 2 * lean_string_len(s) + 2, &p, 0);
  if (r.deep) {
    if (v) lean_dec(v);
    lean_inc(s);
    return provant_read_json_core(s);
  }
  if (!v) return lean_box(0);
  if (jws(&r, p) != r.n) {
    lean_dec(v);
    return lean_box(0);
  }
  lean_object* some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, v);
  return some;
}
