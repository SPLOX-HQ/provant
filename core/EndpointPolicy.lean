import Impl.EndpointPolicy

namespace EndpointPolicy
open Spec Spec.EndpointPolicy Impl.EndpointPolicy

structure Correct (allowed : Pin → Prop) (wire : Pin → NativeRequest → NativeRequest → Prop)
    (accept : Pin → Bool) (applyPin : Option Pin → Obs → Obs) : Prop where
  validated : ∀ p, accept p = true ↔ allowed p
  unchanged : ∀ o, applyPin none o = o
  refused : ∀ p o, (∀ r, o ≠ .request r) → applyPin (some p) o = o
  sends : ∀ p r ms, r.body = Json.obj ms → ∃ out, applyPin (some p) (.request r) = .request out ∧ wire p r out
  failsClosed : ∀ p r, r.body.members? = none → ∀ out, applyPin (some p) (.request r) ≠ .request out

private theorem drop_fields (ms : Json.Members) :
    (remove ms).toList = ms.toList.filter (·.1 != "provider") ∧ (remove ms).get? "provider" = none := by
  cases ms with
  | nil => simp [remove, Json.Members.toList, Json.Members.get?]
  | cons k v rest =>
    have ih := drop_fields rest
    by_cases h : k = "provider" <;> simp [h, remove, Json.Members.toList, Json.Members.get?, ih.1, ih.2]

theorem correct : Correct Spec.EndpointPolicy.Valid Spec.EndpointPolicy.Pinned
    Impl.EndpointPolicy.valid Impl.EndpointPolicy.attach := by
  constructor
  · rintro ⟨xs, order, f⟩
    cases order <;> simp [valid, Valid, and_assoc]
  · intro o; rfl
  · intro p o h; cases o <;> first | rfl | exact False.elim (h _ rfl)
  · intro p r ms h
    refine ⟨{r with body := .obj (.cons "provider" p.wire (remove ms))}, ?_, rfl, rfl, ms, remove ms, h, rfl, drop_fields ms⟩
    simp [attach, h]
  · rintro p ⟨path, hdr, body⟩ h out
    cases body <;> simp_all [Json.members?, attach]

end EndpointPolicy
