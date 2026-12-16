module

public import Silmaril.Dwarf.Names.Links.Spelling
import Silmaril.Dwarf.Info.Thms
import Silmaril.Dwarf.Types.Signatures.Thms

/-! # Uniqueness, digest and inherited spelling of indexed targets -/

public section
namespace Silmaril.Proofs.Dwarf.Names.Links
open Silmaril.Dwarf Silmaril.Dwarf.Names.Index Silmaril.Dwarf.Names.Links

theorem step {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

variable {cat : Info.Catalog} {obj off fuel : Nat} {r : UnitRef} {u : Info.DebugUnit}
  {c : Context} {t : Info.Target}

theorem owner_iff : owner cat obj r = .ok u ↔ Identifies cat obj r u := by
  unfold owner Identifies
  constructor
  · intro h
    obtain ⟨v, hv, h⟩ := step h
    split at h
    next ok =>
      cases Except.ok.inj h
      exact ⟨(Info.select_iff ..).mp hv, ok⟩
    next => cases h
  · rintro ⟨hs, hu⟩
    rw [(Info.select_iff ..).mpr hs]
    change (if UniqueUnit cat u then _ else _) = _
    rw [ite_eq_left hu]
    rfl

theorem target_iff : target cat obj r off = .ok t ↔ AtDie cat obj r off t := by
  unfold target AtDie
  constructor
  · intro h
    obtain ⟨v, hv, h⟩ := step h
    obtain ⟨d, hd, h⟩ := step h
    cases Except.ok.inj h
    exact ⟨owner_iff.mp hv, (Info.select_iff ..).mp hd⟩
  · rintro ⟨hu, hd⟩
    rw [owner_iff.mpr hu]
    change (Info.select _ _ _ >>= _) = _
    rw [(Info.select_iff ..).mpr hd]
    rfl

theorem hash {n : Nat} (h : checkHash c t n fuel = .ok ()) : HashMatches c t n := by
  unfold checkHash at h
  split at h
  next hu =>
    obtain ⟨v, hv, h⟩ := step h
    split at h
    next eq =>
      obtain ⟨bs, hb, he⟩ := step hv
      cases Except.ok.inj he
      subst n
      exact ⟨hu, bs, Types.Signatures.Context.flatten_sound hb,
        Types.Signatures.MD5.signature_bytes _ bs⟩
    next => cases h
  next => cases h

variable {ctx : Info.Context}

theorem inherited {attr : Nat} {bs : Option (List UInt8)}
    (h : effective ctx attr t fuel = .ok bs) : Effective ctx attr t bs := by
  induction fuel generalizing t with
  | zero => cases h
  | succ k ih =>
    unfold effective at h
    split at h
    next a ha =>
      obtain ⟨xs, hx, h⟩ := step h
      cases Except.ok.inj h
      exact .direct ha (Info.string_sound hx)
    next ha =>
      split at h
      next hn => cases Except.ok.inj h; exact .absent ha hn
      next a hn =>
        split at h
        next => cases h
        next r hr =>
          obtain ⟨v, hv, h⟩ := step h
          exact .via ha hn hr (Info.resolve_sound hv) (ih h)
      next => cases h

theorem name {v : Info.Version} {bs : List UInt8}
    (h : checkName ctx v t bs fuel = .ok ()) : Spells ctx v t bs := by
  unfold checkName at h
  obtain ⟨n, hn, h⟩ := step h
  obtain ⟨l, hl, h⟩ := step h
  split at h
  next he => exact ⟨n, l, inherited hn, inherited hl, he⟩
  next => cases h

end Silmaril.Proofs.Dwarf.Names.Links
