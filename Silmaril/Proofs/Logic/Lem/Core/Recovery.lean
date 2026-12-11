module

public import Silmaril.Logic.Lem.Core.Defs

public section

namespace Silmaril.Logic.Lem.Core.Proofs

variable {F G : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

theorem erase_typed (t : Term F Γ a) : HasType F Γ t.erase a := by
  induction t with
  | var i => exact .var i
  | global r => exact .global r
  | bool b => exact .bool b
  | lam _ ih => exact .lam ih
  | app _ _ hf hx => exact .app hf hx

theorem exists_term {l : Linked F n d} (h : HasType F Γ l a) :
    ∃ t : Term F Γ a, t.erase = l := by
  induction h with
  | var i => exact ⟨.var i, rfl⟩
  | global r => exact ⟨.global r, rfl⟩
  | bool b => exact ⟨.bool b, rfl⟩
  | lam _ ih =>
      obtain ⟨t, rfl⟩ := ih
      exact ⟨.lam t, rfl⟩
  | app _ _ ihf ihx =>
      obtain ⟨f, rfl⟩ := ihf
      obtain ⟨x, rfl⟩ := ihx
      exact ⟨.app f x, rfl⟩

theorem infer_erase (t : Term F Γ a) : t.erase.infer Γ = some ⟨a, t⟩ := by
  induction t <;> simp [Term.erase, Linked.infer, Inferred.app?, *]

private theorem erase_app {f x y : Inferred F Γ} (h : f.app? x = some y) :
    y.2.erase = .app f.2.erase x.2.erase := by
  obtain ⟨ty, f⟩ := f
  obtain ⟨c, x⟩ := x
  cases ty <;> simp only [Inferred.app?] at h <;> try contradiction
  split at h
  · subst c
    cases h
    rfl
  · contradiction

theorem erase_infer (l : Linked F n d) {p : Inferred F Γ} (h : l.infer Γ = some p) :
    p.2.erase = l := by
  induction l with
  | var i => cases h; rfl
  | global r => cases h; rfl
  | bool b => cases h; rfl
  | lam a body ih =>
      simp only [Linked.infer, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨b, t⟩, ht, hp⟩ := h
      cases hp
      exact congrArg (Linked.lam a) (ih ht)
  | app fn arg ihf ihx =>
      simp only [Linked.infer, bind, Option.bind_eq_some_iff] at h
      obtain ⟨f, hf, x, hx, hy⟩ := h
      rw [erase_app hy, ihf hf, ihx hx]

theorem check_eq_some_iff (l : Linked F n d) (t : Term F Γ a) :
    l.check Γ a = some t ↔ t.erase = l := by
  constructor
  · intro h
    simp only [Linked.check, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, u⟩, hu, ht⟩ := h
    dsimp only at ht
    split at ht
    · subst b
      cases ht
      exact erase_infer l hu
    · contradiction
  · intro e
    subst l
    simp [Linked.check, infer_erase]

end Silmaril.Logic.Lem.Core.Proofs
