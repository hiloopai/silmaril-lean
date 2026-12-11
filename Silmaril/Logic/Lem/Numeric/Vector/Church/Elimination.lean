module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Syntax
public import Silmaril.Logic.Lem.Numeric.Vector.Church.Preservation
import Silmaril.Proofs.Logic.Lem.Numeric.Vector.Church.Syntax

/-! # Absence of bit and vector heads after substitution -/

public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church
open Core (TypeModel TyEnv Term Ctx Fragment Hom)

variable {n d : Nat} {F G : Fragment} {f : Inline F G}

theorem translate_plain (a : Core.Ty n) : Plain (translate a) :=
  Proofs.translate_plain a

/-- At an interface stable under replacing bit and vector, no
correspondence proof for the ambient type operators is needed. -/
theorem readable (T : TypeModel) (δ : TyEnv n) (a : Core.Ty n) (h : Stable a) :
    (relation T T δ a).readable :=
  Proofs.readable T δ a h

/-- A scheme-preserving map does not introduce any bit or vector heads. -/
theorem SlotFree.map {Γ : Ctx n d} {a : Core.Ty n} {t : Term F Γ a}
    (clean : SlotFree t) (g : Hom F G) : SlotFree (t.map g) :=
  Proofs.map_free t g clean

theorem vectors_clean : vectors.Clean := Proofs.vectors_clean

theorem data_clean : data.Clean := Proofs.data_clean

theorem Inline.Clean.withVectors (h : f.Clean) : Inline.Clean f.withVectors := by
  rintro n ⟨s, c | c, ts⟩
  · exact h ⟨s, c, ts⟩
  · exact (vectors_clean ⟨s, c, ts⟩).map fromPure

theorem Inline.onTerm_free {Γ Δ : Ctx n d} (h : Aligned Γ Δ) {a : Core.Ty n} (t : Term F Γ a)
    (code : Inline.On G (Lem.ToHOL.refs t)) (clean : ∀ r hr, SlotFree (code r hr)) :
    (∀ i, Plain (Δ i)) ∧ Plain (translate a) ∧ SlotFree (Inline.onTerm h t code) :=
  ⟨fun i => (h i).symm ▸ translate_plain _, translate_plain a, Proofs.onTerm_free h t code clean⟩

theorem Inline.Clean.term {Γ Δ : Ctx n d} (hf : f.Clean) (h : Aligned Γ Δ)
    {a : Core.Ty n} (t : Term F Γ a) :
    (∀ i, Plain (Δ i)) ∧ Plain (translate a) ∧ SlotFree (f.term h t) :=
  Inline.onTerm_free h t _ (fun r _ => hf r)

theorem Inline.Clean.closed (hf : f.Clean) {a : Core.Ty n} (t : Term F Fin.elim0 a) :
    Plain (translate a) ∧ SlotFree (f.closed t) :=
  (hf.term (fun i => i.elim0) t).2

end Silmaril.Logic.Lem.Numeric.Vector.Church
