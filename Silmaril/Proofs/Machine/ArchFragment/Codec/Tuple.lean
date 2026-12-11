module

public import Silmaril.Machine.ArchFragment.Codec.Defs

public section
namespace Silmaril.Proofs.Machine.ArchFragment.Codec
open Silmaril.Machine.ArchFragment
open Registers

variable {R : Type} [DecidableEq R] {V : R → Type}

theorem uncons_cons (k : R) (ks : List R) (hk : k ∉ ks)
    (x : V k × Registers R V (names ks)) : uncons k ks (cons k ks x) = x := by
  apply Prod.ext
  · simp [uncons, cons]
  · funext ⟨r, hr⟩
    have ne : k ≠ r := fun e => hk (e.symm ▸ of_decide_eq_true hr)
    simp [uncons, cons, ne]

theorem cons_uncons (k : R) (ks : List R) (x : Registers R V (names (k :: ks))) :
    cons k ks (uncons k ks x) = x := by
  funext ⟨r, hr⟩
  by_cases h : k = r
  · subst r
    simp [cons, uncons]
  · simp [cons, uncons, h]

theorem checkedParse_iff {Ty : Type _} {Regs : Type _} [SimplyRepresented Ty Regs] [PartialParse Ty Regs]
    (P : Ty → Prop) [DecidablePred P] (r : Regs) (x : Subtype P) :
    checkedParse P r = some x ↔ PartialParse.parse? r = some x.val := by
  cases h : PartialParse.parse? (Ty := Ty) r with
  | none => simp [checkedParse, h]
  | some a =>
    by_cases hp : P a
    · simp [checkedParse, h, hp, Subtype.ext_iff]
    · have ne : a ≠ x.val := fun he => hp (he.symm ▸ x.property)
      simp [checkedParse, h, hp, ne]

end Silmaril.Proofs.Machine.ArchFragment.Codec
