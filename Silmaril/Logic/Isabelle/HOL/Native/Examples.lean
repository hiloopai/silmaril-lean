module

public import Silmaril.Logic.Isabelle.HOL.Native.Derivation

@[expose] public section

namespace Silmaril.Logic.Isabelle.HOL.Native.Examples

open Institution.Metatheory (HolSig)
open HOLLight (Carrier)
open HOLLight.Shallow.Quote (bvar truth falsity)
open scoped Silmaril.Logic.Isabelle.HOL.Native Silmaril.Logic.Isabelle.HOL.Shallow

universe u

variable (S : HolSig)

/-- Both quantifiers bind object variables. The conditional and conjunction
introduce further binders underneath them. -/
noncomputable def complement :=
  let wf : HOLLight.Ty.bool.WellFormed S.sig.tyOps := trivial
  let p := bvar.{u} (sig := S.sig) (Γ := [.bool, .bool]) 1 rfl wf
  let q := bvar.{u} (sig := S.sig) (Γ := [.bool, .bool]) 0 rfl wf
  let body := (q =ᵢ (isa_if% p falsity truth)) ∧ᵢ (q =ᵢ (¬ᵢ p))
  isa_prop% (isa_forall% wf (isa_exists% wf body))

theorem neg_if (p : Carrier.bool.{u}) :
    Carrier.neg p = if p.down then Carrier.falsity else Carrier.truth := by
  apply Carrier.bool_ext
  rw [Carrier.truth_neg]
  cases p with | up b => cases b <;> simp <;> simp [Carrier.Truth]

theorem complement_valid (M : HOLLight.Model.{u} S.sig) :
    Pure.Valid (expand M) (complement.{u} S).sentence :=
  ((complement S).valid_iff M).mpr fun _ _ _ => (Carrier.truth_all _ _).mpr fun p =>
    (Carrier.truth_ex _ _).mpr ⟨Carrier.neg p, (Carrier.truth_conj _ _).mpr
      ⟨(Carrier.truth_eq _ _).mpr (neg_if p), (Carrier.truth_eq _ _).mpr rfl⟩⟩

end Silmaril.Logic.Isabelle.HOL.Native.Examples
