module

public import Silmaril.Logic.Consequence.HOL.Standard.Thms

/-!
# Shallow HOL in the sequent institution

Selection is a kernel theorem of the classical theory. In contrast, even a
polymorphic symbol with the type of a constructor need not be injective.
-/

@[expose] public section

namespace Silmaril.Consequence.HOL.ShallowExamples

open Silmaril.Logic.HOLLight
open Silmaril.Logic.HOLLight.Shallow (Quote)
open Silmaril.Logic.Institution.Metatheory (HolSig)
open scoped Silmaril.Logic.HOLLight.Shallow

universe u

/-- An ordinary Lean function, with HOL Booleans as results. -/
noncomputable def selection (A : Carrier.{u}) (P : A → Carrier.bool.{u}) (x : A) :
    Carrier.bool.{u} :=
  P x ⟹ₕ P (εₕ y : A, P y)

example (A : Carrier.{u}) (P : A → Carrier.bool.{u}) :
    Carrier.Truth ((∃ₕ x : A, P x) ⟹ₕ P (εₕ y : A, P y)) := by
  rw [Carrier.truth_imp, Carrier.truth_ex]
  exact fun ⟨_, hx⟩ => Carrier.choose_spec P hx

/-- The same function with its arguments taken from the free environment. -/
noncomputable def selectionQuote {sig : Signature} {A : Ty} (wf : A.WellFormed sig.tyOps) :
    Quote.{u} sig [] .bool (fun M ρ ν _ =>
      selection (Value M ρ A) (ν 0 (.arr A .bool)) (ν 1 A)) :=
  let P := Quote.fvar (sig := sig) (Γ := []) (A := .arr A .bool) 0 ⟨wf, trivial⟩
  let x := Quote.fvar (sig := sig) (Γ := []) 1 wf
  (P.app x).imp (P.app P.select)

theorem selection_derived {sig : Signature} {A : Ty} (wf : A.WellFormed sig.tyOps) :
    Derives sig classicalTheory ∅ (selectionQuote.{u} wf).term :=
  Derives.selection wf (.fvar 0 ⟨wf, trivial⟩) (.fvar 1 wf)

example {sig : Signature} {A : Ty} (wf : A.WellFormed sig.tyOps) (M : Model.{u} sig)
    (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ) :
    Carrier.Truth (selection (Value M ρ A) (ν 0 (.arr A .bool)) (ν 1 A)) :=
  (selectionQuote wf).sound (selection_derived.{u} wf) M M.models_classical ρ ν (by simp [HypsTrue])

namespace Box

/-- One unary type operator and one scheme, `box : α → Box α`. -/
def scheme : Scheme := ⟨1, .arr (.var 0) (.app 0 [.var 0])⟩
def S : HolSig := ⟨⟨[1], [scheme]⟩⟩

theorem valid : S.sig.Valid := by
  simp [S, Signature.Valid, scheme, Scheme.WellFormed, Ty.WellFormed, Ty.Scoped,
    Ty.wellFormedList_iff, Ty.scopedList_iff]

-- Reject a missing scheme argument and a malformed instance of the unary type operator.
example : (Const.user 0 []).typeOf? S.sig = none := rfl
example : (Const.user 0 [.app 0 []]).typeOf? S.sig = none := rfl

/-- Both models use `Option α`. One boxes by `some`, the other always returns `none`. -/
def model (keep : Bool) : Model.{u} S.sig where
  typeOp := fun _ args => ⟨Option (Carrier.assignment args 0), ⟨none⟩⟩
  constant n s h args := by
    cases n with
    | zero =>
      have hs : scheme = s := Option.some.inj h
      subst s
      exact fun x => if keep then some x else none
    | succ n => simp [S] at h

def box (M : Model.{u} S.sig) (ρ : TypeValuation.{u}) :
    ρ 0 → Value M ρ (.app 0 [.var 0]) :=
  M.constant 0 scheme rfl [ρ 0]

noncomputable def claim : Shallow.Term.{u} S.sig [] .bool :=
  fun M ρ _ _ => ∀ₕ x : ρ 0, ∀ₕ y : ρ 0, box M ρ x =ₕ box M ρ y ⟹ₕ x =ₕ y

/-- Quote from the inside out. Bound index 1 refers to the outer variable. -/
noncomputable def quotation : Quote S.sig [] .bool claim.{u} :=
  let Γ := [Ty.var 0, Ty.var 0]
  let f := Quote.user (sig := S.sig) (Γ := Γ) (n := 0) (s := scheme)
    rfl (valid.lookup (c := 0) rfl) [.var 0] rfl (by simp [Ty.WellFormed])
  let x := Quote.bvar (sig := S.sig) (Γ := Γ) (A := .var 0) 1 rfl trivial
  let y := Quote.bvar (sig := S.sig) (Γ := Γ) (A := .var 0) 0 rfl trivial
  let body := ((f.app x).equal (f.app y)).imp (x.equal y)
  (Quote.lam (A := .var 0) trivial (Quote.lam (A := .var 0) trivial body).all).all

theorem holds_iff (M : Model.{u} S.sig) (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ) :
    Holds M ρ ν quotation.{u}.term ↔ Function.Injective (box M ρ) := by
  rw [quotation.holds_iff]
  simp [claim, Function.Injective]

example (x : (points.{u} S).Model) :
    (HOLProp.ofQuote quotation.{u}).meaning x ↔ Function.Injective (box x.1 x.2.1) := by
  rw [HOLProp.meaning_ofQuote]
  simp [claim, Function.Injective]

/-- Specialize the scheme and both binders to Booleans. -/
example (M : Model.{u} S.sig) (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ) :
    Holds M ρ ν (quotation.{u}.tySubst (fun _ => .bool) (fun _ => trivial)).term ↔
      Function.Injective (box M (fun _ => Carrier.bool)) :=
  (Holds.tySubst_iff quotation.{u}.typing (fun _ => .bool) (fun _ => trivial)).trans (holds_iff M _ _)

noncomputable def sentence : Silmaril.Logic.Institution.Metatheory.HOL.Seq S :=
  closedSen (HOLProp.ofQuote quotation.{0})

open CategoryTheory
open Silmaril.Logic.Institution.Metatheory.HOL

theorem some_satisfies : (inst.obj S).Sat (Discrete.mk (model.{u} true)) sentence :=
  fun ρ ν _ => (holds_iff _ ρ ν).mpr (fun _ _ h => Option.some.inj h)

theorem none_refutes : ¬ (inst.obj S).Sat (Discrete.mk (model.{0} false)) sentence := fun h => by
  let ρ : TypeValuation := fun _ => Carrier.bool
  have hi := (holds_iff _ ρ _).mp (h ρ (anyEnv _ ρ) (fun p hp => (Finset.notMem_empty p hp).elim))
  exact Bool.noConfusion (congrArg ULift.down (hi (a₁ := ⟨true⟩) (a₂ := ⟨false⟩) rfl))

/-- The countermodel survives adding uninterpreted symbols. -/
example {T : HolSig} (h : S ≤ T) : ¬ (sentence.map h).shallow (Model.expand h (model.{0} false)) := by
  rw [Seq.shallow_map, Model.reduct_expand, ← sat_iff_shallow]
  exact none_refutes

/-- The classical theory alone cannot prove the constructor law. -/
theorem not_derived : ¬ Derives S.sig classicalTheory ∅ sentence.concl :=
  fun d => none_refutes (d.sound (model false) (model false).models_classical)

end Box
end Silmaril.Consequence.HOL.ShallowExamples
