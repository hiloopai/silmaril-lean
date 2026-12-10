module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Defs
public import Silmaril.Logic.Isabelle.Derivation.Thms

@[expose] public section

/-! # Worked proofs in the object presentation -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF

open HOLLight Syntax
open HOL.Shallow.Quote (all eq imp trueprop)
open Isabelle.Derivation (Proof)
open Institution.Metatheory (HolSig)

universe u
variable {S : HolSig}

def Law.proof (l : Law) (h : signature ≤ S) : Proof (axioms.obj S) ∅ [] [] l.sentence.val :=
  .extra (l.sentence.map h) (.inl (.inr ⟨h, l, rfl⟩))

def Rule.proof (k : Rule) (h : signature ≤ S) : Proof (axioms.obj S) ∅ [] [] k.sentence.val :=
  .extra (k.sentence.map h) (.inr ⟨h, k, rfl⟩)

namespace Derivation

local infixl:75 " ⬝ " => HOLLight.Shallow.Quote.app
local infixr:25 " ⟹ᵢ " => imp
local infix:50 " ≡ᵢ " => eq
local infix:50 " ⊑ᵢ " => Syntax.le

/-- Beta already has a proof from the typedef laws, without any derived rule leaf. -/
def betaProof : Proof (definitions.obj signature) ∅ [] [] Rule.beta.sentence.val :=
  let f := var.{0} (Γ := [D, endo]) wfEndo 1
  let x := var.{0} (Γ := [D, endo]) wfD 0
  let guard := trueprop (cont ⬝ f)
  let leaf : Proof (definitions.obj signature) ∅ [] [] Law.repAbs.sentence.val :=
    .extra Law.repAbs.sentence (.inr ⟨le_rfl, .repAbs, rfl⟩)
  let collapse := Proof.allE f.typing (.reuse leaf)
  let ap := rep ⬝ (Syntax.abs ⬝ f) ⬝ x
  let y := var.{0} (Γ := [endo, D, endo]) wfD 1
  let body := rep ⬝ (Syntax.abs ⬝ var wfEndo 2) ⬝ y ≡ᵢ var wfEndo 0 ⬝ y
  .allI wfEndo (by simp) <| .allI wfD (by simp) <| .impI guard.wf <|
    .substEq body.wf (.impE collapse (.hyp guard.wf (.head _))) (.refl ap.typing)

/-- Fixrec.fix_bottom_iff is a derived proposition, with no strictness
assumption on the admitted functions. -/
def fixBottom : HOL.Shallow.Quote.{u} signature [] (fun M _ _ _ _ =>
    ∀ F, (read M).fix F = (read M).bottom ↔ (read M).rep F (read M).bottom = (read M).bottom) :=
  all wfC (HOL.Shallow.Quote.propEq (fix ⬝ var wfC 0 ≡ᵢ bottom) (rep ⬝ var wfC 0 ⬝ bottom ≡ᵢ bottom))

/-- Unfold and substitute for the forward implication. For the reverse,
use leastness at bottom, minimality and antisymmetry. -/
def fixBottomProof : Proof (axioms.obj signature) ∅ [] [] fixBottom.{0}.formula :=
  let F := var.{0} (Γ := [C]) wfC 0
  let μ := fix ⬝ F
  let b := bottom.{0} (Γ := [C])
  let arg := var.{0} (Γ := [D, C]) wfD 0
  let p := μ ≡ᵢ b
  let q := rep ⬝ F ⬝ b ≡ᵢ b
  .allI wfC (by simp) <| .propEqI
    (.impI p.wf <|
      let unfoldFix := Proof.allE F.typing (.reuse (Rule.fixEq.proof le_rfl))
      let swap := arg ≡ᵢ fix ⬝ var wfC 1
      let body := rep ⬝ var wfC 1 ⬝ arg ≡ᵢ arg
      let backward := Proof.substEq swap.wf unfoldFix (.refl μ.typing)
      .substEq body.wf (.hyp p.wf (.head _)) backward)
    (.impI q.wf <|
      let strict := Proof.hyp q.wf (.head _)
      let prefixed := arg ⊑ᵢ bottom
      let swap := arg ≡ᵢ rep ⬝ var wfC 1 ⬝ bottom
      let backwards := Proof.substEq swap.wf strict (.refl (rep ⬝ F ⬝ b).typing)
      let least := Proof.allE b.typing (.allE F.typing (.reuse (Rule.fixLeastBelow.proof le_rfl)))
      let anti := Proof.allE b.typing (.allE μ.typing (.reuse (Law.belowAntisym.proof le_rfl)))
      let reflexive := Proof.allE b.typing (.reuse (Law.belowRefl.proof le_rfl))
      let minimal := Proof.allE μ.typing (.reuse (Law.minimal.proof le_rfl))
      let small := Proof.substEq prefixed.wf backwards reflexive
      .impE (.impE anti (.impE least small)) minimal)

/-- Fixrec.cont_fix_ind, for ordinary HOL functions known to be continuous. -/
def contFixInd : HOL.Shallow.Quote.{u} signature [] (fun M _ _ _ _ =>
    ∀ f P, Carrier.Truth ((read M).cont f) → Carrier.Truth ((read M).adm P) →
      Carrier.Truth (P (read M).bottom) →
      (∀ x, Carrier.Truth (P x) → Carrier.Truth (P (f x))) →
      Carrier.Truth (P ((read M).fix ((read M).abs f)))) :=
  all wfEndo <| all wfPred <|
    trueprop (cont ⬝ var wfEndo 1) ⟹ᵢ trueprop (adm ⬝ var wfPred 0) ⟹ᵢ trueprop (var wfPred 0 ⬝ bottom) ⟹ᵢ
    all wfD (trueprop (var wfPred 1 ⬝ var wfD 0) ⟹ᵢ trueprop (var wfPred 1 ⬝ (var wfEndo 2 ⬝ var wfD 0))) ⟹ᵢ
    trueprop (var wfPred 0 ⬝ (fix ⬝ (Syntax.abs ⬝ var wfEndo 1)))

/-- Specialize fix_ind at Abs_cfun f, then substitute under the step binder.
The equation rep (abs f) = f is available only after discharging cont f. -/
def contFixIndProof : Proof (axioms.obj signature) ∅ [] [] contFixInd.{0}.formula :=
  let f := var.{0} (Γ := [pred, endo]) wfEndo 1
  let P := var.{0} (Γ := [pred, endo]) wfPred 0
  let guard := trueprop (cont ⬝ f)
  let Q := var.{0} (Γ := [endo, pred, endo]) wfPred 1
  let body := trueprop (adm ⬝ Q) ⟹ᵢ trueprop (Q ⬝ bottom) ⟹ᵢ
    all wfD (trueprop (var wfPred 2 ⬝ var wfD 0) ⟹ᵢ
      trueprop (var wfPred 2 ⬝ (var wfEndo 1 ⬝ var wfD 0))) ⟹ᵢ
    trueprop (Q ⬝ (fix ⬝ (Syntax.abs ⬝ var wfEndo 2)))
  let specialize := Proof.allE P.typing (.allE (Syntax.abs ⬝ f).typing (.reuse (Rule.fixInd.proof le_rfl)))
  let repAbs := Proof.allE f.typing (.reuse (Law.repAbs.proof le_rfl))
  .allI wfEndo (by simp) <| .allI wfPred (by simp) <| .impI guard.wf <|
    .substEq body.wf (.impE repAbs (.hyp guard.wf (.head _))) specialize

end Derivation
end Silmaril.Logic.Isabelle.Logics.HOLCF
