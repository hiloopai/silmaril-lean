module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Signature

@[expose] public section

/-! # Structural Pure quotations of the HOLCF laws and derived rules -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF

open HOLLight Syntax
open HOL.Shallow.Quote (trueprop eq propEq imp all)
open HOLLight.Shallow.Quote (lam)

universe u

namespace Syntax

variable {Γ : List Ty}

/-- Quotations of bound variables. Zero names the innermost binder. -/
def var {A : Ty} (wf : A.WellFormed signature.sig.tyOps) (i : Nat)
    (h : Γ[i]? = some A := by rfl) := HOLLight.Shallow.Quote.bvar.{u} i h wf

def falseProp : HOL.Shallow.Quote.{u} signature Γ (fun _ _ _ _ _ => False) :=
  ⟨.trueprop Tm.falsity, HasType.falsity, fun M ρ ν π η =>
    ((trueprop HOLLight.Shallow.Quote.falsity).holds M ρ ν π η).trans
      (iff_false_intro Carrier.not_truth_falsity)⟩

end Syntax

local infixl:75 " ⬝ " => HOLLight.Shallow.Quote.app

/-- A comparison expands to an application of the declared order predicate. -/
def Syntax.le {Γ : List Ty} {s t : HOLLight.Shallow.Term.{u} signature.sig Γ D}
    (x : HOLLight.Shallow.Quote _ _ _ s) (y : HOLLight.Shallow.Quote _ _ _ t) :=
  trueprop (below ⬝ x ⬝ y)

local infixr:25 " ⟹ᵢ " => imp
local infix:50 " ≡ᵢ " => eq
local infix:50 " ⊑ᵢ " => Syntax.le
local notation "i₀" => var wfI 0
local notation "x₀" => var wfD 0
local notation "x₁" => var wfD 1
local notation "F₀" => var wfC 0
local notation "F₁" => var wfC 1

-- In these expressions the sequence is the nearest binder before introducing
-- the index. For maps, n is the index of the sequence under both new binders.
local notation "chainY" => all wfI (var wfSeq 1 ⬝ i₀ ⊑ᵢ var wfSeq 1 ⬝ (suc ⬝ i₀))
local notation "chainF" n:arg => all wfI (all wfD
  (rep ⬝ (var wfMaps n ⬝ var wfI 1) ⬝ x₀ ⊑ᵢ rep ⬝ (var wfMaps n ⬝ (suc ⬝ var wfI 1)) ⬝ x₀))
local notation "lubF" n:arg => Syntax.abs ⬝
  lam wfD (lub ⬝ lam wfI (rep ⬝ (var wfMaps n ⬝ i₀) ⬝ x₁))

/-- Structural certificates for the class laws and definitions.
The index of each certificate is its meaning in the signature's interpretation. -/
def Law.quote (l : Law) :
    HOL.Shallow.Quote.{u} signature [] (fun M _ _ _ _ => (read M).law l) :=
  match l with
  | .sucNeZero => all wfI (suc ⬝ i₀ ≡ᵢ zero ⟹ᵢ falseProp)
  | .sucInj => all wfI <| all wfI (suc ⬝ var wfI 1 ≡ᵢ suc ⬝ i₀ ⟹ᵢ var wfI 1 ≡ᵢ i₀)
  | .natInd => all wfIPred <| trueprop (var wfIPred 0 ⬝ zero) ⟹ᵢ
      all wfI (trueprop (var wfIPred 1 ⬝ i₀) ⟹ᵢ trueprop (var wfIPred 1 ⬝ (suc ⬝ i₀))) ⟹ᵢ
      all wfI (trueprop (var wfIPred 1 ⬝ i₀))
  | .belowRefl => all wfD (x₀ ⊑ᵢ x₀)
  | .belowTrans => all wfD <| all wfD <| all wfD (var wfD 2 ⊑ᵢ x₁ ⟹ᵢ x₁ ⊑ᵢ x₀ ⟹ᵢ var wfD 2 ⊑ᵢ x₀)
  | .belowAntisym => all wfD <| all wfD (x₁ ⊑ᵢ x₀ ⟹ᵢ x₀ ⊑ᵢ x₁ ⟹ᵢ x₁ ≡ᵢ x₀)
  | .minimal => all wfD (bottom ⊑ᵢ x₀)
  | .cpo => all wfSeq <| chainY ⟹ᵢ all wfD
      (propEq (all wfI (var wfSeq 2 ⬝ i₀ ⊑ᵢ x₁)) (lub ⬝ var wfSeq 1 ⊑ᵢ x₀))
  | .contDef => all wfEndo <| propEq (trueprop (cont ⬝ var wfEndo 0)) <|
      all wfSeq <| chainY ⟹ᵢ all wfD (propEq (all wfI (var wfEndo 3 ⬝ (var wfSeq 2 ⬝ i₀) ⊑ᵢ x₁))
        (var wfEndo 2 ⬝ (lub ⬝ var wfSeq 1) ⊑ᵢ x₀))
  | .admDef => all wfPred <| propEq (trueprop (adm ⬝ var wfPred 0)) <| all wfSeq <|
      chainY ⟹ᵢ all wfI (trueprop (var wfPred 2 ⬝ (var wfSeq 1 ⬝ i₀))) ⟹ᵢ
        trueprop (var wfPred 1 ⬝ (lub ⬝ var wfSeq 0))
  | .repCont => all wfC (trueprop (cont ⬝ (rep ⬝ F₀)))
  | .repAbs => all wfEndo
      (trueprop (cont ⬝ var wfEndo 0) ⟹ᵢ rep ⬝ (Syntax.abs ⬝ var wfEndo 0) ≡ᵢ var wfEndo 0)
  | .absRep => all wfC (Syntax.abs ⬝ (rep ⬝ F₀) ≡ᵢ F₀)
  | .iterateZero => all wfC <| all wfD (iterate ⬝ F₁ ⬝ x₀ ⬝ zero ≡ᵢ x₀)
  | .iterateSuc => all wfC <| all wfD <| all wfI
      (iterate ⬝ var wfC 2 ⬝ x₁ ⬝ (suc ⬝ i₀) ≡ᵢ rep ⬝ var wfC 2 ⬝ (iterate ⬝ var wfC 2 ⬝ x₁ ⬝ i₀))
  | .fixDef => all wfC (fix ⬝ F₀ ≡ᵢ lub ⬝ (iterate ⬝ F₀ ⬝ bottom))

/-- Structural certificates for the derived rules, including their guards. -/
def Rule.quote (r : Rule) :
    HOL.Shallow.Quote.{u} signature [] (fun M _ _ _ _ => (read M).rule r) :=
  match r with
  | .beta => all wfEndo <| all wfD
      (trueprop (cont ⬝ var wfEndo 1) ⟹ᵢ rep ⬝ (Syntax.abs ⬝ var wfEndo 1) ⬝ x₀ ≡ᵢ var wfEndo 1 ⬝ x₀)
  | .mono => all wfC <| all wfD <| all wfD (x₁ ⊑ᵢ x₀ ⟹ᵢ rep ⬝ var wfC 2 ⬝ x₁ ⊑ᵢ rep ⬝ var wfC 2 ⬝ x₀)
  | .lubApp => all wfMaps <| all wfSeq <| chainF 3 ⟹ᵢ chainY ⟹ᵢ
      lub ⬝ lam wfI (rep ⬝ (var wfMaps 2 ⬝ i₀) ⬝ (var wfSeq 1 ⬝ i₀)) ≡ᵢ rep ⬝ lubF 3 ⬝ (lub ⬝ var wfSeq 0)
  | .fixCont => all wfMaps <| chainF 2 ⟹ᵢ fix ⬝ lubF 2 ≡ᵢ lub ⬝ lam wfI (fix ⬝ (var wfMaps 1 ⬝ i₀))
  | .fixEq => all wfC (fix ⬝ F₀ ≡ᵢ rep ⬝ F₀ ⬝ (fix ⬝ F₀))
  | .fixLeastBelow => all wfC <| all wfD (rep ⬝ F₁ ⬝ x₀ ⊑ᵢ x₀ ⟹ᵢ fix ⬝ F₁ ⊑ᵢ x₀)
  | .iterateBelowFix => all wfC <| all wfI (iterate ⬝ F₁ ⬝ bottom ⬝ i₀ ⊑ᵢ fix ⬝ F₁)
  | .fixInd => all wfC <| all wfPred <|
      trueprop (adm ⬝ var wfPred 0) ⟹ᵢ trueprop (var wfPred 0 ⬝ bottom) ⟹ᵢ
      all wfD (trueprop (var wfPred 1 ⬝ x₀) ⟹ᵢ trueprop (var wfPred 1 ⬝ (rep ⬝ var wfC 2 ⬝ x₀))) ⟹ᵢ
      trueprop (var wfPred 0 ⬝ (fix ⬝ F₁))

end Silmaril.Logic.Isabelle.Logics.HOLCF
