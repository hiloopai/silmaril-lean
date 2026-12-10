module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Signature

@[expose] public section

/-! # Structural Pure quotations of the HOLCF laws and derived rules -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF

open HOLLight Syntax
open HOL.Shallow.Quote (all eq imp propEq trueprop)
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
local infixr:25 " ⟹ᵢ " => imp
local infix:50 " ≡ᵢ " => eq

/-- A comparison expands to an application of the declared order predicate. -/
def Syntax.le {Γ : List Ty} {s t : HOLLight.Shallow.Term.{u} signature.sig Γ D}
    (x : HOLLight.Shallow.Quote _ _ _ s) (y : HOLLight.Shallow.Quote _ _ _ t) :=
  trueprop (below ⬝ x ⬝ y)

local infix:50 " ⊑ᵢ " => Syntax.le

/-- Chain condition for the most recently bound sequence. -/
def Syntax.chain {Γ : List Ty} : HOL.Shallow.Quote.{u} signature (seq :: Γ)
    (fun M _ _ _ η => (read M).chain (η 0 seq rfl)) :=
  all wfI (var wfSeq 1 ⬝ var wfI 0 ⊑ᵢ var wfSeq 1 ⬝ (suc ⬝ var wfI 0))

/-- Comparison at every input, using Cfun.cfun_below_iff. -/
def Syntax.mapChain {Γ : List Ty} (i : ℕ) (h : Γ[i]? = some mapSeq := by rfl) :
    HOL.Shallow.Quote.{u} signature Γ (fun M _ _ _ η => (read M).mapChain (η i mapSeq h)) :=
  all wfI (all wfD
    (rep ⬝ (var wfMaps (i + 2) h ⬝ var wfI 1) ⬝ var wfD 0 ⊑ᵢ
      rep ⬝ (var wfMaps (i + 2) h ⬝ (suc ⬝ var wfI 1)) ⬝ var wfD 0))

/-- Expand the function lub into a continuous abstraction of pointwise lubs. -/
def Syntax.mapLub {Γ : List Ty} (i : ℕ) (h : Γ[i]? = some mapSeq := by rfl) :
    HOLLight.Shallow.Quote.{u} signature.sig Γ C (fun M _ _ η => (read M).mapLub (η i mapSeq h)) :=
  let f := Syntax.abs.{u} (Γ := Γ) ⬝
    lam wfD (lub ⬝ lam wfI (rep ⬝ (var wfMaps (i + 2) h ⬝ var wfI 0) ⬝ var wfD 1))
  f

/-- These sentences quantify over actual object functions, predicates and sequences. -/
def Law.quote (l : Law) :
    HOL.Shallow.Quote.{u} signature [] (fun M _ _ _ _ => (read M).law l) :=
  match l with
  | .sucNeZero => all wfI (suc ⬝ var wfI 0 ≡ᵢ zero ⟹ᵢ falseProp)
  | .sucInj => all wfI (all wfI
      (suc ⬝ var wfI 1 ≡ᵢ suc ⬝ var wfI 0 ⟹ᵢ var wfI 1 ≡ᵢ var wfI 0))
  | .natInd => all wfIPred (trueprop (var wfIPred 0 ⬝ zero) ⟹ᵢ
      all wfI (trueprop (var wfIPred 1 ⬝ var wfI 0) ⟹ᵢ trueprop (var wfIPred 1 ⬝ (suc ⬝ var wfI 0))) ⟹ᵢ
      all wfI (trueprop (var wfIPred 1 ⬝ var wfI 0)))
  | .belowRefl => all wfD (var wfD 0 ⊑ᵢ var wfD 0)
  | .belowTrans => all wfD (all wfD (all wfD
      (var wfD 2 ⊑ᵢ var wfD 1 ⟹ᵢ var wfD 1 ⊑ᵢ var wfD 0 ⟹ᵢ var wfD 2 ⊑ᵢ var wfD 0)))
  | .belowAntisym => all wfD (all wfD
      (var wfD 1 ⊑ᵢ var wfD 0 ⟹ᵢ var wfD 0 ⊑ᵢ var wfD 1 ⟹ᵢ var wfD 1 ≡ᵢ var wfD 0))
  | .minimal => all wfD (bottom ⊑ᵢ var wfD 0)
  | .cpo => all wfSeq (chain ⟹ᵢ all wfD (propEq
      (all wfI (var wfSeq 2 ⬝ var wfI 0 ⊑ᵢ var wfD 1))
      (lub ⬝ var wfSeq 1 ⊑ᵢ var wfD 0)))
  | .contDef => all wfEndo (propEq (trueprop (cont ⬝ var wfEndo 0))
      (all wfSeq (chain ⟹ᵢ all wfD (propEq
        (all wfI (var wfEndo 3 ⬝ (var wfSeq 2 ⬝ var wfI 0) ⊑ᵢ var wfD 1))
        (var wfEndo 2 ⬝ (lub ⬝ var wfSeq 1) ⊑ᵢ var wfD 0)))))
  | .admDef => all wfPred (propEq (trueprop (adm ⬝ var wfPred 0))
      (all wfSeq (chain ⟹ᵢ all wfI (trueprop (var wfPred 2 ⬝ (var wfSeq 1 ⬝ var wfI 0))) ⟹ᵢ
        trueprop (var wfPred 1 ⬝ (lub ⬝ var wfSeq 0)))))
  | .repCont => all wfC (trueprop (cont ⬝ (rep ⬝ var wfC 0)))
  | .repAbs => all wfEndo (trueprop (cont ⬝ var wfEndo 0) ⟹ᵢ
      rep ⬝ (Syntax.abs ⬝ var wfEndo 0) ≡ᵢ var wfEndo 0)
  | .absRep => all wfC (Syntax.abs ⬝ (rep ⬝ var wfC 0) ≡ᵢ var wfC 0)
  | .iterateZero => all wfC (all wfD (iterate ⬝ var wfC 1 ⬝ var wfD 0 ⬝ zero ≡ᵢ var wfD 0))
  | .iterateSuc => all wfC (all wfD (all wfI
      (iterate ⬝ var wfC 2 ⬝ var wfD 1 ⬝ (suc ⬝ var wfI 0) ≡ᵢ
        rep ⬝ var wfC 2 ⬝ (iterate ⬝ var wfC 2 ⬝ var wfD 1 ⬝ var wfI 0))))
  | .fixDef => all wfC (fix ⬝ var wfC 0 ≡ᵢ lub ⬝ (iterate ⬝ var wfC 0 ⬝ bottom))

/-- The side conditions on abstraction, leastness and Scott induction are explicit. -/
def Rule.quote (r : Rule) :
    HOL.Shallow.Quote.{u} signature [] (fun M _ _ _ _ => (read M).rule r) :=
  match r with
  | .beta => all wfEndo (all wfD (trueprop (cont ⬝ var wfEndo 1) ⟹ᵢ
      rep ⬝ (Syntax.abs ⬝ var wfEndo 1) ⬝ var wfD 0 ≡ᵢ var wfEndo 1 ⬝ var wfD 0))
  | .mono => all wfC (all wfD (all wfD (var wfD 1 ⊑ᵢ var wfD 0 ⟹ᵢ
      rep ⬝ var wfC 2 ⬝ var wfD 1 ⊑ᵢ rep ⬝ var wfC 2 ⬝ var wfD 0)))
  | .lubApp => all wfMaps (all wfSeq (mapChain 1 ⟹ᵢ chain ⟹ᵢ
      lub ⬝ lam wfI (rep ⬝ (var wfMaps 2 ⬝ var wfI 0) ⬝ (var wfSeq 1 ⬝ var wfI 0)) ≡ᵢ
        rep ⬝ mapLub 1 ⬝ (lub ⬝ var wfSeq 0)))
  | .fixCont => all wfMaps (mapChain 0 ⟹ᵢ
      fix ⬝ mapLub 0 ≡ᵢ lub ⬝ lam wfI (fix ⬝ (var wfMaps 1 ⬝ var wfI 0)))
  | .fixEq => all wfC (fix ⬝ var wfC 0 ≡ᵢ rep ⬝ var wfC 0 ⬝ (fix ⬝ var wfC 0))
  | .fixLeastBelow => all wfC (all wfD
      (rep ⬝ var wfC 1 ⬝ var wfD 0 ⊑ᵢ var wfD 0 ⟹ᵢ fix ⬝ var wfC 1 ⊑ᵢ var wfD 0))
  | .iterateBelowFix => all wfC (all wfI
      (iterate ⬝ var wfC 1 ⬝ bottom ⬝ var wfI 0 ⊑ᵢ fix ⬝ var wfC 1))
  | .fixInd => all wfC (all wfPred (trueprop (adm ⬝ var wfPred 0) ⟹ᵢ
      trueprop (var wfPred 0 ⬝ bottom) ⟹ᵢ
      all wfD (trueprop (var wfPred 1 ⬝ var wfD 0) ⟹ᵢ
        trueprop (var wfPred 1 ⬝ (rep ⬝ var wfC 2 ⬝ var wfD 0))) ⟹ᵢ
      trueprop (var wfPred 0 ⬝ (fix ⬝ var wfC 1))))

end Silmaril.Logic.Isabelle.Logics.HOLCF
