module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Hidden.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
public import Silmaril.Semantics.ITree.Thms

public section

open Silmaril.Isotope.LetIter.Semantics.Categorical.AbortCounterexample (signature)

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named.HiddenProofs

open Hidden

local instance : HasTy Bool (Ty Empty) := signature.hasTy
local instance : HasEff Bool Bool := signature.hasEff

/-- With the empty slot bound, abort on it equates the two injections. -/
theorem closed_eq :
    AbortEquiv false (Ctx.nil : Ctx Empty (Ty Empty)) (.snoc .nil .empty)
      (.inl .unit : Tm Empty Bool 1) (.inr .unit) bool := by
  have hx : HasType Bool (Ctx.nil : Ctx Empty (Ty Empty)) (.snoc .nil .empty)
      (.abort (.bv 0) : Tm Empty Bool 1) Ty.unit := .abort .bv
  have hp : Pure false (.abort (.bv 0) : Tm Empty Bool 1) := .abort .bv
  have hl : HasType Bool (Ctx.nil : Ctx Empty (Ty Empty)) (.snoc .nil .empty)
      (.let₁ (.abort (.bv 0)) (.inl .unit) : Tm Empty Bool 1) bool := .let₁ hx (.inl .unit)
  have hr : HasType Bool (Ctx.nil : Ctx Empty (Ty Empty)) (.snoc .nil .empty)
      (.let₁ (.abort (.bv 0)) (.inr .unit) : Tm Empty Bool 1) bool := .let₁ hx (.inr .unit)
  have betaL : Equiv false (Ctx.nil : Ctx Empty (Ty Empty)) (.snoc .nil .empty)
      (.let₁ (.abort (.bv 0)) (.inl .unit)) (.inl .unit) bool :=
    .ax (.structural (.letBeta hp)) hl (.inl .unit)
  have betaR : Equiv false (Ctx.nil : Ctx Empty (Ty Empty)) (.snoc .nil .empty)
      (.let₁ (.abort (.bv 0)) (.inr .unit)) (.inr .unit) bool :=
    .ax (.structural (.letBeta hp)) hr (.inr .unit)
  have swap : Equiv false (Ctx.nil : Ctx Empty (Ty Empty)) (.snoc .nil .empty)
      (.let₁ (.abort (.bv 0)) (.inl .unit)) (.let₁ (.abort (.bv 0)) (.inr .unit)) bool :=
    .ax (.structural (.emptyInitial _ _ _)) hl hr
  exact .equiv (betaL.symm.trans (swap.trans betaR))

/-- Without the slot, a direct interaction-tree evaluation separates them. -/
theorem nil_ne :
    ¬ AbortEquiv false (Ctx.nil : Ctx Empty (Ty Empty)) .nil
      (.inl .unit : Tm Empty Bool 0) (.inr .unit) bool := by
  intro h
  let F : Empty → Type 1 := fun x => x.elim
  let M : Isotope.Semantics.InstructionModel (Ty.denote F) Bool
      (Elgot.ITree.Tree (fun _ : Type => PEmpty)) := ⟨fun _ _ => Elgot.ITree.diverge⟩
  have pureM : M.RespectsPure (ε := Bool) := fun f hf => by cases f <;> exact absurd hf (by decide)
  have eq := Semantics.Categorical.denote_eq_of_abortEquiv_nil (ε := Bool) F M pureM h
    (.inl .unit) (.inr .unit) (fun i => i.elim0)
  simp [Derivation.denote] at eq
  change Elgot.ITree.ret _ = Elgot.ITree.ret _ at eq
  have values := Equiv.injective _ (Elgot.ITree.ret_inj.mp eq)
  exact Sum.inl_ne_inr values

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named.HiddenProofs
