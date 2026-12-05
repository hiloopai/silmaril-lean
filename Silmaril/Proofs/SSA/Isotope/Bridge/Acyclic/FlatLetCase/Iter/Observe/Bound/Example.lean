module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Bound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Example.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Example.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Thms

/-! # Proofs: the polling loops are not finitely certifiable -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.BoundExample

open RunExample (PollOp pollG rowU pollW evInl)
open SimulateExample (pollLoop pollBodyD xCtx)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (encEnv)

theorem length_pow_of {E : Type} (e : E) : ∀ k : Nat, ((FreeMonoid.of e) ^ k).toList.length = k
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, FreeMonoid.toList_mul, List.length_append, length_pow_of e k]
    rfl

/-- The environment `x = ()`. -/
abbrev ρx : Isotope.Semantics.BoundEnv (CVal Unit PollOp) xCtx :=
  Isotope.Semantics.BoundEnv.snoc (fun i => i.elim0) (PUnit.unit : CVal Unit PollOp Ty.unit)

theorem pollLoop_not_finite_proof {u : LetCase.LocallyNameless.Tm Empty PollOp 1}
    (hu : LetCase.LocallyNameless.HasType PollOp (Ctx.nil : Ctx Empty (Ty Unit)) xCtx u Ty.unit) :
    ¬ LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) xCtx pollLoop
      (Morphism.CaseIter.embed u) Ty.unit := by
  obtain ⟨da⟩ := LetIter.LocallyNameless.Derivation.ofHasType (Φ := PollOp) (Γ := (Ctx.nil : Ctx Empty (Ty Unit)))
    (β := xCtx) (t := pollLoop) (A := Ty.unit)
    (.iter (Morphism.CaseIter.embed_hasType .unit) (Morphism.CaseIter.embed_hasType (pollBodyD Ty.unit).toHasType))
  refine not_abortEquiv_embed (RunExample.choiceTotal_false (fun _ _ => none)) da ρx (fun N => ?_) hu
  exact ⟨_, SimulateExample.pollLoop_pending _ _ rfl (N + 1), by rw [length_pow_of]; exact Nat.lt_succ_self N⟩

theorem pollG_not_finite_proof {u : LetCase.LocallyNameless.Tm Empty PollOp 1}
    (hu : LetCase.LocallyNameless.HasType PollOp (Ctx.nil : Ctx Empty (Ty Unit)) xCtx u (.coprod .unit .empty)) :
    ¬ LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) xCtx (graphTm pollG rowU)
      (Morphism.CaseIter.embed u) (.coprod .unit .empty) := by
  refine not_abortEquiv_embed (RunExample.choiceTotal_false (fun _ _ => none)) pollW.graphD ρx (fun N => ?_) hu
  exact ⟨_, RunExample.poll_pending _ _ rfl (N + 1), by rw [length_pow_of]; exact Nat.lt_succ_self N⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.BoundExample
