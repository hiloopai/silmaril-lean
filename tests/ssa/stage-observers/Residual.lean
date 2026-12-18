module

import Silmaril.SSA.StageObservers.Thms
import Silmaril.SSA.Krishnaswami.Seg.Trees.Thms
import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms
import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Thms
import all tests.ssa.«stage-observers».Rounds
import all tests.ssa.«stage-observers».Unbounded

/-! A tag carried through every round of the one-lock program.
The reduction still has a case to handle when the map erases a name.
The concrete loops agree by Neel Krishnaswami's uniformity for literal trees. -/

namespace SSA.Pool.StageObservers.Lock

open Nom SepAlg SSA.Designated.SC.Std LockBudget
open SSA.Designated.Ref (Model)
open scoped ProdAlg Pointwise

noncomputable section
attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

abbrev Tagged := ℕ × LockBudget.Stage
abbrev project : Tagged → LockBudget.Stage := Prod.snd
abbrev label (n : ℕ) : Unit ⊕ LockBudget.Stage → (thr ℕ).Tr (Unit ⊕ Tagged) := Tree.rmap (fun a => (n, a))
def tagged (z : Tagged) := Tree.bind (LockBudget.body z.2) (label z.1)
abbrev Inv (X : Type) := Machine.namesPost (HalfShare X)

private theorem reading (z : Tagged) :
    Tree.bind (tagged z) (Tree.rmap project) = LockBudget.body (project z) := by
  rw [tagged, Tree.bind_assoc]
  conv_rhs => rw [← Tree.bind_ret (LockBudget.body (project z))]
  refine congrArg _ (funext ?_)
  rintro (y | a) <;> exact Tree.ret_bind ..

private theorem bodyValid (K : Finset ℕ) (sub : names ⊆ K) (a : LockBudget.Stage) :
    ValidRuns (model ℕ).Mt (thr ℕ).sem (fun L => sumPost Set.univ (Inv LockBudget.Stage L))
      (fun _ => ∅) K (LockBudget.body a) (share false) := by
  refine (((validRound a).mono sub).names Heap.w1).conseq ?_ (fun _ => subset_rfl)
  rintro _ ⟨y | x, p⟩ h
  · exact True.intro
  · exact h

private theorem equivLabel (π : FinPerm ℕ) (n : ℕ) (y : Unit ⊕ LockBudget.Stage) :
    π • label n y = label (π n) y := by
  cases y <;> exact Tree.smul_ret π _

theorem laws : UnifHypR (model ℕ).Mt (thr ℕ).sem (Inv Tagged) (Inv LockBudget.Stage) names
    tagged LockBudget.body project := by
  have w := Heap.w1 (𝔸 := ℕ)
  have pers := Model.mt_persAct (I := model ℕ) SSA.Std.localActD16 w
  have eqv := Model.mt_equivariant (I := model ℕ) SSA.Std.equivariantD16
  have ni := Model.mt_noInvent (I := model ℕ) SSA.Std.noInventD16 w
  have supported : FunSupports (↑names : Set ℕ) LockBudget.body := fun π fix a => (validRound a).sup π fix
  refine ⟨w, pers, eqv, ni, (thr ℕ).sem_smul,
    fun _ _ sub _ m => ⟨m.1, m.2.trans sub⟩, fun _ _ sub _ m => ⟨m.1, m.2.trans sub⟩,
    ?_, supported, fun _ _ _ => rfl, ?_, ?_, fun _ _ _ m => m⟩
  · intro π fix z
    rw [tagged, Tree.smul_bind, supported π fix]
    refine congrArg _ (funext ?_)
    rintro (y | x) <;> exact equivLabel π z.1 _
  · rintro K z p sub sup ⟨rfl, _⟩
    have keep : Supports (↑K : Set ℕ) z.1 := fun π fix => congrArg Prod.fst (Tree.supports_of_ret sup π fix)
    have lab : FunSupports (↑K : Set ℕ) (label z.1) := by
      intro π fix y
      rw [equivLabel, show π z.1 = z.1 from keep π fix]
      cases y <;> rfl
    refine ValidRuns.bind w pers eqv ni (thr ℕ).sem_smul lab subset_rfl (bodyValid K sub z.2) ?_
    rintro L (y | x) r larger _ mem
    · exact ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => True.intro)
    · refine ValidRuns.ret ?_ (fun _ sub => ⟨mem.1, mem.2.trans sub⟩)
      intro π fix
      rw [Tree.smul_ret]
      exact congrArg (fun i => Tree.ret (Sum.inr (i, x) : Unit ⊕ Tagged)) (keep.mono (Finset.coe_subset.mpr larger) π fix)
  · rintro K a p sub _ ⟨rfl, _⟩
    exact bodyValid K sub a

theorem cmp : StageForward.Compare (model ℕ).Mt (thr ℕ).sem (Inv Tagged) names tagged LockBudget.body project := by
  rintro K z p sub _ ⟨rfl, _⟩
  rw [reading]
  exact LeR.refl ((bodyValid K sub z.2).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))

private theorem eraseCut (n : ℕ) (z : Tagged) : Tree.cutOff tagged (fun _ => ⊥) n z =
    Tree.cutOff LockBudget.body (fun _ => ⊥) n (project z) := by
  induction n generalizing z with
  | zero =>
    exact (Tree.ret_bind (Sum.inr z) (Sum.elim Tree.ret (fun _ => ⊥))).trans
      (Tree.ret_bind (Sum.inr (project z)) (Sum.elim Tree.ret (fun _ => ⊥))).symm
  | succ n ih =>
    rw [Tree.cutOff_succ, Tree.cutOff_succ, tagged, Tree.bind_assoc]
    refine congrArg _ (funext ?_)
    rintro (y | x)
    · exact Tree.ret_bind ..
    · exact (Tree.ret_bind ..).trans (ih (z.1, x))

abbrev D := insert 3 names
abbrev input : Tagged := (3, .extra)
abbrev state := Cfg.one table 2 (Tree.dagger tagged input) (share false) none

/-- Even the input actually used for the run violates the name bound. -/
theorem erased : ¬ (supp (𝔸 := ℕ) input ⊆ names ∪ supp (project input) ∪ supp (share false)) := by
  intro h
  have small : supp (𝔸 := ℕ) input ⊆ names :=
    h.trans (Finset.union_subset (Finset.union_subset subset_rfl (supp_subset fun _ _ => rfl)) start.part)
  have fixed := (supports_iff_supp.mpr small) (FinPerm.swap 3 4) (by simp [names]; exact ⟨rfl, rfl, rfl⟩)
  exact (by decide : (4 : ℕ) ≠ 3) (congrArg Prod.fst fixed)

/-- All the residual test hypotheses hold simultaneously. The actual public
loop also marks infinitely, so this example gives no failure of transfer. -/
theorem residual :
    UnifHypR (model ℕ).Mt (thr ℕ).sem (Inv Tagged) (Inv LockBudget.Stage) names tagged LockBudget.body project ∧
    StageForward.Compare (model ℕ).Mt (thr ℕ).sem (Inv Tagged) names tagged LockBudget.body project ∧
    ¬ KeepsNames names (HalfShare Tagged) project ∧ names ⊆ D ∧
    Supports (↑D : Set ℕ) input ∧ (input, share false) ∈ Inv Tagged D ∧
    Start observer D table 2 (share false) none .wait ∧ Fits (thr ℕ).sem state (observer.part .wait) ∧
    Noncollecting observer ∧ NeedsPrincipal (model ℕ).Mt (thr ℕ).sem observer 2 (D, state, .wait) ∧
    ¬ MarksAtCutoff (model ℕ).Mt (thr ℕ).sem observer D table 2 tagged input (share false) none .wait ∧
    system.Inf (D, state, .wait) ∧ system.Inf (D, atStage (project input), .wait) := by
  have sub : names ⊆ D := Finset.subset_insert ..
  have sup : Supports (↑D : Set ℕ) input := fun π fix => Prod.ext (fix 3 (by simp [D])) rfl
  have mem : (input, share false) ∈ Inv Tagged D := ⟨rfl, start.part.trans sub⟩
  have st := start.mono sub
  have fit : Fits (thr ℕ).sem state (observer.part .wait) := fits_payload _ _
  have no : ¬ MarksAtCutoff (model ℕ).Mt (thr ℕ).sem observer D table 2 tagged input (share false) none .wait := by
    rintro ⟨n, hi⟩
    rw [eraseCut] at hi
    exact noCutoff D ⟨n, hi⟩
  have same := (Tree.dagger_unif LockBudget.body tagged project (fun z => (reading z).symm) input).symm
  refine ⟨laws, cmp, fun h => erased (h input _ rfl), sub, sup, mem, st, fit, necessary.1,
    needed_of_no_cutoff laws sub subset_rfl sup mem st fit no, no, ?_, (separated D).1⟩
  unfold state
  rw [same]
  exact (separated D).1

end
end SSA.Pool.StageObservers.Lock
