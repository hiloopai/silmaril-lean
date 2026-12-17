module

public import Silmaril.SSA.LocalDivergence.Runs.ObserverWorld.Payload.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ObserverWorld.Payload.Square

/-!
# Permanent and changing names in the lock test

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ObserverWorld.Payload

open Nom SepAlg Pool
open _root_.SSA.Designated.Ref.RunLimit
open SplitJoin (Owned)
open LockBudget (names data share holding predicate)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

private theorem formula : Supports (↑names : Set ℕ) predicate := by
  intro π fix
  change (⟨.ptAny (π 1), 0⟩ : _root_.SSA.Std.Fml ℕ) = predicate
  rw [fix 1 (by simp [names])]
  rfl

private theorem halves (b : Bool) : Supports (↑names : Set ℕ) (share b) :=
  supports_cell (by simp [names]) (supp_subset formula)

variable {π : FinPerm ℕ} (fix : ∀ k ∈ names, π k = k)

include fix in
private theorem value (i : ℕ) : π • data (.name i) = data (.name (π i)) := by
  refine Prod.ext ?_ (NomSepAlg.smul_emp π)
  change π • Heap.single 1 (.name i) = _
  rw [Heap.smul_single, fix 1 (by simp [names])]
  rfl

include fix in
theorem table_smul (i : ℕ) : π • table i = table (π i) := by
  have h : Start (Pool.Env.still Unit (share true)) names (heldTbl 0 predicate) 2 (share false) none PUnit.unit :=
    start_held (by simp [names]) (by simp [names]) (supp_subset formula)
  have e : π • (predicate, LockE.free (data (.name i))) = (predicate, LockE.free (data (.name (π i)))) :=
    Prod.ext (formula π fix) (congrArg LockE.free (value fix i))
  rw [table, Tbl.smul_lkIns, h.tbl π fix, fix 0 (by simp [names]), e]
  rfl

include fix in
private theorem label (i : ℕ) : π • (.node (.acquire 0 (data (.name i))) : LockBudget.Label) =
    .node (.acquire 0 (data (.name (π i)))) := by
  rw [MvLbl.smul_node, Lbl.smul_acquire, fix 0 (by simp [names]), value fix]

theorem named : observer.Named names where
  part π fix q := by
    cases q with
    | inl _ => exact (halves false π fix).symm
    | inr i =>
      exact Prod.ext (congrArg Prod.fst (value fix i)).symm (congrArg Prod.snd (halves true π fix)).symm
  move π fix _ _ _ _ _ _ ev := by
    obtain ⟨rfl, rfl, e⟩ := ev
    refine ⟨Finset.map_empty _, Finset.map_empty _, ?_⟩
    cases e with
    | take i => rw [label fix]; exact .take (π i)
    | mark i => exact .mark (π i)
  known _ _ _ _ _ _ ev := ev.1.trans ev.2.1.symm |>.subset
  made s _ B _ l _ _ sub q ev := by
    have inc : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
    cases ev.2.2 with
    | take i =>
      have fixed : ∀ π : FinPerm ℕ, (∀ k ∈ s, π k = k) → π i = i :=
        fun π h => Sum.inl.inj (q π h)
      refine ⟨fun π h => congrArg Sum.inr (fixed π fun k m => h k (inc m)), ?_⟩
      intro π h
      rw [label (fun k m => h k (inc (sub m))), fixed π (fun k m => h k (inc m))]
    | mark _ => exact ⟨q.mono (Finset.coe_subset.mpr inc), fun _ _ => rfl⟩
  fresh _ _ _ _ _ _ ev := by cases ev.2.2 <;> exact Finset.empty_subset _

variable {D : Finset ℕ} {x i j : ℕ}

theorem start (sub : names ⊆ D) (hi : i ∈ D) (hj : j ∈ D) :
    Start observer D (table i) 2 (share false) none (.inl j) := by
  refine ⟨named.mono sub, sub (by simp [names]), ?_, LockBudget.start.part.trans sub,
    fun _ e => (Option.some_ne_none _ e.symm).elim, fun π h => congrArg Sum.inl (h j hj)⟩
  intro π h
  rw [table_smul (fun k m => h k (sub m)), h i hi]

theorem legal (sub : names ⊆ D) (hi : i ∈ D) (hj : j ∈ D) :
    Known observer D (pool x i) (.inl j) ∧ Sound (model ℕ).Mt (thr ℕ).sem observer (D, pool x i, .inl j) := by
  have st := start sub hi hj
  have fit := LockBudget.fits_payload (.name i) (Tree.dagger body x)
  have val : ValidRuns (model ℕ).Mt (thr ℕ).sem (fun _ => ∅) (fun _ => ∅)
      D (Tree.dagger body x) (share false) := by
    rw [silent]
    exact .bot _ _ _ _
  exact ⟨st.known val.sup, (val.valid Heap.w1 subset_rfl st (stopOk_empty _) fit).sound⟩

theorem private_pair : UniformSwap.Contact.PrivateSwap names erase 3 (share false) 3 4 := by
  have image : supp (𝔸 := ℕ) (erase 3) ⊆ names := supp_subset fun _ _ => rfl
  have bound : names ∪ supp (erase 3) ∪ supp (share false) ⊆ names :=
    Finset.union_subset (Finset.union_subset subset_rfl image) LockBudget.start.part
  refine ⟨Finset.mem_sdiff.mpr ⟨by simp [supp_name], fun h => ?_⟩, fun h => ?_⟩
  · simpa [names] using bound h
  rcases Finset.mem_union.mp h with e | e
  · simp [supp_name] at e
  simpa [names] using bound e

end Proofs
end
end SSA.Designated.SC.Std.ObserverWorld.Payload
