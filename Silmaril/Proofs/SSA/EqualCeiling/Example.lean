module

public import Silmaril.SSA.EqualCeiling.Example.Defs
public import Silmaril.SSA.EqualCeiling.Obstruction.Thms
public import Silmaril.SSA.CoherentUnion.Lock.Thms
public import Silmaril.SSA.UniformTotal.Invariant.Thms
public import Silmaril.SSA.KrishnaswamiPoolTotLevels.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril extension to a common ceiling. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.EqualCeiling.Example.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open CoherentUnion.Example (T K R cycle)
open scoped Pointwise ProdAlg

noncomputable section

variable {m : WithTop ℕ} {n ℓ k : ℕ} {D : Finset ℕ} {Post : PostL T K}

private theorem ret_supported : Supports (↑D : Set ℕ) (Tree.ret () : T.Tr ((model ℕ).lab K)) :=
  fun π _ => Tree.smul_ret π ()

/-- The token permits exactly one lockset and the same ceiling on each
holding. The lockset equals the actual held levels. Each input fits. -/
theorem entries (ne : ℓ ≠ k) (D : Finset ℕ) {q : LPart ℕ (Heap ℕ) T.Fml}
    (mem : q ∈ post m n ℓ k ()) :
    (∃ O, q.2 = Obs.obs m O ∧ HeldInv T.lvl q.1 O ∧ heldLevels T.lvl q.1 = (↑O : Set ℕ)) ∧
      HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D q.1 := by
  rcases mem with h | h
  · obtain rfl : q = guarded m n ℓ k := h
    obtain ⟨inv, levels⟩ := one_held (W := Heap ℕ) (lvl := T.lvl) ne
      (cl := LCell.full false (target n)) (d := LCell.full true R) rfl rfl
    refine ⟨⟨{0}, rfl, inv, ?_⟩, ?_⟩
    · rw [Finset.coe_singleton]
      exact levels
    · obtain ⟨_, sub, st⟩ := still_start (X := (model ℕ).lab K) ℓ k (target n) R ℓ (guarded m n ℓ k).1
        (emp, FMap.empty, FMap.empty, FMap.empty) D
      exact HasStart.of_start sub st ⟨_, fits_whole ne (thr_precise (target n)) (thr_precise R) rfl (cycle ℓ)⟩
  · obtain rfl : q = half m n ℓ := h
    have free : NoHeld (half m n ℓ).1 := noHeld_cell_iff.mpr rfl
    refine ⟨⟨∅, rfl, free.heldInv, ?_⟩, ?_⟩
    · rw [Finset.coe_empty]
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨a, c, hc, held, _⟩
      cases (free a c hc).symm.trans held
    · let g := cell2 (Heap ℕ) k (LCell.full false R) ℓ (halfCell true (target n))
      obtain ⟨_, sub, st⟩ := still_start (X := (model ℕ).lab K) k ℓ R (target n) ℓ (half m n ℓ).1 g D
      exact HasStart.of_start sub st ⟨_, fits_share ne (thr_precise (target n)) (thr_precise R) rfl (cycle ℓ)⟩

/-- The other lock may remain held. The whole-lock equation cancels
the cycle and the upper tree returns the original holding. -/
theorem guarded_bound (ne : ℓ ≠ k) (key : ℓ ∈ D) (mem : guarded m n ℓ k ∈ Post ()) :
    Bounds Post D (cycle ℓ) (Tree.ret ()) (guarded m n ℓ k) := by
  have ret : (model ℕ).Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.ret () : T.Tr ((model ℕ).lab K)) (guarded m n ℓ k).1 :=
    Machine.safeD_retRev ret_supported trivial
  have full := join_cell_cell2 (W := Heap ℕ) ne (LCell.full false (target n)) (LCell.full true R)
  have safe := SSA.SC.Pool.safeD_acquire_release (R := target n) rfl (fun _ h => h) full key ret
  exact bound_return (EquivR.acquire_release Heap.w1 mt_equivariant T.sem_smul
    (fun _ _ _ => subset_rfl) full safe ret).1 mem

/-- The cycle itself restores the unheld half when its level is below the common ceiling. -/
theorem half_bound (lt : (n : WithTop ℕ) < m) (key : ℓ ∈ D) (mem : half m n ℓ ∈ Post ()) :
    Bounds Post D (cycle ℓ) (cycle ℓ) (half m n ℓ) := by
  have low : Below (T.lvl (target n)) m ∅ := ⟨lt, by simp⟩
  have total : SafePT Post D (cycle ℓ) (half m n ℓ) m ∅ :=
    CoherentUnion.cycle_total (cl := halfCell false (target n)) rfl rfl key ret_supported low ⟨mem, fun _ => rfl⟩
  have valid := (project total).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)
  refine ⟨LeR.refl valid, fun m' O allowed => ?_⟩
  obtain ⟨rfl, rfl⟩ := Obs.allows_obs.mp allowed
  exact total

/-- Every candidate fails at one of the two holdings, even for arbitrary
exit assertions and a reservation fixed before choosing the tree. -/
theorem no_common (ne : ℓ ≠ k) (m : WithTop ℕ) (Post : PostL T K)
    (D : Finset ℕ) (b : T.Tr ((model ℕ).lab K)) :
    ¬ (Bounds Post D (cycle ℓ) b (guarded m n ℓ k) ∧ Bounds Post D (cycle ℓ) b (half m n ℓ)) := by
  rintro ⟨big, small⟩
  exact held_obstruction Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent mt_not_blocked T.sem_smul thr_noHeld ne (thr_precise (target n))
    (thr_precise R) rfl (Finset.mem_singleton_self _) small.1
    (small.2 m ∅ (Obs.allows_self ..)).safeD (big.2 m {0} (Obs.allows_self ..))

/-- Whenever n is below the common ceiling, A∪ fails for two singletons
with exact, different locksets in the standard heap. Taking n = 0
covers every positive ceiling, including top. -/
theorem counterexample (ne : ℓ ≠ k) (lt : (n : WithTop ℕ) < m) (s : Finset ℕ) :
    Uniform (post m n ℓ k) s (cycle ℓ) {guarded m n ℓ k} ∧
    Uniform (post m n ℓ k) s (cycle ℓ) {half m n ℓ} ∧
    Pointwise (post m n ℓ k) s (cycle ℓ) ({guarded m n ℓ k} ∪ {half m n ℓ}) ∧
    ¬ Uniform (post m n ℓ k) s (cycle ℓ) ({guarded m n ℓ k} ∪ {half m n ℓ}) := by
  have key : ℓ ∈ supp (half m n ℓ).1 := by
    change ℓ ∈ supp (cell (Heap ℕ) ℓ (halfCell false (target n)))
    rw [supp_cell]
    exact Finset.mem_insert_self ..
  have sub : supp (𝔸 := ℕ) (half m n ℓ).1 ⊆ supp (guarded m n ℓ k).1 := by
    rw [part_W1 Heap.w1 (half m n ℓ).1 _ (guarded m n ℓ k).1 (split_whole ne (target n) R)]
    exact Finset.subset_union_left
  have left : Uniform (post m n ℓ k) s (cycle ℓ) {guarded m n ℓ k} := by
    refine ⟨Tree.ret (), fun q h D _ cover => ?_⟩
    obtain rfl : q = guarded m n ℓ k := h
    exact guarded_bound ne (cover (sub key)) (.inl rfl)
  have right : Uniform (post m n ℓ k) s (cycle ℓ) {half m n ℓ} := by
    refine ⟨cycle ℓ, fun q h D _ cover => ?_⟩
    obtain rfl : q = half m n ℓ := h
    exact half_bound lt (cover key) (.inr rfl)
  refine ⟨left, right, ?_, ?_⟩
  · rintro q (h | h)
    · exact left.imp fun _ hb => hb q h
    · exact right.imp fun _ hb => hb q h
  · rintro ⟨b, hb⟩
    let D := s ∪ supp (guarded m n ℓ k).1
    exact no_common ne m (post m n ℓ k) D b
      ⟨hb _ (.inl rfl) D Finset.subset_union_left Finset.subset_union_right,
       hb _ (.inr rfl) D Finset.subset_union_left (sub.trans Finset.subset_union_right)⟩

end
end SSA.Pool.EqualCeiling.Example.Proofs
