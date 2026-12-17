module

public import Silmaril.Proofs.SSA.LoopConversion.HeapCoverage.Advance

/-! Replaying a mark without running the base tree again.
Independent proof for Neel Krishnaswami's SC pools. -/

public section
namespace SSA.LoopConversion.HeapCoverage.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Pool.Env A (Heap A) F X} [MulAction (FinPerm A) E.Q]
  {T : Tbl A (Heap A) F} {t : A} {o : Option F} {k : Tok A F}
  {D U : Finset A} {q : E.Q}

open PoolTraces.History

variable {s : Scene A F} {e : Event E} {v : Finset A × Cfg A S (Heap A) F X × E.Q}

/-- The public history is renamed by a permutation fixing the starting names.
Only the pool can see any further keys in its private heap. -/
def Parked (S : ActSig) [∀ j, Nominal A (S.Arg j)] [∀ j, Nominal A (S.Ret j)]
    (sem : F → Set (Part A (Heap A) F)) (D : Finset A) (t : A) (o : Option F) (k : Tok A F)
    (s : Scene A F) (q : E.Q) (v : Finset A × Cfg A S (Heap A) F X × E.Q) : Prop :=
  D ⊆ s.seen ∧ Known E s.seen (s.sketch X S t o k) q ∧
  Known E v.1 v.2.1 v.2.2 ∧ Fits sem v.2.1 (E.part v.2.2) ∧
  ∃ π : FinPerm A, (∀ a ∈ D, π a = a) ∧ v.2.2 = π • q ∧
    if s.taken then v.2.1 = π • s.sketch X S t o k else
      ∃ T i o' k' c h, π • s.sketch X S t o k = hole S X T i o' k' ∧
        v.2.1 = waiting T i o' k' c h ∧ ∀ a ∈ s.seen, π a ∈ h.dom → a ∈ s.room

theorem View.park (a : View t o k sem s E v) (sub : D ⊆ s.seen) :
    Parked S sem D t o k s v.2.2 v := by
  refine ⟨sub, a.sketch, a.kn, a.fit, 1, fun _ _ => rfl, (one_smul _ _).symm, ?_⟩
  have shape := a.shape
  cases flag : s.taken
  · simp only [flag, Bool.false_eq_true, ↓reduceIte] at shape
    obtain ⟨c, h, eq, ok⟩ := shape
    exact ⟨s.tbl, t, o, k, c, h, by simp [Scene.sketch, flag], eq,
      fun _ pub cell => ok (Finset.mem_inter.mpr ⟨cell, pub⟩)⟩
  · simpa [Scene.sketch, flag] using shape

/-- Extend a renaming on visible names so that the next minted names
avoid the receiving pool's entire reservation. -/
private theorem extend (π : FinPerm A) (B K : Finset A) (fr : Disjoint B U) :
    ∃ ρ : FinPerm A, (∀ i ∈ U, ρ i = i) ∧ Disjoint (B.map (π * ρ).toEmbedding) K := by
  obtain ⟨ρ, fix, dj⟩ := exists_fresh_perm B U (K.map π⁻¹.toEmbedding) fr
  refine ⟨ρ, fix, Finset.disjoint_left.mpr ?_⟩
  rintro _ hi hit
  obtain ⟨i, mem, rfl⟩ := Finset.mem_map.mp hi
  apply Finset.disjoint_left.mp dj (Finset.mem_map_of_mem ρ.toEmbedding mem)
  rw [mem_map_perm, inv_inv]
  exact hit

variable (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A (Heap A) F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hs in
theorem Parked.move (named : E.Named D) {N : Finset A}
    (ev : E.move e.src e.made N e.label e.mark e.dst)
    (min : s.cost ≤ (s.next S sem t o k e).cost) (pass : Pass S sem t o k s e)
    (dst : Known E (s.next S sem t o k e).seen ((s.next S sem t o k e).sketch X S t o k) e.dst)
    (park : Parked S sem D t o k s e.src v) :
    ∃ v', (sys M sem E).move v e.mark v' ∧ Parked S sem D t o k (s.next S sem t o k e) e.dst v' := by
  let s' := s.next S sem t o k e
  obtain ⟨_, flag, room⟩ := Scene.stable min
  change s'.taken = s.taken at flag
  change s.taken = false → s'.room = s.room at room
  obtain ⟨K, σ, q⟩ := v
  obtain ⟨du, sk, kn, ⟨z, fit⟩, π, fix, eq, shape⟩ := park
  obtain ⟨ρ, idem, dj⟩ := extend π _ K pass.fresh
  let θ := π * ρ
  have old (i) (hi : i ∈ s.seen) : θ i = π i := by rw [show θ i = π (ρ i) from rfl, idem i hi]
  have same : ∀ i ∈ D, θ i = i := fun i hi => (old i (du hi)).trans (fix i hi)
  have start : θ • e.src = q := by rw [mul_smul, sk.state ρ idem, ← eq]
  have begin : θ • s.sketch X S t o k = π • s.sketch X S t o k := by rw [mul_smul, sk.pool ρ idem]
  have event := named.move θ same _ _ _ _ _ _ ev
  have mv := pass.mv.smul hs θ
  obtain ⟨z', raw⟩ := pass.fit
  have ff := raw.smul hs θ
  rw [start] at event
  rw [← named.part θ same, ← named.part θ same, start, begin] at mv
  rw [← named.part θ same] at ff
  have fresh : Disjoint (e.made.map θ.toEmbedding) (K ∪ supp z.1) :=
    dj.mono_right (Finset.union_subset subset_rfl (kn.supp_whole fit))
  have du' : D ⊆ s'.seen := (du.trans Finset.subset_union_left).trans Finset.subset_union_left
  change ∃ v', (sys M sem E).move (K, σ, q) e.mark v' ∧ Parked S sem D t o k s' e.dst v'
  dsimp only at shape
  cases taken : s.taken with
  | true =>
    simp only [taken, ↓reduceIte] at shape
    rw [← shape] at mv
    have st : (sys M sem E).move (K, σ, q) e.mark
        (K ∪ N.map θ.toEmbedding ∪ supp z.1, θ • s'.sketch X S t o k, θ • e.dst) :=
      .mk fit event mv ⟨_, ff⟩ fresh
    exact ⟨_, st, du', dst, Known.move kn st, ⟨_, ff⟩, θ, same, rfl, by simp [flag, taken]⟩
  | false =>
    simp only [taken, Bool.false_eq_true, ↓reduceIte] at shape
    obtain ⟨V, i, a, b, c, h, skel, rfl, bound⟩ := shape
    have allowed : ∀ x ∈ s'.seen, θ x ∈ h.dom → x ∈ s'.room := by
      intro x seen cell
      have pub : x ∈ s.seen := by
        rcases Finset.mem_union.mp seen with pre | given
        · rcases Finset.mem_union.mp pre with pub | made
          · exact pub
          · exact (Finset.disjoint_left.mp dj (Finset.mem_map_of_mem _ made) (waiting_known kn cell)).elim
        · exact pass.mv.given_subset sk.pool given
      rw [room taken]
      exact bound x pub ((old x pub) ▸ cell)
    have dstHole : s'.sketch X S t o k = hole S X s'.tbl t o k := by simp [Scene.sketch, flag, taken]
    have hmap : θ • s'.sketch X S t o k = hole S X (θ • s'.tbl) i a b := by
      have ht : s'.sketch X S t o k = (s.sketch X S t o k).withTbl s'.tbl := by
        rw [dstHole, Scene.sketch, taken]; rfl
      rw [ht, Cfg.smul_withTbl, begin, skel]; rfl
    have out : Disjoint h.dom (θ • z'.1).dom := Finset.disjoint_left.mpr (by
      intro x here there
      obtain ⟨y, rfl⟩ := θ.toPerm.surjective x
      have mem := smul_mem_dom.mp there
      have pub := dst.supp_whole raw (Heap.dom_subset_supp _ mem)
      have ok := (Finset.mem_sdiff.mp (allowed y pub here)).2
      rw [dstHole] at raw
      change y ∉ Scene.used S sem t o k s'.tbl (E.part e.dst) at ok
      rw [Scene.used_eq _ _ _ _ _ raw] at ok
      exact ok mem)
    rw [skel, hmap] at mv
    rw [hmap] at ff
    have ft : Fits sem (waiting (θ • s'.tbl) i a b c h) (E.part (θ • e.dst)) :=
      fits_waiting.mpr ⟨_, ff, out⟩
    have st : (sys M sem E).move (K, waiting V i a b c h, q) e.mark
        (K ∪ N.map θ.toEmbedding ∪ supp z.1, waiting (θ • s'.tbl) i a b c h, θ • e.dst) :=
      .mk fit event (fill_move mv) ft fresh
    refine ⟨_, st, du', dst, Known.move kn st, ft, θ, same, rfl, ?_⟩
    simp only [flag, taken, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, i, a, b, c, h, hmap, rfl, allowed⟩

end SSA.LoopConversion.HeapCoverage.Proofs
