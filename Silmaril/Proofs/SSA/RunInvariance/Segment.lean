module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Ends.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Thms

/-!
# First-segment exits on SC pool runs

New proofs for Neel Krishnaswami's `ssa-v2` model, `invariant-safety.md` §4 (K3).
See [the guide](../../../../docs/ssa/ssa-v2/run-invariance.md).
-/

public section

universe u

namespace SSA.RunInvariance.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml X : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Pool.Env 𝔸 W Fml X}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {Q : Finset 𝔸 → Set (X × W)}

/-- Live threads satisfy the remaining segment specification. Outbox entries satisfy its
return clause. The segment need only know a subset of the pool's names. -/
private structure InSegment (M : Machine 𝔸 S W) (t : 𝔸) (τ : Tok 𝔸 Fml)
    (Q : Finset 𝔸 → Set (X × W)) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) : Prop where
  live : ∀ s d r, σ.pool.val s = some (d, r) →
    s = t ∧ r.2 = τ ∧ ∃ K ⊆ D, M.EndsIn Q K d r.1
  out : ∀ s x r, σ.out.val s = some (x, r) →
    s = t ∧ r.2 = τ ∧ ∃ K ⊆ D, (x, r.1) ∈ Q K

variable {t : 𝔸} {τ : Tok 𝔸 Fml} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

private theorem InSegment.mono {σ : Cfg 𝔸 S W Fml X} {D' : Finset 𝔸}
    (h : InSegment M t τ Q D σ) (hd : D ⊆ D') : InSegment M t τ Q D' σ := by
  constructor
  · intro s d r he
    obtain ⟨ht, hτ, K, hK, hq⟩ := h.live s d r he
    exact ⟨ht, hτ, K, hK.trans hd, hq⟩
  · intro s x r he
    obtain ⟨ht, hτ, K, hK, hq⟩ := h.out s x r he
    exact ⟨ht, hτ, K, hK.trans hd, hq⟩

private theorem InSegment.tr (h : InSegment M t τ Q v.1 v.2.1)
    (hs : (Pool.sys M sem E).tr v v') : InSegment M t τ Q v'.1 v'.2.1 := by
  rcases hs with hs | ⟨_, hm⟩
  · cases hs with
    | @mk D σ σ' q s B N z _ hst hd =>
      have hD : D ⊆ D ∪ N ∪ supp z.1 :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have h' := h.mono hD
      obtain ⟨⟨d, r⟩, ht⟩ := FMap.mem_dom_iff.mp hst.mem_pool
      obtain ⟨hid, hτ, K, hK, he⟩ := h.live s d r ht
      rcases Tree.cases d with rfl | ⟨x, rfl⟩ | ⟨⟨k, a⟩, κ, rfl⟩
      · exact (hst.not_bot ht).elim
      · obtain ⟨_, _, rfl⟩ := hst.ret_inv ht
        constructor
        · intro i d' r' hi
          simp only [Cfg.dropThr, Cfg.putOut, FMap.val_erase] at hi
          split_ifs at hi
          exact h'.live i d' r' hi
        · intro i y r' hi
          simp only [Cfg.dropThr, Cfg.putOut, FMap.val_insert] at hi
          split_ifs at hi with his
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
            exact ⟨his.trans hid, hτ, K, hK.trans hD, he.ret⟩
          · exact h'.out i y r' hi
      · cases k with
        | inr k => exact he.not_thr.elim
        | inl k =>
          obtain ⟨e, w, b, w', h₁, _, hj, ha, hj', hN, rfl⟩ := hst.base_inv ht
          have hfresh := hd.mono_right (hK.trans Finset.subset_union_left)
          have hsub : K ∪ supp w.1 ∪ supp (b, w') ⊆ D ∪ N ∪ supp z.1 := by
            rw [Finset.union_assoc, ← hN]
            exact (Finset.union_subset_union hK Finset.Subset.rfl).trans Finset.subset_union_left
          refine ⟨?_, h'.out⟩
          intro i d' r' hi
          simp only [Cfg.setThr, FMap.val_insert] at hi
          split_ifs at hi with his
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
            exact ⟨his.trans hid, hτ, _, hsub, he.step hj.1 ha hfresh hj'⟩
          · exact h'.live i d' r' hi
  · cases hm with
    | @mk D σ σ' q q' B N l z _ _ hm _ _ =>
      have hD : D ⊆ D ∪ N ∪ supp z.1 :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have h' := h.mono hD
      exact ⟨fun i d r hi => h'.live i d r (hm.pool_eq ▸ hi),
        fun i x r hi => h'.out i x r (hm.out_sub hi)⟩

private theorem InSegment.reach (h : InSegment M t τ Q v.1 v.2.1)
    (hr : (Pool.sys M sem E).Reach v v') : InSegment M t τ Q v'.1 v'.2.1 := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact ih.tr hs

/-- Every outbox entry on a run from one thread with only exits comes from a first-segment
exit of that very thread. The segment may know fewer names than the pool. -/
theorem reach_out_segEnd {t s : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    {D₁ D' : Finset 𝔸} {q q' : E.Q} {σ : Cfg 𝔸 S W Fml X} {x : X} {r : Part 𝔸 W Fml}
    (he : M.EndsIn Q D c p.1) (hD : D ⊆ D₁)
    (hr : (Pool.sys M sem E).Reach (D₁, Cfg.one T t c p o, q) (D', σ, q'))
    (ho : σ.out.val s = some (x, r)) :
    s = t ∧ r.2 = p.2 ∧ ∃ K, D ⊆ K ∧ K ⊆ D' ∧
      M.SegEnd D (Tree.cut c) p.1 K (Sum.inl x) r.1 ∧ (x, r.1) ∈ Q K := by
  let A : Finset 𝔸 → Set (X × W) := fun K =>
    {y | M.SegEnd D (Tree.cut c) p.1 K (Sum.inl y.1) y.2 ∧ y ∈ Q K}
  have hA : M.EndsIn A D c p.1 := by
    intro K e w hx
    obtain ⟨x, rfl, hy⟩ := he K e w hx
    exact ⟨x, rfl, hx, hy⟩
  have h : InSegment M t p.2 A D₁ (Cfg.one T t c p o) := by
    constructor
    · intro i d u hi
      simp only [Cfg.one, FMap.val_single] at hi
      split_ifs at hi with hit
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
      exact ⟨hit, rfl, D, hD, hA⟩
    · intro i y u hi
      cases hi
  obtain ⟨hid, hτ, K, hK, hx, hy⟩ := (InSegment.reach h hr).out s x r ho
  exact ⟨hid, hτ, K, hx.subset, hK, hx, hy⟩

/-- Strengthen an arbitrary run triple by the actual segment exit, its specification at
the segment's names, and preservation of tokens. Neither post needs to be monotone. -/
theorem validRuns_segment {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hv : ValidRuns M sem Post Sp D c p)
    (he : M.EndsIn Q D c p.1) :
    ValidRuns M sem (Machine.endsPost Post (fun D' => {y | ∃ K, D ⊆ K ∧ K ⊆ D' ∧
      M.SegEnd D (Tree.cut c) p.1 K (Sum.inl y.1) y.2 ∧ y ∈ Q K}) p.2) Sp D c p := by
  refine ⟨hv.sup, ?_⟩
  intro E _ D₁ q t T o hD hs hso hf D' σ' q' hr
  have ok := hv.runs E D₁ q t T o hD hs hso hf D' σ' q' hr
  refine ⟨ok.nofault, ?_, ok.stop⟩
  intro s x r ho
  obtain ⟨hid, hτ, hx⟩ := reach_out_segEnd he hD hr ho
  exact ⟨hid, (ok.out s x r ho).2, hx, hτ⟩

/-- Run analogue of `Machine.SafeD.of_ends`. Only the *added* return predicate
must persist when the pool learns names beyond those learned by the segment. -/
theorem validRuns_of_ends {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hv : ValidRuns M sem Post Sp D c p)
    (he : M.EndsIn Q D c p.1) (hQ : Monotone Q) :
    ValidRuns M sem (Machine.endsPost Post Q p.2) Sp D c p := by
  refine (validRuns_segment hv he).conseq ?_ (fun _ => subset_rfl)
  rintro D' y ⟨hpost, ⟨K, _, hK, _, hy⟩, hτ⟩
  exact ⟨hpost, hQ hK hy, hτ⟩

end SSA.RunInvariance.Proofs
