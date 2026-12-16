module

public import Silmaril.Proofs.SSA.PoolNames.Scheduler
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed2.Thms

/-! Exact classification of the two kinds of literal exit. -/

@[expose] public section
namespace SSA.PoolNames.Proofs

open Nom Machine
universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

variable {M : Machine 𝔸 S W} {σ : St 𝔸 S 𝔸} {w v : W} {B : Finset 𝔸} {x : 𝔸}
  {L : FMap 𝔸 LockSt}

theorem peel {k : 𝔸 → Tree (thrSig 𝔸 S).R 𝔸}
    (ht : σ.tree Thr.main = some (Tree.node lock k)) (hs : σ.thr = FMap.empty)
    (h : PoolExits M σ w B x v) :
    ∃ a D, a ∉ supp σ ∧ a ∉ supp w ∧ B = {a} ∪ D ∧
      PoolExits M ((σ.setTree Thr.main (k a)).setLock a .free) w D x v := by
  cases h with
  | done h =>
    exact (St.not_done_of_enabled (i := Thr.main) ⟨_, ht, St.enabledT_newlock σ k⟩ ⟨_, h⟩).elim
  | step s r =>
    obtain ⟨i, t, u⟩ := s.turn
    rw [only_main hs t, turn_newlock ht] at u
    obtain ⟨a, f, _, j⟩ := exits_node_ret.mp u
    obtain ⟨rfl, rfl, b⟩ := fresh_step f
    rw [Sum.inr.inj j] at r
    exact ⟨a, _, Finset.disjoint_singleton_left.mp s.disjoint_st, b, rfl, r⟩

theorem pool_iff :
    PoolExits M (pool 𝔸 S L) w B x v ↔ B = {x} ∧ v = w ∧ x ∉ supp w ∧ x ∉ L.dom := by
  constructor
  · intro h
    obtain ⟨a, D, s, t, u, r⟩ := peel (k := Tree.ret) (main_tree L) rfl h
    have j := exits_of_poolExits r
    rw [run_done (done L a), exits_ret_iff] at j
    obtain ⟨rfl, rfl, rfl⟩ := j
    exact ⟨by simpa using u, rfl, t, support_pool (S := S) L ▸ s⟩
  · rintro ⟨rfl, rfl, t, s⟩
    have h : x ∉ supp (pool 𝔸 S L) := (support_pool (S := S) L).symm ▸ s
    have p := PoolStep.newlock (X := 𝔸) (M := M) (κ := Tree.ret) (main_tree L) h t
    simpa only [Finset.union_empty] using PoolExits.step p (.done (done L x))

theorem scheduler_iff :
    M.withSched.Exits (run (pool 𝔸 S L)) w B x v ↔ B = {x} ∧ v = w ∧ x ∉ supp w := by
  constructor
  · intro h
    rw [run_pick (St.not_done_of_enabled (enabled L)), exits_node_iff] at h
    obtain ⟨_, i, _, _, p, _, q, r⟩ := h
    obtain ⟨rfl, rfl, j⟩ := pick_enabled p
    rw [only_main rfl j, after_pick L] at q
    obtain ⟨a, t, _, rfl⟩ := (exits_node_ret (M := M.withSched) (a := fresh) (Z := 𝔸) (f := fun x => x)).mp q
    obtain ⟨rfl, rfl, b⟩ := fresh_step t
    exact ⟨by simpa using r, rfl, b⟩
  · rintro ⟨rfl, rfl, t⟩
    rw [run_independent L FMap.empty]
    exact exits_of_poolExits (pool_iff.mpr ⟨rfl, rfl, t, Finset.notMem_empty _⟩)

theorem run_support : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (run (pool 𝔸 S L)) := by
  rw [run_independent L FMap.empty]
  have h := supp_supports (𝔸 := 𝔸) (pool 𝔸 S FMap.empty)
  rw [support_pool] at h
  exact fun π i => (smul_run π _).trans (congrArg run (h π i))

theorem unused_support (a : 𝔸) : supp (𝔸 := 𝔸) (unused 𝔸 S a) = {a} := by
  rw [unused, support_pool, FMap.dom_insert]
  rfl

theorem collision (M : Machine 𝔸 S W) (h : x ∉ supp w) :
    M.withSched.Exits (run (unused 𝔸 S x)) w {x} x w ∧
      ¬ PoolExits M (unused 𝔸 S x) w {x} x w := by
  refine ⟨scheduler_iff.mpr ⟨rfl, rfl, h⟩, fun j => ?_⟩
  exact (pool_iff.mp j).2.2.2 (Finset.mem_insert_self ..)

theorem renamed (e : M.Equivariant) (h : x ∉ supp w) :
    ∃ y, y ≠ x ∧ y ∉ supp w ∧ PoolExits M (unused 𝔸 S x) w {y} y w ∧
      Res.mk {x} (x, w) = Res.mk {y} (y, w) := by
  obtain ⟨B, y, v, r, j⟩ := poolExits_of_exits e (collision M h).1
  obtain ⟨rfl, rfl, k, t⟩ := pool_iff.mp r
  exact ⟨y, fun l => t (l ▸ Finset.mem_insert_self ..), k, r, j⟩

theorem literal_iff (M : Machine 𝔸 S W) (L : FMap 𝔸 LockSt) (w : W) :
    (∀ B x v, M.withSched.Exits (run (pool 𝔸 S L)) w B x v →
      PoolExits M (pool 𝔸 S L) w B x v) ↔ L.dom ⊆ supp w := by
  constructor
  · intro h x j
    by_contra t
    exact (pool_iff.mp (h {x} x w (scheduler_iff.mpr ⟨rfl, rfl, t⟩))).2.2.2 j
  · intro h B x v j
    obtain ⟨r, s, t⟩ := scheduler_iff.mp j
    exact pool_iff.mpr ⟨r, s, t, fun l => t (h l)⟩

end SSA.PoolNames.Proofs
