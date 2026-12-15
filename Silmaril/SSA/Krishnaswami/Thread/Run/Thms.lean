module

public import Silmaril.SSA.Krishnaswami.Thread.Run.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Run

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Run.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

section Shapes

omit [DecidableEq 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- A node has ended if and only if it is a `stop` node. -/
theorem ended_node_iff {a : (thrSig 𝔸 S).Act} {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X} :
    Ended (Tree.node a κ) ↔ a.kind = .inr .stop :=
  proof_ended_node_iff

theorem not_ended_node {a : (thrSig 𝔸 S).Act} {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}
    (h : a.kind ≠ .inr .stop) : ¬ Ended (Tree.node a κ) :=
  proof_not_ended_node h

theorem not_ended_base (k : S.Kind) (v : S.Arg k)
    (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X) :
    ¬ Ended (Tree.node ⟨.inl k, v⟩ κ) := not_ended_node fun h => nomatch h

theorem not_ended_fork (κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X) :
    ¬ Ended (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) := not_ended_node fun h => nomatch h

theorem not_ended_join (a : 𝔸) (κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X) :
    ¬ Ended (Tree.node ⟨.inr .join, a⟩ κ) :=
  proof_not_ended_join a κ

theorem not_ended_detach (a : 𝔸) (κ : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X) :
    ¬ Ended (Tree.node ⟨.inr .detach, a⟩ κ) := not_ended_node fun h => nomatch h

theorem not_ended_newlock
    (κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X) :
    ¬ Ended (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ) := not_ended_node fun h => nomatch h

theorem not_ended_acquire (ℓ : 𝔸) (κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X) :
    ¬ Ended (Tree.node ⟨.inr .acquire, ℓ⟩ κ) :=
  proof_not_ended_acquire ℓ κ

theorem not_ended_release (ℓ : 𝔸) (κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X) :
    ¬ Ended (Tree.node ⟨.inr .release, ℓ⟩ κ) := not_ended_node fun h => nomatch h

theorem not_ended_destroy (ℓ : 𝔸) (κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X) :
    ¬ Ended (Tree.node ⟨.inr .destroy, ℓ⟩ κ) := not_ended_node fun h => nomatch h

/-- The eleven shapes of a thread tree. -/
theorem thr_cases (t : Tree (thrSig 𝔸 S).R X) :
    t = ⊥ ∨ (∃ x, t = Tree.ret x) ∨ (∃ k v κ, t = Tree.node ⟨.inl k, v⟩ κ) ∨
    (∃ κ, t = Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) ∨
    (∃ κ, t = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) ∨
    (∃ (a : 𝔸) (κ : _), t = Tree.node ⟨.inr .join, a⟩ κ) ∨
    (∃ (a : 𝔸) (κ : _), t = Tree.node ⟨.inr .detach, a⟩ κ) ∨
    (∃ κ, t = Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ) ∨
    (∃ (ℓ : 𝔸) (κ : _), t = Tree.node ⟨.inr .acquire, ℓ⟩ κ) ∨
    (∃ (ℓ : 𝔸) (κ : _), t = Tree.node ⟨.inr .release, ℓ⟩ κ) ∨
    (∃ (ℓ : 𝔸) (κ : _), t = Tree.node ⟨.inr .destroy, ℓ⟩ κ) :=
  proof_thr_cases t

end Shapes

namespace St

theorem tree_inl (σ : St 𝔸 S X) (a : 𝔸) :
    σ.tree (Sum.inl a) = (σ.thr.val a).map fun e => e.1.1 :=
  proof_tree_inl σ a

theorem tree_inr (σ : St 𝔸 S X) (u : PUnit) : σ.tree (Sum.inr u) = some σ.main.1 := rfl

theorem tree_main (σ : St 𝔸 S X) : σ.tree Thr.main = some σ.main.1 := rfl

theorem inl_mem_threads {σ : St 𝔸 S X} {a : 𝔸} : Sum.inl a ∈ σ.threads ↔ a ∈ σ.thr.dom :=
  proof_inl_mem_threads

theorem main_mem_threads (σ : St 𝔸 S X) : Thr.main ∈ σ.threads :=
  proof_main_mem_threads σ

theorem mem_threads {σ : St 𝔸 S X} {i : Thr 𝔸} : i ∈ σ.threads ↔ ∃ t, σ.tree i = some t :=
  proof_mem_threads

/-! ### `setTree` -/

theorem setTree_inl_some {σ : St 𝔸 S X} {a : 𝔸} {e : FsTree 𝔸 (thrSig 𝔸 S) X × ThrMode}
    (h : σ.thr.val a = some e) (t : Tree (thrSig 𝔸 S).R X) :
    σ.setTree (Sum.inl a) t = mk σ.main (σ.thr.insert a (Tree.fs 𝔸 t, e.2)) σ.lk :=
  proof_setTree_inl_some h t

theorem setTree_inl_none {σ : St 𝔸 S X} {a : 𝔸} (h : σ.thr.val a = none)
    (t : Tree (thrSig 𝔸 S).R X) : σ.setTree (Sum.inl a) t = σ :=
  proof_setTree_inl_none h t

theorem setTree_inr (σ : St 𝔸 S X) (u : PUnit) (t : Tree (thrSig 𝔸 S).R X) :
    σ.setTree (Sum.inr u) t = mk (Tree.fs 𝔸 t) σ.thr σ.lk := rfl

theorem lk_setTree (σ : St 𝔸 S X) (i : Thr 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    (σ.setTree i t).lk = σ.lk :=
  proof_lk_setTree σ i t

theorem thr_dom_setTree (σ : St 𝔸 S X) (i : Thr 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    (σ.setTree i t).thr.dom = σ.thr.dom :=
  proof_thr_dom_setTree σ i t

theorem threads_setTree (σ : St 𝔸 S X) (i : Thr 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    (σ.setTree i t).threads = σ.threads := by
  unfold threads
  rw [thr_dom_setTree]

theorem tree_setTree_self {σ : St 𝔸 S X} {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (hi : i ∈ σ.threads) (ht : HasSupp t) : (σ.setTree i t).tree i = some t :=
  proof_tree_setTree_self hi ht

theorem tree_setTree_of_ne {σ : St 𝔸 S X} {i j : Thr 𝔸} (h : j ≠ i)
    (t : Tree (thrSig 𝔸 S).R X) : (σ.setTree i t).tree j = σ.tree j :=
  proof_tree_setTree_of_ne h t

theorem mode_setTree (σ : St 𝔸 S X) (i : Thr 𝔸) (t : Tree (thrSig 𝔸 S).R X) (a : 𝔸) :
    (σ.setTree i t).mode a = σ.mode a :=
  proof_mode_setTree σ i t a

/-! ### `addThr` -/

theorem tree_addThr_self (σ : St 𝔸 S X) (a : 𝔸) {t : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t) :
    (σ.addThr a t).tree (Sum.inl a) = some t :=
  proof_tree_addThr_self σ a ht

theorem tree_addThr_of_ne {σ : St 𝔸 S X} {a : 𝔸} {j : Thr 𝔸} (h : j ≠ Sum.inl a)
    (t : Tree (thrSig 𝔸 S).R X) : (σ.addThr a t).tree j = σ.tree j :=
  proof_tree_addThr_of_ne h t

theorem thr_dom_addThr (σ : St 𝔸 S X) (a : 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    (σ.addThr a t).thr.dom = insert a σ.thr.dom :=
  proof_thr_dom_addThr σ a t

theorem threads_addThr (σ : St 𝔸 S X) (a : 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    (σ.addThr a t).threads = insert (Sum.inl a) σ.threads :=
  proof_threads_addThr σ a t

theorem lk_addThr (σ : St 𝔸 S X) (a : 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    (σ.addThr a t).lk = σ.lk := rfl

theorem mode_addThr_self (σ : St 𝔸 S X) (a : 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    (σ.addThr a t).mode a = some ThrMode.joinable := by
  unfold addThr mode
  rw [thr_mk, FMap.val_insert_self]
  rfl

theorem mode_addThr_of_ne {σ : St 𝔸 S X} {a b : 𝔸} (h : b ≠ a) (t : Tree (thrSig 𝔸 S).R X) :
    (σ.addThr a t).mode b = σ.mode b := by
  unfold addThr mode
  rw [thr_mk, FMap.val_insert_of_ne _ h]

/-! ### `dropThr` -/

theorem tree_dropThr_self (σ : St 𝔸 S X) (a : 𝔸) : (σ.dropThr a).tree (Sum.inl a) = none := by
  unfold dropThr
  rw [tree_inl, thr_mk, FMap.val_erase_self]
  rfl

theorem tree_dropThr_of_ne {σ : St 𝔸 S X} {a : 𝔸} {j : Thr 𝔸} (h : j ≠ Sum.inl a) :
    (σ.dropThr a).tree j = σ.tree j :=
  proof_tree_dropThr_of_ne h

theorem thr_dom_dropThr (σ : St 𝔸 S X) (a : 𝔸) : (σ.dropThr a).thr.dom = σ.thr.dom.erase a :=
  proof_thr_dom_dropThr σ a

theorem threads_dropThr (σ : St 𝔸 S X) (a : 𝔸) :
    (σ.dropThr a).threads = σ.threads.erase (Sum.inl a) :=
  proof_threads_dropThr σ a

theorem lk_dropThr (σ : St 𝔸 S X) (a : 𝔸) : (σ.dropThr a).lk = σ.lk := rfl

theorem mode_dropThr_self (σ : St 𝔸 S X) (a : 𝔸) : (σ.dropThr a).mode a = none := by
  unfold dropThr mode
  rw [thr_mk, FMap.val_erase_self]
  rfl

theorem mode_dropThr_of_ne {σ : St 𝔸 S X} {a b : 𝔸} (h : b ≠ a) :
    (σ.dropThr a).mode b = σ.mode b := by
  unfold dropThr mode
  rw [thr_mk, FMap.val_erase_of_ne _ h]

/-! ### `detach` -/

theorem detach_some {σ : St 𝔸 S X} {a : 𝔸} {e : FsTree 𝔸 (thrSig 𝔸 S) X × ThrMode}
    (h : σ.thr.val a = some e) :
    σ.detach a = mk σ.main (σ.thr.insert a (e.1, ThrMode.detached)) σ.lk :=
  proof_detach_some h

theorem detach_none {σ : St 𝔸 S X} {a : 𝔸} (h : σ.thr.val a = none) : σ.detach a = σ :=
  proof_detach_none h

theorem tree_detach (σ : St 𝔸 S X) (a : 𝔸) (j : Thr 𝔸) : (σ.detach a).tree j = σ.tree j :=
  proof_tree_detach σ a j

theorem thr_dom_detach (σ : St 𝔸 S X) (a : 𝔸) : (σ.detach a).thr.dom = σ.thr.dom :=
  proof_thr_dom_detach σ a

theorem threads_detach (σ : St 𝔸 S X) (a : 𝔸) : (σ.detach a).threads = σ.threads := by
  unfold threads
  rw [thr_dom_detach]

theorem lk_detach (σ : St 𝔸 S X) (a : 𝔸) : (σ.detach a).lk = σ.lk := by
  cases e : σ.thr.val a with
  | none => rw [detach_none e]
  | some p => rw [detach_some e]; rfl

theorem mode_detach_self {σ : St 𝔸 S X} {a : 𝔸} (h : a ∈ σ.thr.dom) :
    (σ.detach a).mode a = some ThrMode.detached :=
  proof_mode_detach_self h

theorem mode_detach_of_ne {σ : St 𝔸 S X} {a b : 𝔸} (h : b ≠ a) :
    (σ.detach a).mode b = σ.mode b :=
  proof_mode_detach_of_ne h

/-! ### `setLock` and `dropLock` -/

theorem tree_setLock (σ : St 𝔸 S X) (ℓ : 𝔸) (s : LockSt) (j : Thr 𝔸) :
    (σ.setLock ℓ s).tree j = σ.tree j := rfl

theorem threads_setLock (σ : St 𝔸 S X) (ℓ : 𝔸) (s : LockSt) :
    (σ.setLock ℓ s).threads = σ.threads := rfl

theorem thr_setLock (σ : St 𝔸 S X) (ℓ : 𝔸) (s : LockSt) : (σ.setLock ℓ s).thr = σ.thr := rfl

theorem mode_setLock (σ : St 𝔸 S X) (ℓ : 𝔸) (s : LockSt) (a : 𝔸) :
    (σ.setLock ℓ s).mode a = σ.mode a := rfl

theorem lk_setLock (σ : St 𝔸 S X) (ℓ : 𝔸) (s : LockSt) :
    (σ.setLock ℓ s).lk = σ.lk.insert ℓ s := rfl

theorem tree_dropLock (σ : St 𝔸 S X) (ℓ : 𝔸) (j : Thr 𝔸) : (σ.dropLock ℓ).tree j = σ.tree j := rfl

theorem threads_dropLock (σ : St 𝔸 S X) (ℓ : 𝔸) : (σ.dropLock ℓ).threads = σ.threads := rfl

theorem thr_dropLock (σ : St 𝔸 S X) (ℓ : 𝔸) : (σ.dropLock ℓ).thr = σ.thr := rfl

theorem mode_dropLock (σ : St 𝔸 S X) (ℓ a : 𝔸) : (σ.dropLock ℓ).mode a = σ.mode a := rfl

theorem lk_dropLock (σ : St 𝔸 S X) (ℓ : 𝔸) : (σ.dropLock ℓ).lk = σ.lk.erase ℓ := rfl

/-! ### The predicates -/

theorem joinable_iff {σ : St 𝔸 S X} {a : 𝔸} : σ.Joinable a ↔ σ.mode a = some ThrMode.joinable :=
  proof_joinable_iff

theorem joinReady_iff {σ : St 𝔸 S X} {a : 𝔸} :
    σ.JoinReady a ↔
      σ.mode a = some ThrMode.joinable ∧ ∃ t, σ.tree (Sum.inl a) = some t ∧ Ended t :=
  proof_joinReady_iff

theorem joinWait_iff {σ : St 𝔸 S X} {a : 𝔸} :
    σ.JoinWait a ↔
      σ.mode a = some ThrMode.joinable ∧ ∃ t, σ.tree (Sum.inl a) = some t ∧ ¬ Ended t :=
  proof_joinWait_iff

theorem done_iff {σ : St 𝔸 S X} {x : X} :
    σ.Done x ↔
      σ.tree Thr.main = some (Tree.ret x) ∧ ∀ i t, σ.tree i = some t → Ended t :=
  proof_done_iff

/-- `Done` determines the result. -/
theorem Done.unique {σ : St 𝔸 S X} {x y : X} (hx : σ.Done x) (hy : σ.Done y) : x = y :=
  Done.proof_unique hx hy

/-! ### `init` -/

theorem tree_init_main {c : Tree (thrSig 𝔸 S).R X} (hc : HasSupp c) :
    (St.init c).tree Thr.main = some c := by
  obtain ⟨s, hs⟩ := hc
  exact congrArg some (Tree.fs_val hs)

theorem thr_init (c : Tree (thrSig 𝔸 S).R X) : (St.init c).thr = FMap.empty :=
  proof_thr_init c

theorem lk_init (c : Tree (thrSig 𝔸 S).R X) : (St.init c).lk = FMap.empty := rfl

theorem threads_init (c : Tree (thrSig 𝔸 S).R X) : (St.init c).threads = {Thr.main} :=
  proof_threads_init c

/-! ### Supports -/

/-- A set supports a state if it supports its trees, and has its ids and its locks. -/
theorem supports_of {σ : St 𝔸 S X} {D : Finset 𝔸} (hm : Supports (↑D : Set 𝔸) σ.main.1)
    (ht : ∀ a e, σ.thr.val a = some e → Supports (↑D : Set 𝔸) e.1.1) (hd : σ.thr.dom ⊆ D)
    (hl : σ.lk.dom ⊆ D) : Supports (↑D : Set 𝔸) σ :=
  proof_supports_of hm ht hd hl

/-- The same, for the leaf. -/
theorem supports_ret_of {σ : St 𝔸 S X} {D : Finset 𝔸} (hm : Supports (↑D : Set 𝔸) σ.main.1)
    (ht : ∀ a e, σ.thr.val a = some e → Supports (↑D : Set 𝔸) e.1.1) (hd : σ.thr.dom ⊆ D)
    (hl : σ.lk.dom ⊆ D) :
    Supports (↑D : Set 𝔸) (Tree.ret σ : Tree (schedSig 𝔸 S).R (St 𝔸 S X)) := fun π hπ => by
  rw [Tree.smul_ret, supports_of hm ht hd hl π hπ]

theorem supports_main {σ : St 𝔸 S X} {D : Finset 𝔸} (h : Supports (↑D : Set 𝔸) σ) :
    Supports (↑D : Set 𝔸) σ.main.1 :=
  proof_supports_main h

/-- A support of a state that has its ids supports the tree of each thread. -/
theorem supports_tree_of_dom {σ : St 𝔸 S X} {D : Finset 𝔸} (h : Supports (↑D : Set 𝔸) σ)
    (hd : σ.thr.dom ⊆ D) {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X} (e : σ.tree i = some t) :
    Supports (↑D : Set 𝔸) t :=
  proof_supports_tree_of_dom h hd e

section Infinite

variable [Infinite 𝔸]

/-- The ids of the children are names of the state. -/
theorem thr_dom_subset {σ : St 𝔸 S X} {D : Finset 𝔸} (h : Supports (↑D : Set 𝔸) σ) :
    σ.thr.dom ⊆ D :=
  (FMap.dom_subset_supp σ.thr).trans
    ((supp_map_subset (fun τ : St 𝔸 S X => τ.thr) (fun _ _ => rfl) σ).trans (supp_subset h))

/-- The locks are names of the state. -/
theorem lk_dom_subset {σ : St 𝔸 S X} {D : Finset 𝔸} (h : Supports (↑D : Set 𝔸) σ) :
    σ.lk.dom ⊆ D :=
  (FMap.dom_subset_supp σ.lk).trans
    ((supp_map_subset (fun τ : St 𝔸 S X => τ.lk) (fun _ _ => rfl) σ).trans (supp_subset h))

/-- A support of a state supports the tree of each thread. -/
theorem supports_tree {σ : St 𝔸 S X} {D : Finset 𝔸} (h : Supports (↑D : Set 𝔸) σ) {i : Thr 𝔸}
    {t : Tree (thrSig 𝔸 S).R X} (e : σ.tree i = some t) : Supports (↑D : Set 𝔸) t :=
  supports_tree_of_dom h (thr_dom_subset h) e

end Infinite

/-! ## Which trees may take a step -/

theorem mem_enabled {σ : St 𝔸 S X} {i : Thr 𝔸} : i ∈ σ.enabled ↔ σ.Enabled i :=
  proof_mem_enabled

theorem not_enabledT_of_ended {σ : St 𝔸 S X} {t : Tree (thrSig 𝔸 S).R X} (h : Ended t) :
    ¬ σ.EnabledT t := fun hE => hE.1 h

theorem enabledT_bot (σ : St 𝔸 S X) : σ.EnabledT ⊥ :=
  ⟨not_ended_bot, fun _ κ h => (Tree.bot_ne_node _ κ h).elim,
    fun _ κ h => (Tree.bot_ne_node _ κ h).elim⟩

/-- A node that is not a `stop`, an `acquire` or a `join` may take a step. -/
theorem enabledT_node (σ : St 𝔸 S X) {a : (thrSig 𝔸 S).Act}
    {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X} (h1 : a.kind ≠ .inr .stop)
    (h2 : a.kind ≠ .inr .acquire) (h3 : a.kind ≠ .inr .join) : σ.EnabledT (Tree.node a κ) :=
  ⟨not_ended_node h1, fun _ _ h => (h2 (congrArg ActSig.Act.kind (Tree.node_act_inj h))).elim,
    fun _ _ h => (h3 (congrArg ActSig.Act.kind (Tree.node_act_inj h))).elim⟩

theorem enabledT_base (σ : St 𝔸 S X) (k : S.Kind) (v : S.Arg k)
    (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X) :
    σ.EnabledT (Tree.node ⟨.inl k, v⟩ κ) :=
  enabledT_node σ (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)

theorem enabledT_fork (σ : St 𝔸 S X)
    (κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X) :
    σ.EnabledT (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) :=
  enabledT_node σ (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)

theorem enabledT_detach (σ : St 𝔸 S X) (a : 𝔸)
    (κ : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X) :
    σ.EnabledT (Tree.node ⟨.inr .detach, a⟩ κ) :=
  enabledT_node σ (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)

theorem enabledT_newlock (σ : St 𝔸 S X)
    (κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X) :
    σ.EnabledT (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ) :=
  enabledT_node σ (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)

theorem enabledT_release (σ : St 𝔸 S X) (ℓ : 𝔸)
    (κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X) :
    σ.EnabledT (Tree.node ⟨.inr .release, ℓ⟩ κ) :=
  enabledT_node σ (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)

theorem enabledT_destroy (σ : St 𝔸 S X) (ℓ : 𝔸)
    (κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X) :
    σ.EnabledT (Tree.node ⟨.inr .destroy, ℓ⟩ κ) :=
  enabledT_node σ (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)

theorem enabledT_acquire_iff {σ : St 𝔸 S X} {ℓ : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X} :
    σ.EnabledT (Tree.node ⟨.inr .acquire, ℓ⟩ κ) ↔ σ.lk.val ℓ ≠ some LockSt.held :=
  proof_enabledT_acquire_iff

theorem enabledT_join_iff {σ : St 𝔸 S X} {a : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X} :
    σ.EnabledT (Tree.node ⟨.inr .join, a⟩ κ) ↔ ¬ σ.JoinWait a :=
  proof_enabledT_join_iff

end St

/-! ## Unfolding -/

theorem retIf_pos {p : Prop} (h : p) (σ : St 𝔸 S X) : retIf p σ = Tree.ret σ :=
  proof_retIf_pos h σ

theorem retIf_neg {p : Prop} (h : ¬ p) (σ : St 𝔸 S X) : retIf p σ = abort :=
  proof_retIf_neg h σ

theorem stepNode_base (σ : St 𝔸 S X) (i : Thr 𝔸) (k : S.Kind) (v : S.Arg k)
    (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X) :
    stepNode σ i ⟨.inl k, v⟩ κ = Tree.node ⟨.inl k, v⟩ fun b => Tree.ret (σ.setTree i (κ b)) :=
  rfl

theorem stepNode_fork (σ : St 𝔸 S X) (i : Thr 𝔸)
    (κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X) :
    stepNode σ i ⟨.inr .fork, PUnit.unit⟩ κ =
      Tree.node ⟨.inr .fresh, PUnit.unit⟩ fun a =>
        Tree.ret ((σ.setTree i (κ (Sum.inl a))).addThr a (κ (Sum.inr PUnit.unit))) :=
  rfl

theorem stepNode_stop (σ : St 𝔸 S X) (i : Thr 𝔸)
    (κ : (thrSig 𝔸 S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X) :
    stepNode σ i ⟨.inr .stop, PUnit.unit⟩ κ = ⊥ :=
  rfl

theorem stepNode_join (σ : St 𝔸 S X) (i : Thr 𝔸) (a : 𝔸)
    (κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X) :
    stepNode σ i ⟨.inr .join, a⟩ κ =
      retIf (σ.JoinReady a) ((σ.setTree i (κ PUnit.unit)).dropThr a) :=
  rfl

theorem stepNode_detach (σ : St 𝔸 S X) (i : Thr 𝔸) (a : 𝔸)
    (κ : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X) :
    stepNode σ i ⟨.inr .detach, a⟩ κ =
      retIf (σ.Joinable a) ((σ.setTree i (κ PUnit.unit)).detach a) :=
  rfl

theorem stepNode_newlock (σ : St 𝔸 S X) (i : Thr 𝔸)
    (κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X) :
    stepNode σ i ⟨.inr .newlock, PUnit.unit⟩ κ =
      Tree.node ⟨.inr .fresh, PUnit.unit⟩ fun ℓ =>
        Tree.ret ((σ.setTree i (κ ℓ)).setLock ℓ LockSt.free) :=
  rfl

theorem stepNode_acquire (σ : St 𝔸 S X) (i : Thr 𝔸) (ℓ : 𝔸)
    (κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X) :
    stepNode σ i ⟨.inr .acquire, ℓ⟩ κ =
      retIf (σ.lk.val ℓ = some LockSt.free)
        ((σ.setTree i (κ PUnit.unit)).setLock ℓ LockSt.held) :=
  rfl

theorem stepNode_release (σ : St 𝔸 S X) (i : Thr 𝔸) (ℓ : 𝔸)
    (κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X) :
    stepNode σ i ⟨.inr .release, ℓ⟩ κ =
      retIf (σ.lk.val ℓ = some LockSt.held)
        ((σ.setTree i (κ PUnit.unit)).setLock ℓ LockSt.free) :=
  rfl

theorem stepNode_destroy (σ : St 𝔸 S X) (i : Thr 𝔸) (ℓ : 𝔸)
    (κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X) :
    stepNode σ i ⟨.inr .destroy, ℓ⟩ κ =
      retIf (σ.lk.val ℓ = some LockSt.free) ((σ.setTree i (κ PUnit.unit)).dropLock ℓ) :=
  rfl

theorem step_none {σ : St 𝔸 S X} {i : Thr 𝔸} (h : σ.tree i = none) : step σ i = ⊥ :=
  proof_step_none h

theorem step_some {σ : St 𝔸 S X} {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (h : σ.tree i = some t) : step σ i = t.elim (fun _ => ⊥) (stepNode σ i) ⊥ :=
  proof_step_some h

theorem step_node {σ : St 𝔸 S X} {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
    {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X} (h : σ.tree i = some (Tree.node a κ)) :
    step σ i = stepNode σ i a κ :=
  proof_step_node h

theorem step_bot {σ : St 𝔸 S X} {i : Thr 𝔸} (h : σ.tree i = some ⊥) : step σ i = ⊥ :=
  proof_step_bot h

theorem step_ret {σ : St 𝔸 S X} {i : Thr 𝔸} {x : X} (h : σ.tree i = some (Tree.ret x)) :
    step σ i = ⊥ :=
  proof_step_ret h

theorem body_done {σ : St 𝔸 S X} {x : X} (h : σ.Done x) : body σ = Tree.ret (Sum.inl x) :=
  proof_body_done h

theorem body_pick {σ : St 𝔸 S X} (h : ¬ ∃ x, σ.Done x) :
    body σ = Tree.node ⟨.inr .pick, ⟨σ.enabled⟩⟩ fun i =>
      (step σ i).bind fun σ' => Tree.ret (Sum.inr σ') :=
  proof_body_pick h

theorem run_eq (σ : St 𝔸 S X) : run σ = (body σ).bind (Sum.elim Tree.ret run) :=
  proof_run_eq σ

theorem run_done {σ : St 𝔸 S X} {x : X} (h : σ.Done x) : run σ = Tree.ret x := by
  rw [run_eq, body_done h, Tree.ret_bind]
  rfl

theorem run_pick {σ : St 𝔸 S X} (h : ¬ ∃ x, σ.Done x) :
    run σ = Tree.node ⟨.inr .pick, ⟨σ.enabled⟩⟩ fun i => (step σ i).bind run :=
  proof_run_pick h

/-! ## Equivariance -/

theorem ended_smul {π : FinPerm 𝔸} {t : Tree (thrSig 𝔸 S).R X} : Ended (π • t) ↔ Ended t :=
  proof_ended_smul

namespace St

theorem smul_tree (π : FinPerm 𝔸) (σ : St 𝔸 S X) (i : Thr 𝔸) :
    (π • σ).tree (π • i) = (σ.tree i).map fun t => π • t :=
  proof_smul_tree π σ i

theorem mem_smul_threads {π : FinPerm 𝔸} {σ : St 𝔸 S X} {i : Thr 𝔸} :
    i ∈ (π • σ).threads ↔ π⁻¹ • i ∈ σ.threads :=
  proof_mem_smul_threads

theorem smul_threads (π : FinPerm 𝔸) (σ : St 𝔸 S X) :
    (π • σ).threads = σ.threads.image (π • ·) :=
  proof_smul_threads π σ

theorem smul_mode (π : FinPerm 𝔸) (σ : St 𝔸 S X) (a : 𝔸) : (π • σ).mode (π a) = σ.mode a :=
  proof_smul_mode π σ a

theorem smul_lk_val (π : FinPerm 𝔸) (σ : St 𝔸 S X) (ℓ : 𝔸) :
    (π • σ).lk.val (π ℓ) = σ.lk.val ℓ :=
  proof_smul_lk_val π σ ℓ

theorem smul_setTree (π : FinPerm 𝔸) (σ : St 𝔸 S X) (i : Thr 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    π • σ.setTree i t = (π • σ).setTree (π • i) (π • t) :=
  proof_smul_setTree π σ i t

theorem smul_addThr (π : FinPerm 𝔸) (σ : St 𝔸 S X) (a : 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    π • σ.addThr a t = (π • σ).addThr (π a) (π • t) :=
  proof_smul_addThr π σ a t

theorem smul_dropThr (π : FinPerm 𝔸) (σ : St 𝔸 S X) (a : 𝔸) :
    π • σ.dropThr a = (π • σ).dropThr (π a) :=
  proof_smul_dropThr π σ a

theorem smul_detach (π : FinPerm 𝔸) (σ : St 𝔸 S X) (a : 𝔸) :
    π • σ.detach a = (π • σ).detach (π a) :=
  proof_smul_detach π σ a

theorem smul_setLock (π : FinPerm 𝔸) (σ : St 𝔸 S X) (ℓ : 𝔸) (s : LockSt) :
    π • σ.setLock ℓ s = (π • σ).setLock (π ℓ) s :=
  proof_smul_setLock π σ ℓ s

theorem smul_dropLock (π : FinPerm 𝔸) (σ : St 𝔸 S X) (ℓ : 𝔸) :
    π • σ.dropLock ℓ = (π • σ).dropLock (π ℓ) :=
  proof_smul_dropLock π σ ℓ

theorem joinable_smul {π : FinPerm 𝔸} {σ : St 𝔸 S X} {a : 𝔸} :
    (π • σ).Joinable (π a) ↔ σ.Joinable a :=
  proof_joinable_smul

theorem joinReady_smul {π : FinPerm 𝔸} {σ : St 𝔸 S X} {a : 𝔸} :
    (π • σ).JoinReady (π a) ↔ σ.JoinReady a :=
  proof_joinReady_smul

theorem joinWait_smul {π : FinPerm 𝔸} {σ : St 𝔸 S X} {a : 𝔸} :
    (π • σ).JoinWait (π a) ↔ σ.JoinWait a :=
  proof_joinWait_smul

theorem enabledT_smul {π : FinPerm 𝔸} {σ : St 𝔸 S X} {t : Tree (thrSig 𝔸 S).R X} :
    (π • σ).EnabledT (π • t) ↔ σ.EnabledT t :=
  proof_enabledT_smul

theorem enabled_smul {π : FinPerm 𝔸} {σ : St 𝔸 S X} {i : Thr 𝔸} :
    (π • σ).Enabled (π • i) ↔ σ.Enabled i :=
  proof_enabled_smul

theorem smul_enabled (π : FinPerm 𝔸) (σ : St 𝔸 S X) :
    (π • σ).enabled = σ.enabled.image (π • ·) :=
  proof_smul_enabled π σ

theorem done_smul {π : FinPerm 𝔸} {σ : St 𝔸 S X} {x : X} :
    (π • σ).Done (π • x) ↔ σ.Done x :=
  proof_done_smul

end St

theorem smul_abort {Y : Type u} [Nominal 𝔸 Y] (π : FinPerm 𝔸) :
    π • (abort : Tree (schedSig 𝔸 S).R Y) = abort :=
  proof_smul_abort π

theorem smul_retIf (π : FinPerm 𝔸) (p : Prop) (σ : St 𝔸 S X) :
    π • retIf p σ = retIf p (π • σ) :=
  proof_smul_retIf π p σ

theorem smul_stepNode (π : FinPerm 𝔸) (σ : St 𝔸 S X) (i : Thr 𝔸) (a : (thrSig 𝔸 S).Act)
    (κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X) :
    π • stepNode σ i a κ =
      stepNode (π • σ) (π • i) (π • a) fun r => π • κ (π⁻¹ • r : (thrSig 𝔸 S).Ret a.kind) :=
  proof_smul_stepNode π σ i a κ

theorem smul_step (π : FinPerm 𝔸) (σ : St 𝔸 S X) (i : Thr 𝔸) :
    π • step σ i = step (π • σ) (π • i) :=
  proof_smul_step π σ i

theorem smul_body (π : FinPerm 𝔸) (σ : St 𝔸 S X) : π • body σ = body (π • σ) :=
  proof_smul_body π σ

/-- The body of the loop is equivariant. -/
theorem body_funSupports : FunSupports (∅ : Set 𝔸) (body (𝔸 := 𝔸) (S := S) (X := X)) :=
  fun π _ σ => smul_body π σ

/-- The program of a pool is equivariant. -/
theorem smul_run (π : FinPerm 𝔸) (σ : St 𝔸 S X) : π • run σ = run (π • σ) :=
  body_funSupports.dagger π (fun _ h => h.elim) σ

end SSA
