module

public import Silmaril.SSA.ThreadCounterexamples.Defs
import Silmaril.SSA.Krishnaswami.Model.Node.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed2.Thms

/-!
# Inverting forced turns of Krishnaswami's scheduler

Both examples have at most one enabled thread. Fresh-name choices still
range over the complement of the supports of the pool and the state.
-/

namespace SSA.ThreadCounterexamples.Proofs

open Nom DeadlockOutcomes

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {σ τ : St 𝔸 S X} {w : W} {i : Thr 𝔸}
  {o : Outcome (Res 𝔸 (X × W))}

omit [Infinite 𝔸] in
public theorem only_main (hs : σ.threads = {Thr.main}) :
    ∀ j, σ.Enabled j → j = Thr.main := by
  rintro j ⟨t, ht, _⟩
  have hi := St.mem_threads.mpr ⟨t, ht⟩
  rwa [hs, Finset.mem_singleton] at hi

public theorem cont_support {a : (thrSig 𝔸 S).Act} {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node a κ)) (b : (thrSig 𝔸 S).R a) : HasSupp (κ b) :=
  ⟨_, Tree.supports_node_sub (St.supports_tree (supp_supports σ) ht) b⟩

public theorem set_cont {a : (thrSig 𝔸 S).Act} {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node a κ)) (b : (thrSig 𝔸 S).R a) :
    (σ.setTree i (κ b)).tree i = some (κ b) :=
  St.tree_setTree_self (St.mem_threads.mpr ⟨_, ht⟩) (cont_support ht b)

private theorem must_step {k : ThrKind} {v : (thrSig 𝔸 S).Arg (.inr k)}
    {κ : (thrSig 𝔸 S).R ⟨.inr k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr k, v⟩ κ)) (hen : σ.Enabled i)
    (hu : ∀ j, σ.Enabled j → j = i) (hf : ¬ M.withSched.Faults (turn σ i) w)
    (ho : o ∈ pool M σ w) :
    ∃ B σ' w' r, Disjoint B (supp σ) ∧ M.withSched.Exits (turn σ i) w B (.inr σ') w' ∧
      r ∈ pool M σ' w' ∧ o = restrict B r := by
  rcases pool_unfold.mp ho with h | ⟨B, σ', w', r, hs, hr, he⟩
  · exfalso
    cases o with
    | exit _ =>
      obtain ⟨x, hx, _⟩ := h
      exact St.not_done_of_enabled hen ⟨x, hx⟩
    | diverge =>
      obtain ⟨j, hj⟩ := h
      rw [hu j ⟨_, hj, St.enabledT_bot σ⟩, ht] at hj
      exact Tree.bot_ne_node _ _ (Option.some.inj hj.symm)
    | deadlock =>
      rcases h with ⟨_, hn⟩ | ⟨j, _, _, _, hj, _⟩
      · exact hn i hen
      · rw [hu j ⟨_, hj, St.enabledT_base _ _ _ _⟩, ht] at hj
        cases Tree.node_kind_eq (Option.some.inj hj)
    | fault =>
      obtain ⟨j, hj, h'⟩ := Machine.PoolFault.turn h
      exact hf (hu j hj ▸ h')
  · obtain ⟨j, hj, hx⟩ := hs.turn
    exact ⟨B, σ', w', r, hs.disjoint_st, hu j hj ▸ hx, hr, he⟩

public theorem forced {k : ThrKind} {v : (thrSig 𝔸 S).Arg (.inr k)}
    {κ : (thrSig 𝔸 S).R ⟨.inr k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr k, v⟩ κ))
    (hu : ∀ j, σ.Enabled j → j = i) (hs : M.PoolStep σ w ∅ τ w)
    (he : turn σ i = Tree.ret (.inr τ)) (ho : o ∈ pool M σ w) : o ∈ pool M τ w := by
  obtain ⟨j, hj⟩ := hs.enabled
  obtain ⟨_, _, _, _, _, hx, hr, rfl⟩ :=
    must_step ht (hu j hj ▸ hj) hu (he ▸ M.withSched.not_faults_ret) ho
  rw [he] at hx
  obtain ⟨rfl, eq, rfl⟩ := M.withSched.exits_ret_iff.mp hx
  cases Sum.inr.inj eq
  rwa [restrict_empty]

public theorem forced_fresh {k : ThrKind} {v : (thrSig 𝔸 S).Arg (.inr k)}
    {κ : (thrSig 𝔸 S).R ⟨.inr k, v⟩ → Tree (thrSig 𝔸 S).R X} {f : 𝔸 → St 𝔸 S X}
    (ht : σ.tree i = some (Tree.node ⟨.inr k, v⟩ κ)) (hen : σ.EnabledT (Tree.node ⟨.inr k, v⟩ κ))
    (hu : ∀ j, σ.Enabled j → j = i)
    (he : turn σ i = Tree.node ⟨.inr .fresh, PUnit.unit⟩ fun a => Tree.ret (.inr (f a)))
    (ho : o ∈ pool M σ w) :
    ∃ a ∉ supp σ, a ∉ supp w ∧ ∃ r ∈ pool M (f a) w, o = restrict {a} r := by
  have hf : ¬ M.withSched.Faults (turn σ i) w := by
    rw [he, Machine.faults_node_ret]
    intro h
    cases h
  obtain ⟨_, _, _, r, hd, hx, hr, rfl⟩ := must_step ht ⟨_, ht, hen⟩ hu hf ho
  rw [he] at hx
  obtain ⟨a, ha, _, eq⟩ := Machine.exits_node_ret.mp hx
  obtain ⟨rfl, rfl, hw⟩ := Machine.fresh_step ha
  exact ⟨a, Finset.disjoint_singleton_left.mp hd, hw, r, Sum.inr.inj eq ▸ hr, rfl⟩

public theorem done_result {x : X} (hd : σ.Done x) (ho : o ∈ pool M σ w) :
    o = .exit (Res.mk ∅ (x, w)) := by
  have hn : ∀ j, ¬ σ.Enabled j := fun _ h => St.not_done_of_enabled h ⟨x, hd⟩
  rcases pool_unfold.mp ho with h | ⟨_, _, _, _, hs, _⟩
  · cases o with
    | exit _ =>
      obtain ⟨_, hy, rfl⟩ := h
      rw [hy.unique hd]
    | diverge =>
      obtain ⟨j, hj⟩ := h
      exact (hn j ⟨_, hj, St.enabledT_bot σ⟩).elim
    | deadlock =>
      rcases h with ⟨h, _⟩ | ⟨j, _, _, _, hj, _⟩
      · exact (h ⟨x, hd⟩).elim
      · exact (hn j ⟨_, hj, St.enabledT_base _ _ _ _⟩).elim
    | fault =>
      obtain ⟨j, hj⟩ := Machine.PoolFault.enabled h
      exact (hn j hj).elim
  · obtain ⟨j, hj⟩ := hs.enabled
    exact (hn j hj).elim

variable {t u : Tree (thrSig 𝔸 S).R X} {b : 𝔸}

/-- Exactly main and one joinable child. -/
public structure Two (σ : St 𝔸 S X) (b : 𝔸) (t u : Tree (thrSig 𝔸 S).R X) : Prop where
  threads : σ.threads = insert (.inl b) {Thr.main}
  main : σ.tree Thr.main = some t
  child : σ.tree (.inl b) = some u
  mode : σ.mode b = some .joinable

public theorem forked {κ : 𝔸 ⊕ PUnit → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree Thr.main = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ))
    (hs : σ.threads = {Thr.main}) (b : 𝔸) :
    Two ((σ.setTree Thr.main (κ (.inl b))).addThr b (κ (.inr PUnit.unit)))
      b (κ (.inl b)) (κ (.inr PUnit.unit)) := by
  refine ⟨?_, ?_, ?_, St.mode_addThr_self _ _ _⟩
  · rw [St.threads_addThr, St.threads_setTree, hs]
  · rw [St.tree_addThr_of_ne (by simp [Thr.main])]
    exact set_cont ht (.inl b)
  · exact St.tree_addThr_self _ _ (cont_support ht (.inr PUnit.unit))

omit [Infinite 𝔸] in
public theorem Two.only (h : Two σ b t u) (hu : ¬ σ.EnabledT u) :
    ∀ j, σ.Enabled j → j = Thr.main := by
  rintro j ⟨v, hv, he⟩
  have hi := St.mem_threads.mpr ⟨v, hv⟩
  rw [h.threads, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact (hu (Option.some.inj (hv.symm.trans h.child) ▸ he)).elim
  · rfl

public theorem Two.joined {κ : PUnit → Tree (thrSig 𝔸 S).R X}
    (h : Two σ b (Tree.node ⟨.inr .join, b⟩ κ) u) (hu : Ended u) (ho : o ∈ pool M σ w) :
    ∃ τ : St 𝔸 S X, τ.threads = {Thr.main} ∧ τ.tree Thr.main = some (κ PUnit.unit) ∧
      τ.lk = σ.lk ∧ o ∈ pool M τ w := by
  have hj := St.joinReady_iff.mpr ⟨h.mode, u, h.child, hu⟩
  have hr := forced h.main (h.only (St.not_enabledT_of_ended hu)) (.join h.main hj)
    (turn_of_pos h.main (stepNode_join _ _ _ _) hj) ho
  refine ⟨(σ.setTree Thr.main (κ PUnit.unit)).dropThr b, ?_, ?_, rfl, hr⟩
  · rw [St.threads_dropThr, St.threads_setTree, h.threads]
    simp [Thr.main]
  · rw [St.tree_dropThr_of_ne (by simp [Thr.main])]
    exact set_cont h.main PUnit.unit

omit [Infinite 𝔸] in
public theorem alone_done {x : X} (hs : σ.threads = {Thr.main})
    (ht : σ.tree Thr.main = some (Tree.ret x)) : σ.Done x := by
  refine St.done_iff.mpr ⟨ht, ?_⟩
  intro j v hv
  have hi := St.mem_threads.mpr ⟨v, hv⟩
  rw [hs, Finset.mem_singleton] at hi
  rw [hi, ht, Option.some.injEq] at hv
  exact hv ▸ ended_ret x

public theorem closed_main {A : SSA.Std.sig.Ty} (r : Ref.CTm (SSA.Std.thr 𝔸) [] (.arr A) .reg) :
    (ClosedPoolSafety.closedPool r).tree Thr.main = some (Tree.forget (r.den PUnit.unit)) :=
  St.tree_init_main ⟨_, Tree.forget_supports (r.supports_den PUnit.unit)⟩

@[expose] public noncomputable def stopped : Tree (thrSig 𝔸 S).R X :=
  Tree.forget (Tree.stopT (Fml := (SSA.Std.thr 𝔸).Fml))

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
public theorem ended_stopped : Ended (stopped (𝔸 := 𝔸) (S := S) (X := X)) := by
  unfold stopped
  erw [Tree.stopT_eq, Tree.forget_node]
  exact ended_stop _

end SSA.ThreadCounterexamples.Proofs
