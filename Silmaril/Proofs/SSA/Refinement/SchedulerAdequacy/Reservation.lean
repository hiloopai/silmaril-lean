module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.ReturningDefs
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms

/-! Impossibility of the annotated join in Neel Krishnaswami’s heap.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.SchedulerAdequacy.ReturningChild

open Nom SepAlg Pool Outbox.N5
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

variable {M : Machine A (Std.modelD16 A).sig (Heap A)} {l t t₀ a : A}
  {g p z : Resources A} {r r' : A → Code A} {D B N : Finset A}

local notation "sem" => Std.Fml.sem
local notation "cfg" => Cfg A (Ref.ModelD16.sig (Std.modelD16 A)) (Heap A) (Std.Fml A) PUnit
local notation "frame" => Pool.Env A (Heap A) (Std.Fml A) PUnit
local notation "owned" => part l (Val.num 0)

variable {σ τ : Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) PUnit}
  {E : Pool.Env A (Heap A) (Std.Fml A) PUnit}

namespace Proofs

/-- A successful join would put two exclusive copies of the same cell in the parent. -/
theorem no_join {k : Code A} (fit : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (joinN a k, p)) (reserve : Join owned (hdl (Heap A) a (zero l)) p) :
    ¬ Step M sem σ g t B N τ := by
  intro st
  obtain ⟨q, p', _, _, _, act, _⟩ := st.join_inv ht
  obtain ⟨Q, p₀, handle, stopped, deposit, _⟩ := act.join_inv
  have hq := hdl_sub (Sub.of_join_right reserve)
  have hq' := hdl_sub (Sub.of_join_right handle)
  obtain rfl : Q = zero l := Excl.mk.inj (Option.some.inj (hq'.symm.trans hq))
  obtain rfl : p₀ = part l (.num 0) := join_cancel handle reserve
  obtain rfl : q = part l (.num 0) := fit.good.stopped a (zero l) q stopped
  exact Heap.not_mem_right deposit.1 (l := l) (by simp [part, Std.statePart]) (by simp [part, Std.statePart])

inductive Ready (l : A) : Code A → Resources A → Prop
  | before (r : A → Code A) : Ready l (spawn l r) (part l (.num 0))
  | waiting (a : A) (k : Code A) (p : Resources A) :
      Join (part l (.num 0)) (hdl (Heap A) a (zero l)) p → Ready l (joinN a k) p
  | child (p : Resources A) : Ready l (Tree.ret .unit) p

abbrev Shape (l : A) (σ : cfg) :=
  ∀ t c p, σ.pool.val t = some (c, p) → Ready l c p

theorem shape_start {T : Tbl A (Heap A) (Std.Fml A)} {o : Option (Std.Fml A)} :
    Shape l (Cfg.one T t (spawn l r) owned o) := by
  intro i c p h
  obtain rfl : i = t := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans (FMap.val_single_self ..)))
  exact .before _

theorem shape_not_bot (h : Shape l σ) : ¬ σ.AtBot := by
  rintro ⟨i, p, ht⟩
  have no : ∀ {c : Code A}, Ready l c p → c ≠ ⊥ := by
    intro c hc
    cases hc with
    | before | waiting => exact (Tree.bot_ne_node _ _).symm
    | child => exact (Tree.bot_ne_ret _).symm
  exact no (h _ _ _ ht) rfl

theorem reserve {c k : Code A} (h : Ready l c p) (eq : c = joinN a k) :
    Join owned (hdl (Heap A) a (zero l)) p := by
  cases h with
  | before => cases congrArg ActSig.Act.kind (Tree.node_act_inj eq)
  | child => exact (Tree.ret_ne_node _ _ _ eq).elim
  | waiting b _ _ hj =>
    have he : b = a := by
      have ha := Tree.node_act_inj eq
      cases ha
      rfl
    exact he ▸ hj

theorem shape_free (hs : Shape l σ) : ¬ LocalOutcomes.LocalFault M sem D σ := by
  rintro ⟨i, c, p, ent, bad⟩
  cases hs i c p ent with
  | before => exact (LocalOutcomes.threadFault_node.mp bad) ⟨Std.precise _, emp, owned, rfl, join_comm (join_emp _)⟩
  | waiting _ _ _ hj => exact (LocalOutcomes.threadFault_node.mp bad) ⟨_, _, hj⟩
  | child =>
    obtain ⟨_, _, eq, _⟩ := bad
    exact Tree.ret_ne_node _ _ _ eq

theorem shape_step (hs : Shape l σ) (fit : FitsAt sem σ g z) (st : Step M sem σ g t B N τ) : Shape l τ := by
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp (st.mem_pool)
  cases hs t c p ht with
  | waiting _ _ _ reserve => exact (no_join fit ht reserve st).elim
  | before r =>
    obtain ⟨pc, pp, pp', _, a, _, _, _, _, hempty, split, _, _, act, _, _, rfl⟩ := st.fork_inv ht
    obtain rfl : pc = emp := hempty
    obtain rfl : pp = owned := join_func (join_comm (join_emp _)) split
    intro i d v hv
    change ((σ.pool.insert a (Tree.ret .unit, emp)).insert t (joinN a (r a), pp')).val i =
      some (d, v) at hv
    by_cases e : i = t
    · subst i
      rw [FMap.val_insert_self] at hv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv.symm)
      exact .waiting _ _ _ act.fork_inv.2.1
    rw [FMap.val_insert_of_ne _ e] at hv
    by_cases e' : i = a
    · subst i
      rw [FMap.val_insert_self] at hv
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hv.symm)
      exact .child _
    rw [FMap.val_insert_of_ne _ e'] at hv
    exact hs i d v hv
  | child =>
    obtain ⟨_, _, rfl⟩ := st.ret_inv ht
    intro i d v hv
    change (σ.pool.erase t).val i = some (d, v) at hv
    by_cases e : i = t
    · subst i
      simp at hv
    exact hs i d v ((FMap.val_erase_of_ne _ e).symm.trans hv)

theorem domain (hc : Supports (↑D : Set A) (spawn l r)) :
    NoFault.Domain M sem (fun _ => ∅) D (spawn l r) owned := by
  refine ⟨hc, ?_⟩
  intro E _ B q t T o _ _ _ _
  refine NoFault.Free.coind (I := fun u => Shape l u.2.1) shape_start (fun _ h => shape_free h) ?_
  rintro _ _ h (hs | ⟨_, hm⟩)
  · cases hs with | mk hf st _ => exact shape_step h hf st
  · cases hm with | mk _ _ act _ _ => exact fun i c p ent => h i c p (act.pool_eq ▸ ent)

/-- At least one fork or join head survives every internal step. -/
private def Pending (σ : cfg) : Prop :=
  ∃ t c p, σ.pool.val t = some (c, p) ∧ c ≠ Tree.ret .unit

private theorem pending_step (hs : Shape l σ) (alive : Pending σ) (fit : FitsAt sem σ g z)
    (st : Step M sem σ g t B N τ) : Pending τ := by
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp st.mem_pool
  cases hs t c p ht with
  | waiting _ _ _ reserve => exact (no_join fit ht reserve st).elim
  | before r =>
    obtain ⟨_, _, q, _, a, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := st.fork_inv ht
    exact ⟨t, joinN a (r a), q, FMap.val_insert_self .., (Tree.ret_ne_node _ _ _).symm⟩
  | child =>
    obtain ⟨i, c, p, ent, ne⟩ := alive
    have different : i ≠ t := by
      rintro rfl
      exact ne (Prod.mk.inj (Option.some.inj (ent.symm.trans ht))).1
    obtain ⟨_, _, rfl⟩ := st.ret_inv ht
    exact ⟨i, c, p, (FMap.val_erase_of_ne _ different).trans ent, ne⟩

private theorem pending_reach {u v : Finset A × cfg × E.Q} (hr : (sys M sem E).Reach u v)
    (hs : Shape l u.2.1) (hp : Pending u.2.1) : Shape l v.2.1 ∧ Pending v.2.1 := by
  induction hr with
  | refl => exact ⟨hs, hp⟩
  | tail _ tr ih =>
    rcases tr with step | ⟨_, move⟩
    · cases step with | mk fit st _ => exact ⟨shape_step ih.1 fit st, pending_step ih.1 ih.2 fit st⟩
    · cases move with | mk _ _ act _ _ => cases act <;> exact ih

theorem no_end {T : Tbl A (Heap A) (Std.Fml A)} {o : Option (Std.Fml A)} {q q' : E.Q} :
    ¬ Ends M sem E D (Cfg.one T t (spawn l r) owned o) q τ q' := by
  rintro ⟨empty, _, hr⟩
  obtain ⟨i, _, _, hi, _⟩ := (pending_reach hr shape_start
    ⟨t, _, _, FMap.val_single_self .., (Tree.ret_ne_node _ _ _).symm⟩).2
  exact Finset.notMem_empty i (empty ▸ FMap.mem_dom_of_eq_some hi)

theorem no_empty : ¬ ClosedOutcomes.ReachesEmpty M sem g D (Cfg.closed t (spawn l r) owned) := by
  rintro ⟨B, _, _, _, run, _, i, c, p, _, _, _, ht, head, _⟩
  have hr := (reach_still_iff (u := .unit) (u' := .unit)).mpr ⟨B, run⟩
  have hs : Shape l (Cfg.closed t (spawn l r) owned) := shape_start (T := Tbl.nil) (o := none)
  have live := (pending_reach hr hs
    ⟨t, _, _, FMap.val_single_self .., (Tree.ret_ne_node _ _ _).symm⟩).1
  cases live i c p ht with
  | before => cases Tree.node_kind_eq ((Tree.forget_node ..).symm.trans head)
  | waiting => cases Tree.node_kind_eq ((Tree.forget_node ..).symm.trans head)
  | child => rw [Tree.forget_ret] at head; exact Tree.ret_ne_node _ _ _ head

/-- After the fork every possible internal step removes a returning thread. -/
private def After (σ : cfg) :=
  ∀ i c p, σ.pool.val i = some (c, p) → c = Tree.ret .unit ∨ ∃ b k, c = joinN b k

private theorem after_finite {D : Finset A} {σ : cfg}
    (hs : Shape l σ) (ha : After σ) (dv : DivG M sem g D σ) : False := by
  obtain ⟨I, hit, casesI⟩ := dv
  rcases casesI _ _ hit with hb | ⟨_, _, τ, step, hit'⟩
  · exact shape_not_bot hs hb
  cases step with
  | @mk _ i _ _ _ hf st _ =>
    obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp st.mem_pool
    rcases ha _ _ _ ht with rfl | ⟨_, _, rfl⟩
    · have still := shape_step hs hf st
      have hi := st.mem_pool
      obtain ⟨_, _, rfl⟩ := st.ret_inv ht
      refine after_finite still ?_ ⟨I, hit', casesI⟩
      intro j d q hd
      change (σ.pool.erase i).val j = some (d, q) at hd
      by_cases e : j = i
      · simp [e] at hd
      exact ha j d q ((FMap.val_erase_of_ne _ e).symm.trans hd)
    · exact no_join hf ht (reserve (hs _ _ _ ht) rfl) st
termination_by σ.pool.dom.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

theorem no_div : ¬ DivAt M sem (Pool.Env.still PUnit g) D (Cfg.closed t (spawn l r) owned) .unit .unit := by
  rw [divAt_still_iff]
  rintro ⟨I, hit, casesI⟩
  have hs : Shape l (Cfg.closed t (spawn l r) owned) := shape_start (T := Tbl.nil) (o := none)
  rcases casesI _ _ hit with hb | ⟨_, _, τ, step, hit'⟩
  · exact shape_not_bot hs hb
  cases step with
  | @mk _ i _ _ _ hf st _ =>
    obtain rfl : i = t := Finset.mem_singleton.mp st.mem_pool
    refine after_finite (shape_step hs hf st) ?_ ⟨I, hit', casesI⟩
    have ht : (Cfg.closed i (spawn l r) owned).pool.val i = some (spawn l r, owned) := FMap.val_single_self ..
    obtain ⟨pc, _, pp, _, a, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := st.fork_inv ht
    intro j d q hd
    change (((FMap.single i (spawn l r, owned)).insert a (Tree.ret .unit, pc)).insert i
      (joinN a (r a), pp)).val j = some (d, q) at hd
    by_cases e : j = i
    · rw [e, FMap.val_insert_self] at hd
      exact .inr ⟨a, r a, (Prod.mk.inj (Option.some.inj hd.symm)).1⟩
    rw [FMap.val_insert_of_ne _ e] at hd
    by_cases f : j = a
    · rw [f, FMap.val_insert_self] at hd
      exact .inl (Prod.mk.inj (Option.some.inj hd.symm)).1
    rw [FMap.val_insert_of_ne _ f] at hd
    exact (e (Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some hd))).elim

end Proofs

end SSA.Refinement.SchedulerAdequacy.ReturningChild
