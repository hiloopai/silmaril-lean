module

public import Silmaril.SSA.RALockTranslation.PrivateAlias.Thms
public import Silmaril.SSA.RALockTranslation.Delivery.Thms

/-! Why a guard already present in Neel Krishnaswami's named lock
machine has different freshness constraints from a local loan.
See NOTICES/KrishnaswamiSSA and parallel §§8.7–8 and 9.4(d). -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {g : Registry A L El} {i : L}
  {l τ x b : A} {H : Hist A (Val A)} {v u : Val A} {F : Finset L} {B C : Finset A}
  {p w z : WStore A (Val A)}

/-- Every old message contributes its payload and view names to
the support of the entire store. -/
theorem message_support {m : Msg A (Val A)} {t : ℕ} (hx : w.val.val x = some (.hist H))
    (hm : H.msg t = some m) : supp (𝔸 := A) m ⊆ supp (𝔸 := A) w.val := by
  exact supp_subset (fun π h => Hist.smul_msg_fix (Cell.hist_fix (Store.smul_val_fix h hx)) hm)

/-- A well-formed RA allocation avoids the entire store and the
allocated value. All pre-existing cells are preserved. -/
theorem allocation_store (st : (raW A (Val A)).Step (Tree.op ⟨.alloc, (τ, u)⟩) w B (Tree.ret b) z) :
    B = {b} ∧ b ∉ supp (𝔸 := A) w.val ∧ b ∉ supp u ∧
      ∃ U, w.val.val τ = some (.view U) ∧ z.val = w.val.put b (some (.hist (Hist.empty.add 0 (u, U)))) := by
  obtain ⟨O, a, ho, hm, hs, ⟨_, ht, ha⟩, hw, he⟩ := (Step.of_sub st).node_inv
  obtain rfl := Tree.ret_inj he
  rw [RA.step_alloc] at ho
  obtain ⟨c, d, hc, hd, eq, hn, hu, hz⟩ := newStep_mem
    (fun _ _ _ hf hf' hπ => allocF_fix hf hf' (smul_eq_of_fixes_supp (𝔸 := A) hπ))
    ho hm hs hw (ha.mono_right ((supp_val_subset_alloc τ u).trans (supp_subset (Tree.supports_node_act ht))))
  cases c with
  | hist H => cases hd
  | view U =>
    cases hd
    exact ⟨eq, hn, hu, U, hc, hz⟩

/-- When the lock sees the last value *before* allocation, an
adjacent successful borrow makes the next read see precisely that
value. It cannot be the newly allocated pointer. -/
theorem allocation_borrow_read {y : WStore A (Val A) × Free L}
    (hv : Visible p (g.key i) x H v)
    (st : (lockMachine g.locks).Step (memOp El ⟨.alloc, (τ, u)⟩)
      (p, Free.some F) B (Tree.ret b) (w, Free.some F))
    (ex : (lockMachine g.locks).Exits (borrow (g.family i) (g.key i) τ) (w, Free.some F) C () y) :
    v ≠ .name b ∧ ∀ D r, (∃ s, (lockMachine g.locks).Step
      (memOp El ⟨.read, (τ, x)⟩) y D (Tree.ret r) s) ↔ D = ∅ ∧ r = v := by
  obtain ⟨_, hn, _, _, _, hw⟩ := allocation_store ((memory_step g _ _ _).mp st).2
  obtain ⟨_, _, hV, hH, _, hm⟩ := id hv
  have ne : v ≠ .name b := by
    intro h
    apply hn
    apply message_support hH hm
    rw [supp_prod, h, Val.supp_name]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  have unchanged {a : A} {c : Cell A (Val A)} (hc : p.val.val a = some c) :
      w.val.val a = p.val.val a := by
    rw [hw, Store.put_val_ne _ _ (show a ≠ b from fun e => hn (e ▸ Store.mem_supp_of_val hc))]
  have hv' := borrow_visible (visible_of_eq hv (unchanged hV) (unchanged hH)) ex
  obtain ⟨z, bits⟩ := y
  obtain rfl := (borrow_exit ex).2.1
  exact ⟨ne, fun _ _ => visible_read_iff hv'⟩

/-- Every name bound on a completed registered run avoids *all*
the names of a message already present at entry. Interleavings
and subsequent overwrites are allowed. -/
theorem binders_avoid_message {X : Type} [Nominal A X] {c : Tree (raLockSig A (Val A) El).R X}
    {a : X} {y : WStore A (Val A) × Free L} {m : Msg A (Val A)} {t : ℕ}
    (ha : Acts (Registered g) c) (hx : w.val.val x = some (.hist H)) (hm : H.msg t = some m)
    (ex : (lockMachine g.locks).Exits c (w, Free.some F) B a y) :
    Disjoint B (supp (𝔸 := A) m) := by
  suffices h : ∀ u d D b z, (lockMachine g.locks).Exits d u D b z →
      (lockMachine g.locks).Reaches c (w, Free.some F) d u → Disjoint D (supp (𝔸 := A) m) from
    h _ _ _ _ _ ex (.refl _ _)
  intro u d D b z e
  induction e with
  | ret => exact fun _ => Finset.disjoint_empty_left _
  | @step c' _ w' _ _ _ _ _ st _ ih =>
    intro r
    obtain ⟨J, hj, hg⟩ := history_prefix r ha rfl hx
    have hit := (hg.1 t (by rw [hm]; exact Option.some_ne_none _)).trans hm
    have sub : supp (𝔸 := A) m ⊆ supp (𝔸 := A) w' := by
      rw [show supp (𝔸 := A) w' = _ from supp_prod w'.1 w'.2, StInv.supp_val]
      exact (message_support hj hit).trans Finset.subset_union_left
    exact Finset.disjoint_union_left.mpr ⟨st.disjoint.mono_right sub, ih (r.tail st)⟩

/-- On the named machine the *same tree* can return only an
initial message. None of its binders can occur in the reply.
No currency premise is needed. If the lock view was current,
the reply is forced to the last payload. -/
theorem named_allocation_read {G : Finset Unit} {y : WStore A (Val A) × Free Unit}
    (hx : w.val.val x = some (.hist H))
    (ex : (lockMachine (cellRegistry l x).locks).Exits (reservedAllocateThenTake l τ x)
      (w, Free.some G) B v y) :
    (∃ t U, H.msg t = some (v, U)) ∧ Disjoint B (supp (𝔸 := A) v) ∧
      (∀ u, Visible w l x H u → v = u) := by
  let g := cellRegistry l x
  have run := ex
  unfold reservedAllocateThenTake at run
  rw [allocate_body] at run
  obtain ⟨a, ⟨z, _⟩, _, _, st, rest, _⟩ := named_op_first run
  obtain ⟨rfl, alloc⟩ := (memory_step g _ _ _).mp st
  obtain ⟨_, hn, _, _, _, hz⟩ := allocation_store alloc
  have keep {j : A} {c : Cell A (Val A)} (hc : w.val.val j = some c) :
      z.val.val j = w.val.val j := by
    rw [hz, Store.put_val_ne _ _ (show j ≠ a from fun e => hn (e ▸ Store.mem_supp_of_val hc))]
  change (lockMachine g.locks).Exits
    ((borrow (g.family ()) l τ).bind fun _ => (body One τ (headRead x)).bind
      fun b => (returnLock (g.family ()) l τ).bind fun _ => Tree.ret b) _ _ _ _ at rest
  rw [headRead_body] at rest
  unfold borrow transfer at rest
  erw [Tree.bind_assoc] at rest
  obtain ⟨_, _, _, _, take, rest, _⟩ := named_op_first rest
  obtain ⟨_, _, rfl, _⟩ := (take_step g () _ _).mp take
  erw [Tree.bind_assoc] at rest
  obtain ⟨n, ⟨p, _⟩, _, _, fork, rest, _⟩ := named_op_first rest
  obtain ⟨_, ⟨q, _⟩, _, _, sync, rest, _⟩ := named_op_first rest
  obtain ⟨rfl, hf⟩ := (memory_step g _ _ _).mp fork
  obtain ⟨rfl, hs⟩ := (memory_step g _ _ _).mp sync
  obtain ⟨_, _, hl, ht, _, _, hc⟩ := copyJoin_steps hf hs
  obtain ⟨r, _, _, _, rd, rest, _⟩ := named_op_first rest
  obtain ⟨_, read⟩ := (memory_step g _ _ _).mp rd
  unfold returnLock transfer at rest
  erw [Tree.bind_assoc, Tree.bind_assoc] at rest
  obtain ⟨_, _, _, _, _, rest, _⟩ := named_op_first rest
  obtain ⟨_, _, _, _, _, rest, _⟩ := named_op_first rest
  obtain ⟨_, _, _, _, _, rest, _⟩ := named_op_first rest
  have ev : r = v := ((exits_ret_iff _).mp rest).2.1.symm
  subst r
  have hh : q.val.val x = some (.hist H) := by
    have hk := (keep hx).trans hx
    have ne : x ≠ τ := by intro e; rw [e, ht] at hk; cases hk
    rw [(copyJoin_store hl ht hc).2, Store.put_val_ne _ _ ne, hk]
  obtain ⟨_, _, ho, hm, hb, _, _, eq⟩ := (Step.of_sub read).node_inv
  obtain rfl := Tree.ret_inj eq
  rw [RA.step_read] at ho
  obtain ⟨_, _, _, _, _, _, _, hH, ⟨_, _, t, _, rfl, rfl, _, hit, _, _⟩, _⟩ :=
    relStep_mem ho hm hb
  cases hH.symm.trans hh
  have avoid := binders_avoid_message (plan_target (allocation_plan l τ x false)).1 hx hit ex
  rw [supp_prod] at avoid
  refine ⟨⟨t, _, hit⟩, avoid.mono_right Finset.subset_union_left, fun u hv => ?_⟩
  obtain ⟨_, _, hu, _⟩ := id hv
  have hv' := copyJoin_visible (visible_of_eq hv (keep hu) (keep hx)) ht hc
  exact (latest_read hv' read).2.1

end SSA.RALockTranslation.Proofs
