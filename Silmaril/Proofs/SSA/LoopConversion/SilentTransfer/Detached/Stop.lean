module

public import Silmaril.SSA.Krishnaswami.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAdvanceRun.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetach.Thms
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Thms

/-! Scheduling a detached stop in Neel Krishnaswami's SSA-v2 system.
Independent proof. See [the notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md). -/

namespace SSA.LoopConversion.SilentTransfer.Proofs.Detached

open Pool Nom SepAlg
open scoped ProdAlg

variable {A F W X : Type} [DecidableEq A] {S : ActSig} {a : A}
  {σ τ : Cfg A S W F X} {Q : F} {p : Part A W F}

private theorem erase_comm {B : Type} (m : FMap A B) (i j : A) :
    (m.erase i).erase j = (m.erase j).erase i := by
  apply FMap.ext_val
  funext k
  by_cases ne : i = j
  · rw [ne]
  by_cases hi : k = i
  · subst k; simp [ne]
  by_cases hj : k = j
  · subst k; simp [hi]
  simp [hi, hj]

variable [Infinite A] [NomSepAlg A W] [Nominal A F]

/-- Only while the source worker is live. Its tokens within p go to rest,
and its separate run token disappears. No table entry or outbox is deleted. -/
private structure Ahead (a : A) (p : Part A W F) (Q : F) (σ τ : Cfg A S W F X) : Prop where
  alive : σ.pool.val a = some (Tree.stopT, p)
  token : σ.tok.val a = some Q
  missing : σ.th.val a = none
  rest : Join p σ.rest τ.rest
  shape : τ = ((σ.dropThr a).setRest τ.rest).dropTok a

namespace Ahead

variable (h : Ahead a p Q σ τ)

include h in
private theorem table_eq : τ.toTbl = σ.toTbl := (congrArg Cfg.toTbl h.shape).trans rfl
include h in
private theorem pool_eq : τ.pool = σ.pool.erase a := congrArg Cfg.pool h.shape
include h in
private theorem tok_eq : τ.tok = σ.tok.erase a := congrArg Cfg.tok h.shape
include h in
private theorem out_eq : τ.out = σ.out := (congrArg Cfg.out h.shape).trans rfl

private theorem of_fields (al : σ.pool.val a = some (Tree.stopT, p)) (tk : σ.tok.val a = some Q)
    (no : σ.th.val a = none) (jr : Join p σ.rest τ.rest) (tb : τ.toTbl = σ.toTbl)
    (pl : τ.pool = σ.pool.erase a) (tk' : τ.tok = σ.tok.erase a) (ot : τ.out = σ.out) :
    Ahead a p Q σ τ := by
  refine ⟨al, tk, no, jr, ?_⟩
  cases τ
  exact Cfg.mk.injEq .. |>.mpr ⟨tb, pl, tk', ot, rfl⟩

private theorem carries : CarriesTh (Ahead (S := S) (X := X) a p Q) (· ≠ a) a none where
  tbl T h keep := by
    have absent := keep.trans h.missing
    exact of_fields h.alive h.token absent h.rest (Tbl.thDel_of_none absent) h.pool_eq h.tok_eq h.out_eq
  setThr c b h ne := of_fields ((FMap.val_insert_of_ne _ ne.symm _).trans h.alive)
    h.token h.missing h.rest h.table_eq
    ((congrArg (fun m : FMap A _ => m.insert _ (c, b)) h.pool_eq).trans (fmap_erase_insert_comm _ ne _).symm)
    h.tok_eq h.out_eq
  dropThr h ne := of_fields ((FMap.val_erase_of_ne _ ne.symm).trans h.alive) h.token h.missing h.rest
    h.table_eq ((congrArg (fun m : FMap A _ => m.erase _) h.pool_eq).trans (erase_comm ..)) h.tok_eq h.out_eq
  putOut x p' h _ := of_fields h.alive h.token h.missing h.rest h.table_eq h.pool_eq h.tok_eq
    (congrArg (fun m : FMap A _ => m.insert _ (x, p')) h.out_eq)
  setTok v h ne := of_fields h.alive ((FMap.val_insert_of_ne _ ne.symm _).trans h.token)
    h.missing h.rest h.table_eq h.pool_eq
    ((congrArg (fun m : FMap A _ => m.insert _ v) h.tok_eq).trans (fmap_erase_insert_comm _ ne _).symm) h.out_eq
  dropTok h ne := of_fields h.alive ((FMap.val_erase_of_ne _ ne.symm).trans h.token) h.missing h.rest
    h.table_eq h.pool_eq ((congrArg (fun m : FMap A _ => m.erase _) h.tok_eq).trans (erase_comm ..)) h.out_eq

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {sem : F → Set (Part A W F)} {σ' : Cfg A S W F X} {g z : Part A W F}

include h in
private theorem actual (hp : p ∈ sem Q) : Step M sem σ g a ∅ ∅ τ := by
  rw [h.shape]
  have node := h.alive
  rw [Tree.stopT_eq] at node
  exact .stopRest node h.token hp h.missing h.rest

include h in
private theorem whole (M : Machine A S W) (hp : p ∈ sem Q) (fit : FitsAt sem σ g z) :
    ∃ w, FitsAt sem τ g w ∧ w.1 = z.1 ∧ w.2.2.2.dom ⊆ z.2.2.2.dom := by
  obtain ⟨w, fw, same, less⟩ := (h.actual (M := M) hp).fitsAt fit
  rw [Finset.union_empty] at less
  refine ⟨w, fw, same ?_, less⟩
  intro k v κ b eq
  rw [h.alive, Tree.stopT_eq] at eq
  cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj eq)).1

include h in
private theorem other {s : A} {B N : Finset A} (hp : p ∈ sem Q) (fit : FitsAt sem σ g z)
    (step : Step M sem σ g s B N σ') (ne : s ≠ a) (avoid : a ∉ B) :
    ∃ τ', Step M sem τ g s B N τ' ∧ Ahead a p Q σ' τ' := by
  obtain ⟨w, fw, same, less⟩ := h.whole M hp fit
  have actor : τ.pool.val s = σ.pool.val s := by rw [h.pool_eq, FMap.val_erase_of_ne _ ne]
  have tk : τ.tok.val s = σ.tok.val s := by rw [h.tok_eq, FMap.val_erase_of_ne _ ne]
  have table : τ.toTbl = σ.toTbl.thSet a none := h.table_eq.trans (Tbl.thDel_of_none h.missing).symm
  refine Step.carry_th carries step h ne table ne avoid ?_ actor tk ?_ ?_ ?_
  · intro c b hb
    obtain ⟨r, _, j⟩ := fit.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hb))
    rw [Cfg.part_thr_of hb] at j
    exact hdl_none_of_sub ⟨r, join_comm j⟩ (by rw [fit.agree.hdls a, h.missing]; rfl)
  · intro v prod
    rw [prod.func fit.prod]
    exact ⟨w, fw.prod, same, fun _ _ bad hm => bad (less hm)⟩
  · intro b _ fresh no
    rw [h.pool_eq, FMap.dom_erase, h.out_eq]
    exact ⟨fun hm => fresh (Finset.mem_of_mem_erase hm), no,
      fun eq => fresh (eq.symm ▸ FMap.mem_dom_of_eq_some h.alive)⟩
  · intro c b r hb jr
    -- Another detached stop adds its part to rest in the opposite order.
    have there := actor.trans hb
    obtain ⟨w', hw⟩ := bigJoin_join (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some there))
      Cfg.rest_mem_slots (by simp) fw.prod
    rw [Cfg.part_thr_of there] at hw
    obtain ⟨r', hr', both⟩ := join_assoc' hw (join_comm h.rest)
    rw [join_func hr' jr] at both
    have e := carries.dropThr h ne
    exact ⟨w', hw, of_fields e.alive e.token e.missing (join_comm both)
      e.table_eq e.pool_eq e.tok_eq e.out_eq⟩

omit [∀ k, Nominal A (S.Ret k)] in
public theorem missing_node {T T' : Tbl A W F} {g' : Part A W F} {l : Pool.Lbl A W F}
    (hm : EAct sem T g l T' g') (miss : T.th.val a = none) (fresh : a ∉ l.new) :
    T'.th.val a = none := by
  cases hm with
  | gone => exact miss
  | fork b R act _ =>
    have ne : b ≠ a := fun eq => fresh (eq ▸ Finset.mem_singleton_self b)
    exact (act.thSet (a := a) (fun e => ne (Option.some.inj e)) none).2.trans miss
  | stop b R r _ hit act =>
    have ne : b ≠ a := by rintro rfl; rw [miss] at hit; cases hit
    exact (act.thSet (a := a) (fun e => ne (Option.some.inj e)) none).2.trans miss
  | node plain act =>
    cases act with
    | fork | stop => cases plain
    | join b _ _ _ hit _ | detach b _ _ _ _ hit _ =>
      have ne : a ≠ b := by rintro rfl; rw [miss] at hit; cases hit
      exact (FMap.val_erase_of_ne _ ne).trans miss
    | newlock | acquire | release | destroy => exact miss

omit [∀ k, Nominal A (S.Ret k)] in
include h in
private theorem observer {g' : Part A W F} {l : MvLbl A W F X} (fit : FitsAt sem σ g z)
    (move : Move sem σ g l σ' g') :
    ∃ τ', Move sem τ g l τ' g' ∧ Ahead a p Q σ' τ' := by
  have al := FMap.mem_dom_of_eq_some h.alive
  cases move with
  | quiet ht => exact ⟨τ, .quiet ht, h⟩
  | @node _ l T act disj =>
    have fresh : a ∉ l.new := fun hit => Finset.disjoint_left.mp disj hit (Finset.mem_union_left _ al)
    have missing := missing_node act h.missing fresh
    refine ⟨τ.withTbl T, .node (h.table_eq.symm ▸ act) ?_, ?_⟩
    · rw [h.pool_eq, h.out_eq, FMap.dom_erase]
      exact disj.mono_right (Finset.union_subset_union_left (Finset.erase_subset ..))
    · exact of_fields h.alive h.token missing h.rest rfl h.pool_eq h.tok_eq h.out_eq
  | @cont _ t x b b' out tok part =>
    have ne : t ≠ a := fun e => Finset.disjoint_left.mp fit.out al (e ▸ FMap.mem_dom_of_eq_some out)
    have eq : τ.tok.val t = σ.tok.val t := by rw [h.tok_eq, FMap.val_erase_of_ne _ ne]
    have ho : τ.out.val t = some (x, b) := by rw [h.out_eq, out]
    have same : τ.tokPart t = σ.tokPart t := congrArg (optTok W t) eq
    have jt : Join b (τ.tokPart t) b' := same.symm ▸ tok
    refine ⟨(τ.dropOut t).dropTok t, ?_, carries.dropTok ?_ ne⟩
    · rw [← eq]
      exact .cont ho jt part
    · exact of_fields h.alive h.token h.missing h.rest h.table_eq h.pool_eq h.tok_eq
        (congrArg (fun m : FMap A _ => m.erase t) h.out_eq)

include h in
private theorem catches_up {B N : Finset A} (step : Step M sem σ g a B N σ') : σ' = τ := by
  have hit := h.alive
  rw [Tree.stopT_eq] at hit
  cases step with
  | stop _ _ ht _ => rw [h.missing] at ht; cases ht
  | stopRest thread _ _ _ jr =>
    have ep := (Prod.mk.inj (Option.some.inj (thread.symm.trans hit))).2
    rw [ep] at jr
    rw [join_func jr h.rest]
    exact h.shape.symm
  | ret th => exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (th.symm.trans hit))).1).elim
  | base th _ _ _ _ | fork th _ _ _ _ _ _ _ _ | join th _ | detach th _
  | newlock th _ | acquire th _ | release th _ | destroy th _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (th.symm.trans hit))).1

end Ahead

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}

-- Once the late stop occurs, compare the same configurations.
-- In particular, never delete a later occupant of the same key.
private inductive Relation (E : Pool.Env A W F X) (a : A) (p : Part A W F) (Q : F) :
    ℕ → Finset A × Cfg A S W F X × E.Q → Finset A × Cfg A S W F X × E.Q → Prop
  | pending {D σ τ q} : a ∈ D → Ahead a p Q σ τ → Relation E a p Q 1 (D, σ, q) (D, τ, q)
  | settled {u v} : v.1 ⊆ u.1 → v.2 = u.2 → Relation E a p Q 0 u v

private theorem schedule (hp : p ∈ sem Q) :
    (sys M sem E).ISim (sys M sem E) (Relation E a p Q) where
  step _ _ _ _ rel tr := by
    cases rel with
    | settled sub eq =>
      obtain ⟨v, go, inc, same⟩ := fewer_sim.step _ _ _ ⟨sub, eq⟩ tr
      exact .inl ⟨0, v, v, go, .refl, .settled inc same⟩
    | @pending D σ τ q ha h =>
      cases tr with
      | @mk _ _ σ' _ s B N z fit step disj =>
        by_cases ne : s = a
        · subst s
          have eq := h.catches_up step
          subst σ'
          exact .inr ⟨0, Nat.zero_lt_one, .settled
            (Finset.subset_union_left.trans Finset.subset_union_left) rfl⟩
        obtain ⟨w, fw, same, _⟩ := h.whole M hp fit
        have avoid := fun hb => Finset.disjoint_left.mp disj hb (Finset.mem_union_left _ ha)
        obtain ⟨τ', next, ahead⟩ := h.other hp fit step ne avoid
        have go : (sys M sem E).step (D, τ, q) (D ∪ N ∪ supp z.1, τ', q) := by
          rw [← same]
          exact .mk fw next (same ▸ disj)
        exact .inl ⟨1, _, _, go, .refl,
          .pending (Finset.mem_union_left _ (Finset.mem_union_left _ ha)) ahead⟩
  move _ _ _ b _ rel tr := by
    cases rel with
    | settled sub eq =>
      obtain ⟨b', v, go, flag, inc, same⟩ := fewer_sim.move _ _ _ _ ⟨sub, eq⟩ tr
      exact ⟨0, b', v, go, flag, .settled inc same⟩
    | @pending D σ τ q ha h =>
      cases tr with
      | @mk _ _ σ' _ q' B N l z fit env move after disj =>
        obtain ⟨w, fw, same, _⟩ := h.whole M hp fit
        obtain ⟨τ', next, ahead⟩ := h.observer fit move
        have go : (sys M sem E).move (D, τ, q) b (D ∪ N ∪ supp z.1, τ', q') := by
          rw [← same]
          exact .mk fw env next ((ahead.actual (M := M) hp).fits after) (same ▸ disj)
        exact ⟨1, b, _, go, id, .pending (Finset.mem_union_left _ (Finset.mem_union_left _ ha)) ahead⟩
  bot _ _ v rel hit := by
    refine ⟨v, .refl, ?_⟩
    cases rel with
    | settled sub eq => exact fewer_sim.bot _ _ ⟨sub, eq⟩ hit
    | pending _ h =>
      obtain ⟨i, b, here⟩ := hit
      have ne : i ≠ a := by
        rintro rfl
        have eq := (Prod.mk.inj (Option.some.inj (here.symm.trans h.alive))).1
        rw [Tree.stopT_eq] at eq
        exact Tree.bot_ne_node _ _ eq
      exact ⟨i, b, by rw [h.pool_eq, FMap.val_erase_of_ne _ ne]; exact here⟩

public theorem stopRest_marks {D : Finset A} {q : E.Q} {r z : Part A W F}
    (fit : FitsAt sem σ (E.part q) z) (res : supp z.1 ⊆ D) (idKnown : a ∈ D)
    (atStop : σ.pool.val a = some (Tree.stopT, p)) (tok : σ.tok.val a = some Q)
    (absent : σ.th.val a = none) (post : p ∈ sem Q) (add : Join p σ.rest r) :
    let τ := ((σ.dropThr a).setRest r).dropTok a
    (sys M sem E).step (D, σ, q) (D, τ, q) ∧
      ((sys M sem E).Inf (D, σ, q) ↔ (sys M sem E).Inf (D, τ, q)) := by
  let τ := ((σ.dropThr a).setRest r).dropTok a
  have gap : Ahead a p Q σ τ := ⟨atStop, tok, absent, add, rfl⟩
  have go := EStep.mk (D := D) fit (gap.actual (M := M) post) (Finset.disjoint_empty_left _)
  rw [Finset.union_empty, Finset.union_eq_left.mpr res] at go
  exact ⟨go, (schedule post).inf (.pending idKnown gap), Sys.Inf.of_reach (.step go)⟩

end SSA.LoopConversion.SilentTransfer.Proofs.Detached
