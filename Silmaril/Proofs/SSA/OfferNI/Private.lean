module

public import Silmaril.Proofs.SSA.OfferNI.Edit

/-! Replay the private schedule until the first external input. The
base-action argument adapts the RoundNames.Receipt proof to a fixed
frame and a changing set of edited slots. -/

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

variable {w v : A} {T U : Table A} {K : Set (Slot A)} {g g' : Payload A}
  {σ τ : Cfg A S (Heap A) (Std.Fml A) X} {D B N : Finset A} {t : A}

private theorem action {m : Lbl A (Heap A) (Std.Fml A)} {T'} (h : Edit w v K T U)
    (act : TAct Std.Fml.sem T g m T' g')
    (ok : ∀ i Q r, readSlot m = some i → i ∉ K → Holds T i Q r → w ∉ supp Q → w ∉ m.given) :
    ∃ V, TAct Std.Fml.sem U g m V g' ∧ Edit w v (writers true K T) T' V := by
  cases act with
  | fork a Q absent j =>
    exact ⟨_, .fork a Q (by simp [h.th, absent]) j, (h.stay true).thIns a (Q, .running)⟩
  | stop a Q r run sat j =>
    exact ⟨_, .stop a Q r (by simp [h.th, run, thread]) sat j, h.stop true run⟩
  | join a Q r j hit k =>
    have eq := kept (v := v) (fun off => ok (.ent a) Q r rfl off hit)
    exact ⟨_, .join a Q r j (by simp [h.th, hit, thread, eq]) k, (h.stay true).thDel a⟩
  | detach a Q e j empty hit emp =>
    have here : U.th.val a = some (Q, e) := by
      rw [h.th, hit]
      cases e with
      | running => rfl
      | stopped r =>
        change r = SepAlg.emp at emp
        simp [thread, mark, clean, replace, emp, NomSepAlg.supp_emp]
    exact ⟨_, .detach a Q e j empty here emp, (h.stay true).thDel a⟩
  | newlock a Q r prec absent sat j k =>
    exact ⟨_, .newlock a Q r prec (by simp [h.lk, absent]) sat j k,
      h.deposit true (by dsimp only [Holds]; simp [absent])⟩
  | acquire a cl r unheld j hit k add =>
    have eq := kept (v := v) (fun off => ok (.lock a) cl.fml r rfl off hit)
    exact ⟨_, .acquire a cl r unheld j (by simp [h.lk, hit, lock, eq]) k add,
      (h.stay true).lkIns a (cl.fml, .held)⟩
  | release a cl r held j hit sat k add =>
    exact ⟨_, .release a cl r held j (by simp [h.lk, hit, lock]) sat k add,
      h.deposit true (by dsimp only [Holds]; simp [hit])⟩
  | destroy a Q r j hit k =>
    have eq := kept (v := v) (fun off => ok (.lock a) Q r rfl off hit)
    exact ⟨_, .destroy a Q r j (by simp [h.lk, hit, lock, eq]) k, (h.stay true).lkDel a⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem plain {c c' p p' l T'}
    (hit : σ.pool.val t = some (c, p)) (node : NodeOf c l B N c')
    (act : TAct Std.Fml.sem σ.toTbl p l T' p') (h : Edit w v K σ.toTbl U)
    (miss : ¬ (Visit.mk ⟨σ, t, B, N, (σ.withTbl T').setThr t c' p'⟩ K).input w) :
    ∃ V N', Step M Std.Fml.sem (σ.withTbl U) g t B N' (((σ.withTbl T').setThr t c' p').withTbl V) ∧
      D ∪ N' = D ∪ N ∧ Edit w v (writers true K σ.toTbl) T' V := by
  obtain ⟨V, next, same⟩ := action h act (fun i Q r slot off here flex has =>
    miss ⟨_, _, _, _, _, _, i, Q, r, hit, node, act, rfl, slot, off, here, flex, has⟩)
  refine ⟨V, N, ?_, rfl, same⟩
  cases node with
  | join => exact .join hit next
  | detach => exact .detach hit next
  | newlock => exact .newlock hit next
  | acquire => exact .acquire hit next
  | release => exact .release hit next
  | destroy => exact .destroy hit next

private theorem carry {h e v e' v' r y : Heap A} {a : S.Act} {b : S.Ret a.kind}
    (pers : M.PersAct a) (safe : M.step a h ≠ none) (arg : supp a ⊆ D)
    (old : Join h e v) (act : M.ActStep a v B b y) (after : Join r e y)
    (now : Join h e' v') (layout : e'.dom = e.dom)
    (oldKnown : supp v ⊆ D) (known : supp v' ⊆ D) (dis : Disjoint B D) :
    ∃ y', M.ActStep a v' B b y' ∧ Join r e' y' ∧
      D ∪ (supp v' ∪ supp (b, y')) = D ∪ (supp v ∪ supp (b, y)) := by
  have j : Join r e' (r.union e') := ⟨by rw [layout]; exact after.1, rfl⟩
  have he : supp e ⊆ D := by
    rw [Heap.w1 _ _ _ old] at oldKnown
    exact Finset.subset_union_right.trans oldKnown
  have he' : supp e' ⊆ D := by
    rw [Heap.w1 _ _ _ now] at known
    exact Finset.subset_union_right.trans known
  obtain ⟨_, ok, has, sub, fresh⟩ := act
  obtain ⟨O, ok', has'⟩ := pers.move safe old ok has sub (dis.mono_right arg) fresh
    after now j (dis.mono_right he')
  have eq : D ∪ (supp v' ∪ supp (b, r.union e')) = D ∪ (supp v ∪ supp (b, y)) := by
    rw [supp_prod, supp_prod, Heap.w1 _ _ _ after, Heap.w1 _ _ _ j]
    ext x
    simp only [Finset.mem_union]
    grind
  refine ⟨_, ⟨O, ok', has', ?_, dis.mono_right known⟩, j, eq⟩
  intro x hx
  have before : x ∈ D ∪ (supp v ∪ supp (b, y)) := Finset.mem_union_right _ (Finset.mem_union_right _ (sub hx))
  rw [← eq] at before
  have out := Finset.disjoint_left.mp dis hx
  exact ((Finset.mem_union.mp ((Finset.mem_union.mp before).resolve_left out)).resolve_left (fun hv => out (known hv)))

public theorem turn (pers : ∀ a, M.PersAct a) (h : Edit w v K σ.toTbl U)
    {z z'} (fit : FitsAt Std.Fml.sem σ g z) (fit' : FitsAt Std.Fml.sem (σ.withTbl U) g z')
    (layout : SameLayout z z') (bound : Supports (↑D : Set A) σ)
    (oldHeap : supp z.1 ⊆ D) (newHeap : supp z'.1 ⊆ D) (safe : ¬ LFault M Std.Fml.sem D σ)
    (act : Step M Std.Fml.sem σ g t B N τ) (dis : Disjoint B D) (miss : ¬ (Visit.mk ⟨σ, t, B, N, τ⟩ K).input w) :
    ∃ V N', Step M Std.Fml.sem (σ.withTbl U) g t B N' (τ.withTbl V) ∧
      D ∪ N' = D ∪ N ∧ Edit w v (writers true K σ.toTbl) τ.toTbl V := by
  cases act with
  | @base k a κ p e y _ b u r hit rest prod run sub =>
    have nf := not_thrFault_step (fun hf => safe ⟨_, _, _, hit, hf⟩)
    have av : supp (⟨k, a⟩ : S.Act) ⊆ D := by
      rw [ActSig.supp_act]
      exact supports_iff_supp.mp
        (Tree.supports_node_arg (S := thrSigF A (Std.Fml A) S) (k := .inl k) (Cfg.supports_thr bound hit).2.1)
    obtain ⟨_, whole, j⟩ := fit.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hit))
    rw [Cfg.part_thr_of hit, whole.func rest] at j
    have eq := join_func prod j
    subst y
    have hit' : (σ.withTbl U).pool.val t = some (Tree.node ⟨.inl k, a⟩ κ, p) := hit
    obtain ⟨f, rest', j'⟩ := fit'.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hit'))
    rw [Cfg.part_thr_of hit'] at j'
    have same : f.1.dom = e.1.dom := by
      have dom := layout.1
      rw [j'.1.2, j.1.2] at dom
      change p.1.dom ∪ f.1.dom = p.1.dom ∪ e.1.dom at dom
      have h₁ := Finset.disjoint_left.mp j.1.1
      have h₂ := Finset.disjoint_left.mp j'.1.1
      ext x
      constructor
      · intro hx
        have hmem : x ∈ p.1.dom ∪ e.1.dom := dom ▸ Finset.mem_union_right _ hx
        exact (Finset.mem_union.mp hmem).resolve_left (fun hy => h₂ hy hx)
      · intro hx
        have hmem : x ∈ p.1.dom ∪ f.1.dom := dom.symm ▸ Finset.mem_union_right _ hx
        exact (Finset.mem_union.mp hmem).resolve_left (fun hy => h₁ hy hx)
    obtain ⟨_, run', sub', learned⟩ := carry (pers ⟨k, a⟩) nf av prod.1 run sub j'.1 same oldHeap newHeap dis
    exact ⟨U, _, .base hit' rest' j' run' sub', learned, h.stay true⟩
  | fork hit prec ok j ids outs act prod absent =>
    obtain ⟨V, next, same⟩ := action h act (by intro _ _ _ bad; cases bad)
    rw [prod.func fit.prod, ← layout.2] at absent
    exact ⟨V, _, .fork (T' := V) hit prec ok j ids outs next fit'.prod absent, rfl, same⟩
  | stop hit tok run ok =>
    have here := h.th t
    rw [run] at here
    exact ⟨_, _, .stop hit tok here ok, rfl, h.stop true run⟩
  | stopRest hit tok ok absent j =>
    have here := h.th t
    rw [absent] at here
    exact ⟨U, _, .stopRest hit tok ok here j, rfl, h.stay true⟩
  | ret hit => exact ⟨U, _, .ret hit, rfl, h.stay true⟩
  | join hit act => exact plain hit .join act h miss
  | detach hit act => exact plain hit .detach act h miss
  | newlock hit act => exact plain hit .newlock act h miss
  | acquire hit act => exact plain hit .acquire act h miss
  | release hit act => exact plain hit .release act h miss
  | destroy hit act => exact plain hit .destroy act h miss

end SSA.Pool.OfferNI.Proofs
