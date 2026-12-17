module

public import Silmaril.SSA.MixedWholeCAS.Defs

public section

namespace SSA.MixedWholeCAS.Proofs

open Nom SepAlg RAV RAV.Atomic AtomicVisibility
open Silmaril.SSA.MixedSafety Silmaril.SSA.MixedSCBounds
open scoped ProdAlg

variable {A F L I X : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A L]
  {sem : RSem A (CMem A F) L} {app : F → Val A → L}

theorem restricts : Mixed.Restricts sem app (clauses sem app) := by
  constructor
  · rintro (k | (_ | _ | _ | _)) e <;> first | exact e | cases e
  · rintro (k | (_ | _ | _ | _)) C e <;> cases e
    all_goals
      refine ⟨_, rfl, fun _ _ _ _ _ h => ?_⟩
      first | exact h | exact h.2

variable [Nominal A X] {El : I → Type} [∀ i, Nominal A (El i)]
  {Q : RPostQ A (CMem A F) L X} {Sp : RPostS A (CMem A F) L}
  {g p z : APart A F L} {w : Accounting.Assignment A F L X (signature A F El)}
  {r : Mixed.Restricts sem app (clauses sem app)} {D : Finset A} {V : RA.View A}
  {c : Tree (thrSigF A L (signature A F El)).R X}

theorem initial [Nonempty L] (hs : Safe sem app El Q Sp D V c p) (j : Join p g z)
    (cells : z.1.2 = FMap.empty) (handles : z.2.1 = FMap.empty)
    (locks : z.2.2.1 = FMap.empty) (names : supp (𝔸 := A) z ⊆ D) :
    ∃ u : Accounting.Assignment A F L X (signature A F El), Mixed.Fits r Q Sp g u ∧
      u.cfg = (St.init (Tree.forget c), Views.init V) ∧ u.mem = z.1.1 := by
  let f : A → L := fun _ => Classical.arbitrary L
  refine ⟨⟨_, _, D, ⟨fun _ => c, fun _ => p, f, f, fun _ => emp, emp⟩, z, ⟨∅, fun _ => emp⟩⟩,
    ⟨Good.init f f hs (atInv_emp cells) (join_comm (join_emp g)) j handles locks names,
      ⟨BigJoin.empty, fun l hl => (Finset.notMem_empty l hl).elim, ?_⟩, ?_⟩, rfl, rfl⟩
  · intro a _
    change z.1.2.val a = none
    rw [cells, FMap.val_empty]
  · exact fun l _ h => (Finset.notMem_empty l h.1).elim

variable {i : Thr A} {v : A × Val A × Val A}
  {κ : Val A ⊕ PUnit → Tree (thrSig A (signature A F El)).R X}

private theorem visible (fit : Mixed.Fits r Q Sp g w)
    (node : w.cfg.1.tree i = some (Tree.node ⟨.inl (.inl (.inr .cas)), v⟩ κ)) :
    ∃ h, w.mem.val v.1 = some ⟨h⟩ ∧ Visible v.1 h (w.cfg.2.view i) := by
  obtain ⟨ok, valid, cov⟩ := fit
  obtain ⟨hi, a, d, eq, arg, _⟩ := ok.node node
  change a = v at arg
  subst a
  have hc := (ok.safe i hi).unfold.extra (.inl (.inr .cas)) v d (liftClause El _ (cas sem app)) eq rfl
  obtain ⟨f, t, sub⟩ := hc.1
  obtain ⟨h, e, _, _, seen⟩ := visible_of_parts ok.prod valid cov hi (acell_full_sub sub)
  exact ⟨h, ok.mem ▸ e, seen⟩

variable (hQ : ∀ s t, s ⊆ t → Q s ⊆ Q t) (hSp : ∀ s t, s ⊆ t → Sp s ⊆ Sp t)
  {d : St A (signature A F El) X × Views A} {n : Mem A}

include hQ hSp

theorem reaches_visible (fit : Mixed.Fits r Q Sp g w)
    (path : RPoolReaches (pool A F El) w.cfg w.mem d n)
    (node : d.1.tree i = some (Tree.node ⟨.inl (.inl (.inr .cas)), v⟩ κ)) :
    ∃ h, n.val v.1 = some ⟨h⟩ ∧ Visible v.1 h (d.2.view i) := by
  obtain ⟨π, B, u, run, ec, em⟩ := Mixed.reaches hQ hSp fit path
  have hn := St.tree_smul_node node π
  have eσ : u.cfg.1 = π • d.1 := congrArg Prod.fst ec
  rw [← eσ] at hn
  obtain ⟨hist, e, vis⟩ := visible (Mixed.chain run fit) hn
  have ev : u.cfg.2.view (π • i) = π • d.2.view i := by
    rw [show u.cfg.2 = π • d.2 from congrArg Prod.snd ec, Views.smul_view]
  change u.mem.val (π v.1) = some ⟨hist⟩ at e
  change Visible (π v.1) hist (u.cfg.2.view (π • i)) at vis
  rw [em, FMap.smul_val, FinPerm.inv_apply_self] at e
  cases h : n.val v.1 with
  | none => rw [h] at e; cases e
  | some cell =>
    rw [h] at e
    have eh : π • cell.val = hist := congrArg Excl.val (Option.some.inj e)
    rw [← eh, ev] at vis
    refine ⟨cell.val, rfl, fun t b hb => ?_⟩
    have msg : (π • cell.val).msg t = some (π • b) := by rw [Hist.smul_msg, hb]; rfl
    obtain ⟨ts, le⟩ := vis _ _ msg
    rw [RA.View.smul_ts_apply] at ts
    refine ⟨ts, fun a => ?_⟩
    have lt : (π • b.2).ts (π a) ≤ (π • d.2.view i).ts (π a) := le (π a)
    simpa only [RA.View.smul_ts_apply] using lt

theorem agreement (fit : Mixed.Fits r Q Sp g w) : Matches w.cfg w.mem := by
  rintro d n path i (k | (_ | _ | _ | _)) a κ hn <;> try exact trivial
  obtain ⟨h, hm, vis⟩ := reaches_visible hQ hSp fit path hn
  intro h' e
  cases Option.some.inj (e.symm.trans hm)
  exact lastMismatch_of_seen _ vis.last.1

section Histories

variable {k : (Atomic.asig A).Kind} {a : (Atomic.asig A).Arg k}
  {f : (Atomic.asig A).Ret k → Tree (thrSig A (signature A F El)).R X} {l : A}

omit hQ hSp in
private theorem registered (fit : Mixed.Fits r Q Sp g w)
    (node : w.cfg.1.tree i = some (Tree.node ⟨.inl (.inl k), a⟩ f))
    (addr : historyAddr k a = some l) : ∃ h, w.mem.val l = some ⟨h⟩ ∧ h.Chain := by
  obtain ⟨ok, _, _⟩ := fit
  obtain ⟨hi, b, next, eq, arg, _⟩ := ok.node node
  change b = a at arg
  subst b
  have sub : ∃ c, Sub (acell L l c) (w.data.pt i) := by
    have safe := (ok.safe i hi).unfold
    rcases k with (k | k)
    · cases addr
    cases k with
    | allocAt => cases addr
    | cas =>
      cases addr
      obtain ⟨q, t, j⟩ := (safe.extra (.inl (.inr .cas)) a next (liftClause El _ (cas sem app)) eq rfl).1
      exact ⟨_, j⟩
    | xchg =>
      cases addr
      obtain ⟨c, p, j, _⟩ := safe.extra (.inl (.inr .xchg)) a next (liftClause El _ (xchgCl sem app)) eq rfl
      exact ⟨c, p, j⟩
    | unshare =>
      cases addr
      obtain ⟨q, t, p, j, _⟩ := safe.extra (.inl (.inr .unshare)) l next (liftClause El _ (unshareCl sem app)) eq rfl
      exact ⟨_, p, j⟩
  obtain ⟨_, j⟩ := sub
  obtain ⟨_, rest, jt⟩ := ok.prod.take (thr_mem_wslots.2 hi)
  obtain ⟨_, _, jx⟩ := rest.take (i := WSlot.ext) (by simp)
  obtain ⟨_, _, h, _, _, _, _, _, _, _, _, _, good, _, _, e, _⟩ := AtInv.at ok.ext jx jt j
  exact ⟨h, ok.mem ▸ e, good.chain⟩

theorem reaches_chain (fit : Mixed.Fits r Q Sp g w)
    (path : RPoolReaches (pool A F El) w.cfg w.mem d n)
    (node : d.1.tree i = some (Tree.node ⟨.inl (.inl k), a⟩ f))
    (addr : historyAddr k a = some l) : ∃ h, n.val l = some ⟨h⟩ ∧ h.Chain := by
  obtain ⟨π, B, u, run, ec, em⟩ := Mixed.reaches hQ hSp fit path
  have hn := St.tree_smul_node node π
  have eσ : u.cfg.1 = π • d.1 := congrArg Prod.fst ec
  rw [← eσ] at hn
  have ha : historyAddr k (π • a) = some (π l) := by
    rcases k with (k | (_ | _ | _ | _)) <;> cases addr <;> rfl
  obtain ⟨hist, e, hc⟩ := registered (Mixed.chain run fit) hn ha
  rw [em, FMap.smul_val, FinPerm.inv_apply_self] at e
  cases h : n.val l with
  | none => rw [h] at e; cases e
  | some cell =>
    rw [h] at e
    have eh : π • cell.val = hist := congrArg Excl.val (Option.some.inj e)
    rw [← eh, Hist.Chain, Hist.firstTs_smul, Hist.lastTs_smul] at hc
    exact ⟨cell.val, rfl, fun t lo hi none => hc t lo hi (by rw [Hist.smul_msg, none]; rfl)⟩

end Histories

theorem projection (fit : Mixed.Fits r Q Sp g w) :
    Projection (pool A F El) (sc A F El) erase (RPoolReaches (pool A F El) w.cfg w.mem) := by
  constructor
  intro d n B e m path hs
  refine ⟨project_step hs (supp_map_subset erase erase_smul n) ?_, path.trans (.step hs (.refl ..))⟩
  intro i k a f b U node ha
  cases k with
  | inl k =>
    refine strong_project_at k a ?_ (agreement hQ hSp fit d n path i k a f node) ha
    intro l h addr mem
    obtain ⟨hist, e, ch⟩ := reaches_chain hQ hSp fit path node addr
    cases Option.some.inj (e.symm.trans mem)
    exact ch
  | inr obs =>
    obtain ⟨hB, _, eq, hp⟩ := (ghost_step El _ _ _ state_w1).mp ha
    exact (observing_step ..).mpr ⟨hB, congrArg erase eq, hp⟩

theorem exact_of_world (fit : Mixed.Fits r Q Sp g w) : Exact w.cfg w.mem := by
  have hn := Good.not_faults (pool_equivariant El) Atomic.cmem_w1 hQ hSp fit.1
  have up := projection hQ hSp fit
  have low := sc_below (𝔸 := A) F El
  have he := sc_equivariant (𝔸 := A) F El
  exact ⟨hn, low.not_faults he hn, agreement hQ hSp fit, out_eq_of_projection up (.refl ..) hn,
    up.deadlocks (pool_not_blocked F El) (.refl ..), low.deadlocks he (sc_not_blocked F El) hn⟩

end SSA.MixedWholeCAS.Proofs
