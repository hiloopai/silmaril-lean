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

end SSA.MixedWholeCAS.Proofs
