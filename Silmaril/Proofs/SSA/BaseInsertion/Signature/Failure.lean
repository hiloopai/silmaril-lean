module

public import Silmaril.SSA.BaseInsertion.Signature.ActionRules
public import Silmaril.SSA.BaseInsertion.Signature.Total
public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Redirect
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Watch
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Machine
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Conflict
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Necessary
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Return
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Retained

/-!
# Failure of substitution even with a restricted receiver

Tests for the pinned judgment of Neel Krishnaswami's *ssa-v2*, theory §1.6.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref SepAlg BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N]

theorem entry_type {Sg : Specs (model N)} :
    Scoped Sg (effects N) True
      (.lab .tot (boundary N) (entry N) (.arr loc .emp .one)) :=
  .lam (𝓔 := effects N) (ε := Fx.one)
    (.conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ h => .inl h))

theorem receiver_type {Sg : Specs (model N)} :
    Scoped Sg (effects N) True
      (.reg .tot (boundary N) (receiver N) .emp Fx.none) := by
  refine .subEffectReg (.inhaleTotal (𝓔 := effects N)
    (ε := Fx.one) ?_ (.conseq (.app .stoup .unit (Fx.one_le _)) ?_)) (Fx.le_none _)
  · intro γ w
    obtain ⟨a⟩ := Infinite.nonempty N
    exact ⟨a, emp, .inl rfl, w, join_emp w⟩
  · rintro γ w ⟨p, _, hp, rfl, hj⟩
    rwa [join_func hj (join_emp p)]

private theorem rejects (a : N) :
    ¬ Accepts (Heap.single a (.num 1)) (boundary N (Γ := [])) PUnit.unit := by
  rintro ⟨_, h | ⟨b, h⟩⟩
  · have he := Std.mem_dom_single a (.num 1)
    rw [h] at he
    exact Finset.notMem_empty a he
  · have e : a = b := Finset.singleton_injective (congrArg Heap.dom h)
    subst b
    have e := congrArg (fun w : Heap N => w.val a) h
    simp [Heap.single, Heap.set] at e

/-- The closed body agrees with an immediate return. After a location
binder and redirection, some heap witnesses failure of read-only behavior. -/
structure Obstruction (q : RTm (model N) [] finish .reg) : Prop where
  eqStop : Der (specs N) (effects N)
    (.eqReg (.arr .unit .top .one) q (.app .stoup .unit) .emp)
  conflict : ∀ a : N, ∃ w, ¬ (model N).M.RoOut
    ((redirect .z ((watch N q).wk (A := loc))).den (PUnit.unit, a) ()) w

theorem blocking : Obstruction (trip N) :=
  ⟨trip_eq, fun a => ⟨_, watch_conflict a⟩⟩

theorem retaining : Obstruction (Total.trip N) :=
  ⟨Total.Proofs.trip_eq, fun a => ⟨_, Total.Proofs.watch_conflict a⟩⟩

namespace Obstruction

private abbrev call (q : RTm (model N) [] finish .reg) : RTm (model N) [loc] finish .reg :=
  .app (watch N q).wk .unit

variable {q : RTm (model N) [] finish .reg} (o : Obstruction q)
include o

/-- The real closed trip can exit on every frame of the empty heap. -/
private theorem trip_exit (w : Heap N) :
    (model N).M.ExitsTo (q.den PUnit.unit) w (Res.mk ∅ ((), w)) := by
  have he := (sound o.eqStop).2.2 PUnit.unit emp rfl w w (join_comm (join_emp w))
  have hout := (Machine.out_eq_iff.mp he.symm).2 (Machine.not_faults_ret _)
  exact (hout.1 _).mp ⟨∅, (), w, .ret _ _, rfl⟩

private theorem call_test (a : N) (w : Heap N) :
    Barrier True (call q) (PUnit.unit, a) ∧ Probe True w (call q) (PUnit.unit, a) () := by
  obtain ⟨f, hf⟩ := o.conflict a
  refine ⟨fun _ => .inr ⟨.z, f, hf⟩, fun _ => .inr ⟨.s .z, f, hf⟩, ?_⟩
  intro b
  refine ⟨trivial, (), ?_⟩
  change (model N).M.ExitsTo
    ((((q.wk (A := .unit)).wk (A := .unit)).ren (Ren.wk (A := loc)).lift.lift).den (((PUnit.unit, a), ()), b))
    w (Res.mk ∅ ((), w))
  rw [RTm.den_ren, Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk, RTm.den_wk, RTm.den_wk]
  exact trip_exit o w

private theorem reject_label (φ : Fx) (a : N) :
    ¬ LabTest True (Heap.single a (.num 1)) (boundary N) ((entry N).ssubst (watch N q)) (.arr loc .emp φ) :=
  fun h => rejects a (h PUnit.unit a rfl (call_test o a _))

theorem no_label (m : Mode) (φ : Fx) :
    ¬ WithActions
      (.lab m (boundary N) ((entry N).ssubst (watch N q)) (.arr loc .emp φ)) :=
  fun d => (Infinite.nonempty N).elim fun a => reject_label o φ a (necessary d)

theorem no_label_equation (u : RTm (model N) [] finish (.lab (.arr loc))) (φ : Fx) :
    ¬ WithActions
      (.eqLab (boundary N) ((entry N).ssubst (watch N q)) u (.arr loc .emp φ)) :=
  fun d => (Infinite.nonempty N).elim fun a => reject_label o φ a (necessary d).1

private theorem call_exit (a : N) (w : Heap N) :
    (model N).M.ExitsTo ((call q).den (PUnit.unit, a)) w (Res.mk ∅ ((), w)) := by
  let γ : (model N).env [.unit] := (PUnit.unit, ())
  let r : RTm (model N) [.unit, .unit] finish .reg := q.wk.wk
  change (model N).M.ExitsTo (((watch N q).wk (A := loc)).den (PUnit.unit, a) ()) w _
  rw [RTm.den_wk]
  change (model N).M.ExitsTo
    (Tree.bind ((model N).observe .unit (Assn.top.fam γ)) fun b => r.den (γ, b)) w _
  have hx : (model N).M.ExitsTo ((model N).observe .unit (Assn.top.fam γ)) w (Res.mk ∅ ((), w)) :=
    Machine.exitsTo_op_iff.mpr ⟨_, observation γ w, rfl⟩
  have hy : (model N).M.ExitsTo (r.den (γ, ())) w (Res.mk ∅ ((), w)) := by
    unfold r γ
    rw [RTm.den_wk, RTm.den_wk]
    exact trip_exit o w
  have he := Machine.ExitsTo.bind (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) (funSupports_cont r γ id (fun _ _ => rfl))
    hx (Finset.disjoint_empty_left _) hy
  rwa [Res.nu_empty] at he

/-- Acquiring a real cell rules out an invariant around the entire substitution. -/
private theorem region_barrier (a : N) :
    Barrier True ((receiver N).ssubst (watch N q)) PUnit.unit := by
  let w := Heap.single a (.num 0)
  let Q := (small N (Γ := [loc])).fam PUnit.unit
  let B := supp (𝔸 := N) (a, w) \ supp Q
  have hx : (model N).M.ExitsTo ((model N).inhale loc Q) emp (Res.mk B (a, w)) := by
    refine Machine.exitsTo_op_iff.mpr ⟨inhaleSet Q emp, rfl, a, w, w, .inr ⟨a, rfl⟩,
      join_comm (join_emp _), ?_, rfl⟩
    rw [NomSepAlg.supp_emp]
    exact Finset.disjoint_empty_right _
  have hb : Disjoint B (supp (𝔸 := N) (PUnit.unit : (model N).env [])) := by
    rw [empty_support]
    exact Finset.disjoint_empty_right _
  have he := Machine.ExitsTo.bind (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) (funSupports_cont (call q) PUnit.unit id (fun _ _ => rfl))
    hx hb (call_exit o a w)
  rw [Res.nu_mk, Finset.union_empty] at he
  intro _
  left
  rintro ⟨_, ⟨_, hn⟩ | ⟨_, _, _, hu⟩⟩
  · exact hn _ he
  · have e : w = emp := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty (hu _ he)).1
    have ha : a ∈ w.dom := Std.mem_dom_single a (.num 0)
    rw [e] at ha
    exact Finset.notMem_empty a ha

private theorem reject_region (a : N) :
    ¬ RegTest True (Heap.single a (.num 1)) (boundary N) ((receiver N).ssubst (watch N q)) .emp :=
  fun h => rejects a (h PUnit.unit rfl (region_barrier o a) ⟨a, .inl rfl, call_test o a _⟩)

theorem no_region (m : Mode) (ε : Fx) :
    ¬ WithActions
      (.reg m (boundary N) ((receiver N).ssubst (watch N q)) .emp ε) :=
  fun d => (Infinite.nonempty N).elim fun a => reject_region o a (necessary d)

theorem no_region_equation (s : RTm (model N) [] finish .reg) :
    ¬ WithActions
      (.eqReg (boundary N) ((receiver N).ssubst (watch N q)) s .emp) :=
  fun d => (Infinite.nonempty N).elim fun a => reject_region o a (necessary d).1

theorem no_weakened (m : Mode) (φ : Fx) :
    ¬ WithActions
      (.lab m (boundary N).wk ((watch N q).wk (A := loc)) (.arr .unit (small N) φ)) :=
  fun d => (Infinite.nonempty N).elim fun a =>
    rejects a ((necessary d) (PUnit.unit, a) () (.inl rfl) (call_test o a _).2)

theorem needs_both (m : Mode) :
    let j := Judg.lab (𝓔 := effects N) m (boundary N) (watch N q) (boundary N)
    ¬ On (specs N) (effects N) NoReplace j ∧ ¬ On (specs N) (effects N) (· ≠ .roInv) j := by
  constructor
  · intro d
    have h := weaken (effectSubst N) (R := NoReplace) (by unfold NoReplace; decide)
      (fun _ => by unfold NoReplace; decide) (fun h => h rfl) d loc
    exact no_weakened o m .one (ofHeap (ofDer (toDer h)))
  · intro d
    obtain ⟨a⟩ := Infinite.nonempty N
    apply rejects a (necessary_noInv d PUnit.unit () (.inl rfl) ?_)
    refine ⟨False.elim, fun b => ⟨trivial, (), ?_⟩⟩
    rw [RTm.den_wk, RTm.den_wk]
    exact trip_exit o _

end Obstruction
end SSA.BaseInsertion.Signature.Proofs
