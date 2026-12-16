module

public import Silmaril.SSA.BaseInsertion.Defs
import Silmaril.SSA.BasePreservation.Endpoints.Thms
import Silmaril.Proofs.SSA.BaseInsertion.Trip
import Silmaril.Proofs.SSA.BaseInsertion.Conflict
import Silmaril.Proofs.SSA.BaseInsertion.Necessary

/-!
# Failure of substitution even with a restricted receiver

Tests for the pinned judgment of Neel Krishnaswami's *ssa-v2*, theory §1.6.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Proofs

open Nom Ref SepAlg SSA.Std BaseStructure Weakening

variable {N : Type} [DecidableEq N] [Infinite N]

theorem entry_type {Sg : Specs (model N)} :
    Scoped Sg (HeapTypicality.effects N) True
      (.lab .tot (boundary N) (entry N) (.arr loc .emp .one)) :=
  .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one)
    (.conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ h => .inl h))

theorem receiver_type {Sg : Specs (model N)} :
    Scoped Sg (HeapTypicality.effects N) True
      (.reg .tot (boundary N) (receiver N) .emp Fx.none) := by
  refine .subEffectReg (.inhaleTotal (𝓔 := HeapTypicality.effects N)
    (ε := Fx.one) ?_ (.conseq (.app .stoup .unit (Fx.one_le _)) ?_)) (Fx.le_none _)
  · intro γ w
    obtain ⟨a⟩ := Infinite.nonempty N
    exact ⟨a, emp, .inl rfl, w, join_emp w⟩
  · rintro γ w ⟨p, _, hp, rfl, hj⟩
    rwa [join_func hj (join_emp p)]

/-- The real closed trip can exit on every frame of the empty heap. -/
private theorem trip_exit (w : Heap N) :
    (model N).M.ExitsTo ((trip N).den PUnit.unit) w (Res.mk ∅ ((), w)) := by
  have he := (Weakening.sound (trip_eq (N := N))).2.2 PUnit.unit emp rfl w w (join_comm (join_emp w))
  have hout := (Machine.out_eq_iff.mp he.symm).2 (Machine.not_faults_ret _)
  exact (hout.1 _).mp ⟨∅, (), w, .ret _ _, rfl⟩

private abbrev call (N : Type) [DecidableEq N] [Infinite N] : RTm (model N) [loc] finish .reg :=
  .app (inserted N).wk .unit

private theorem call_test (a : N) (w : Heap N) :
    Barrier (call N) (PUnit.unit, a) ∧ Probe w (call N) (PUnit.unit, a) () := by
  refine ⟨.inr ⟨.z, _, watch_conflict a⟩, .inr ⟨.s .z, _, watch_conflict a⟩, ?_⟩
  intro b
  refine ⟨trivial, (), ?_⟩
  change (model N).M.ExitsTo
    (((((trip N).wk (A := .unit)).wk (A := .unit)).ren (Ren.wk (A := loc)).lift.lift).den (((PUnit.unit, a), ()), b))
    w (Res.mk ∅ ((), w))
  rw [RTm.den_ren, Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk, RTm.den_wk, RTm.den_wk]
  exact trip_exit w

private theorem rejects (a : N) :
    ¬ Accepts (Heap.single a (.num 1)) (boundary N (Γ := [])) PUnit.unit := by
  rintro ⟨_, h | ⟨b, h⟩⟩
  · have he := mem_dom_single a (.num 1)
    rw [h] at he
    exact Finset.notMem_empty a he
  · have e : a = b := Finset.singleton_injective (congrArg Heap.dom h)
    subst b
    have e := congrArg (fun w : Heap N => w.val a) h
    simp [Heap.single, Heap.set] at e

private theorem reject_label (φ : Fx) (a : N) :
    ¬ LabTest (Heap.single a (.num 1)) (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp φ) :=
  fun h => rejects a (h PUnit.unit a rfl (call_test a _))

theorem no_label (m : Mode) (φ : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab m (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp φ)) :=
  fun d => (Infinite.nonempty N).elim fun a => reject_label φ a (necessary d)

theorem no_label_equation (u : RTm (model N) [] finish (.lab (.arr loc))) (φ : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqLab (boundary N) ((entry N).ssubst (inserted N)) u (.arr loc .emp φ)) :=
  fun d => no_label .part .none (BasePreservation.Endpoints.label (S := Weakening.specs N) (fun _ _ _ _ h => h.elim) d).1

private theorem call_exit (a : N) (w : Heap N) :
    (model N).M.ExitsTo ((call N).den (PUnit.unit, a)) w (Res.mk ∅ ((), w)) := by
  let γ : (model N).env [.unit] := (PUnit.unit, ())
  let r : RTm (model N) [.unit, .unit] finish .reg := (trip N).wk.wk
  change (model N).M.ExitsTo (((inserted N).wk (A := loc)).den (PUnit.unit, a) ()) w _
  rw [RTm.den_wk]
  change (model N).M.ExitsTo
    (Tree.bind ((model N).observe .unit (Assn.top.fam γ)) fun b => r.den (γ, b)) w _
  have hx : (model N).M.ExitsTo ((model N).observe .unit (Assn.top.fam γ)) w (Res.mk ∅ ((), w)) :=
    Machine.exitsTo_op_iff.mpr ⟨_, observation γ w, rfl⟩
  have hy : (model N).M.ExitsTo (r.den (γ, ())) w (Res.mk ∅ ((), w)) := by
    unfold r γ
    rw [RTm.den_wk, RTm.den_wk]
    exact trip_exit w
  have he := Machine.ExitsTo.bind (Machine.withGhost_equivariant Std.equivariant)
    (Machine.withGhost_noInvent Std.noInvent Heap.w1) (funSupports_cont r γ id (fun _ _ => rfl))
    hx (Finset.disjoint_empty_left _) hy
  rwa [Res.nu_empty] at he

/-- Acquiring a real cell rules out an invariant around the entire substitution. -/
private theorem region_barrier (a : N) :
    Barrier ((receiver N).ssubst (inserted N)) PUnit.unit := by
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
  have he := Machine.ExitsTo.bind (Machine.withGhost_equivariant Std.equivariant)
    (Machine.withGhost_noInvent Std.noInvent Heap.w1) (funSupports_cont (call N) PUnit.unit id (fun _ _ => rfl))
    hx hb (call_exit a w)
  rw [Res.nu_mk, Finset.union_empty] at he
  left
  rintro ⟨_, ⟨_, hn⟩ | ⟨_, _, _, hu⟩⟩
  · exact hn _ he
  · have e : w = emp := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty (hu _ he)).1
    have ha : a ∈ w.dom := mem_dom_single a (.num 0)
    rw [e] at ha
    exact Finset.notMem_empty a ha

private theorem reject_region (a : N) :
    ¬ RegTest (Heap.single a (.num 1)) (boundary N) ((receiver N).ssubst (inserted N)) .emp :=
  fun h => rejects a (h PUnit.unit rfl (region_barrier a) ⟨a, .inl rfl, call_test a _⟩)

theorem no_region (m : Mode) (ε : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg m (boundary N) ((receiver N).ssubst (inserted N)) .emp ε) :=
  fun d => (Infinite.nonempty N).elim fun a => reject_region a (necessary d)

theorem no_region_equation (s : RTm (model N) [] finish .reg) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg (boundary N) ((receiver N).ssubst (inserted N)) s .emp) :=
  fun d => no_region .part .none (BasePreservation.Endpoints.region (S := Weakening.specs N) (fun _ _ _ _ h => h.elim) d).1

theorem no_weakened (m : Mode) (φ : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab m (boundary N).wk ((inserted N).wk (A := loc)) (.arr .unit (small N) φ)) := by
  intro d
  apply no_label (N := N) m .none
  exact .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.none)
    (.conseq (.app d .unit (Fx.le_none _)) (fun _ _ h => .inl h))

theorem needs_both :
    let j := Judg.lab (𝓔 := HeapTypicality.effects N) .part (boundary N) (inserted N) (boundary N)
    ¬ On (Weakening.specs N) (HeapTypicality.effects N) NoReplace j ∧
      ¬ On (Weakening.specs N) (HeapTypicality.effects N) Standard.NoInv j := by
  constructor
  · intro h
    exact no_label .part .one (ssubst_lab (heapSubst N) (heap_frame N) (heap_then N)
      (heap_represents N) entry_type (Mode.Below.part _) h)
  · intro h
    exact no_label .part .one (Standard.ssubst_lab entry_type (Mode.Below.part _) h)

end SSA.BaseInsertion.Proofs
