module

public import Silmaril.SSA.BaseInsertion.Defs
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

theorem entry_type :
    Scoped (Weakening.specs N) (HeapTypicality.effects N) True
      (.lab .tot (boundary N) (entry N) (.arr loc .emp .one)) :=
  .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one)
    (.conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ h => .inl h))

theorem receiver_type :
    Scoped (Weakening.specs N) (HeapTypicality.effects N) True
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
  fun d => (Infinite.nonempty N).elim fun a => reject_label φ a (necessary d).1

end SSA.BaseInsertion.Proofs
