module

public import Silmaril.Machine.CallingConvention.Hoare.Contracts
public import Silmaril.Machine.CallingConvention.Hoare.Functions
import Silmaril.Proofs.Machine.CallingConvention.Hoare.Snapshot

/-!
# Typed function contracts for the integer machine calling convention

Use `boundary` to register a convention for a fragment evaluator. The
caller snapshot fixes the entry, so these rules only evaluate each
call once. See `docs/ssa/functions.md`.
-/

public section

namespace Silmaril.Machine.CallingConvention.Hoare

open Silmaril.Logic.Hoare
open Typed
open Silmaril.Proofs.Machine.CallingConvention.Hoare (snapshot_iff)

universe u
variable {F P : Program} [Fragment.Algebra P] {K : Sort _} {abi : K}
  {S E : Type u} {R W B : Type*}
  (A : Function.Algebra F P abi)
  (eval : ∀ {i o}, P.Code i o → S → Fragment.Behavior (S ⊕ E))
  (cc : CallingConvention R) (v : View S R W B) (p : Policy S R E)
  {i : F.Input} {o : F.Output} (pre : Set (Input cc S W))
  (f : F.Code i o) (post : Input cc S W → Result cc W B ⊕ E → Prop)

theorem partial_iff :
    PartialCorrectness (boundary A eval cc v p).logic pre f post ↔
      ∀ g ∈ pre, Entry cc v p g g.before ∧
        (eval (Function.realize A f) g.before).liberal (checkExit cc v p g.before (post g)) :=
  forall₂_congr fun g _ => snapshot_iff cc v p (eval (Function.realize A f)) False True g (post g)

theorem total_iff :
    TotalCorrectness (boundary A eval cc v p).logic pre f post ↔
      ∀ g ∈ pre, Entry cc v p g g.before ∧
        (eval (Function.realize A f) g.before).total (checkExit cc v p g.before (post g)) :=
  (Function.total_iff _).trans (forall₂_congr fun g _ =>
    (and_congr_right' (Fragment.Interpretation.total_iff _ _ _ _)).trans
      (snapshot_iff cc v p (eval (Function.realize A f)) False False g (post g)))

theorem mem_wlp (g : Input cc S W) :
    g ∈ (show Set (Input cc S W) from wlp (boundary A eval cc v p).logic f post) ↔
      Entry cc v p g g.before ∧
        (eval (Function.realize A f) g.before).liberal (checkExit cc v p g.before (post g)) := by
  have h := partial_iff A eval cc v p {g} f post
  rw [partial_iff_le_wlp] at h
  exact Set.singleton_subset_iff.symm.trans (h.trans (by simp))

theorem mem_wp (g : Input cc S W) :
    g ∈ (show Set (Input cc S W) from wp (boundary A eval cc v p).logic f post) ↔
      Entry cc v p g g.before ∧
        (eval (Function.realize A f) g.before).total (checkExit cc v p g.before (post g)) := by
  have h := total_iff A eval cc v p {g} f post
  rw [total_iff_le_wp] at h
  exact Set.singleton_subset_iff.symm.trans (h.trans (by simp))

end Silmaril.Machine.CallingConvention.Hoare
