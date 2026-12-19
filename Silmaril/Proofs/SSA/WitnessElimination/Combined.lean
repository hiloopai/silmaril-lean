module

public import Silmaril.SSA.WitnessElimination.Combined.Defs
public import Silmaril.SSA.WitnessElimination.Thms
public import Silmaril.SSA.WitnessPackets.Fresh.Thms
import Silmaril.Proofs.SSA.WitnessElimination.Fibers

/-! Combine syntactic specialization and fresh-address proofs without
unrestricted meet. Independent results for Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessElimination.Proofs
open Ref SSA.Std BaseRuleRepair RecordSaturation RecordBasis HeapTypicality HandlerChains WitnessPackets.Fresh
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y Z : sig.Ty}
    {l : sig.LTy} {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P : Assn (model N) (A :: Y :: Γ)}

theorem pending_ex (P : Assn (model N) (A :: Y :: Γ)) (es : List (Tm sig .pure Γ Y)) :
    hidden (pending P es) = remaining P es := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext w
  exact ⟨fun ⟨_, _, g⟩ => g, fun h => let ⟨y, a⟩ := h.1; ⟨y, a, h⟩⟩

theorem combined (T : Specs (model N)) {φ : Fx} {b : SBase}
    {P : Assn (model N) (A :: .base b :: Γ)} (c : Code N A) (es : List (Tm sig .pure Γ (.base b)))
    (h : Enough (pending P es) Z)
    (d : TypedEquation (extended T) (effects N) L.wk t.wk u.wk (.arr A P φ)) :
    TypedEquation (extended T) (effects N) L t u (.arr A (hidden P) φ) := by
  have sub : SubD (.arr A P .none) (.arr A (pending P es) .none) := .arr (fun _ _ p => p.1) (Fx.le_refl _)
  have a : TypedEquation (extended T) (effects N) L.wk t.wk u.wk (.arr A P .none) :=
    ⟨d.left, d.right, d.equation.effEqLab rfl rfl⟩
  have f := withTable (φ := .none) T c h ⟨a.left.subLab sub, a.right.subLab sub, a.equation.subEq sub⟩
  rw [pending_ex] at f
  have eq := (remaining_iff (BaseStructure.heapSubst N) a es).mpr f.equation
  exact ⟨Der.exLab d.left, Der.exLab d.right, eq.effEqLab rfl rfl⟩

theorem ex_entries (T : Specs (model N)) {b : SBase} {k : sig.LTy}
    {r s : RTm (model N) Γ l (.lab k)} {B : LTyR (model N) (.base b :: Γ) k} (h : Entries B)
    (d : TypedEquation (extended T) (effects N) L.wk r.wk s.wk B) :
    TypedEquation (extended T) (effects N) L r s B.ex := by
  have a := Der.exLab d.left
  have f := Der.exLab d.right
  rw [forget_ex] at a f
  refine ⟨a, f, ?_⟩
  induction B with
  | top => exact (Der.topEta a .top).transLab (Der.topEta f .top).symmLab
  | prod X U ih ik =>
    apply BaseRecordEquality.record_ext a f
    · exact ih h.1 ⟨d.left.fst, d.right.fst, d.equation.congFst⟩ a.fst f.fst
    · exact ik h.2 ⟨d.left.snd, d.right.snd, d.equation.congSnd⟩ a.snd f.snd
  | arr A P φ =>
    rcases h with ⟨g, q⟩ | ⟨es, empty | ⟨⟨c⟩, _, ok⟩⟩
    · exact (WitnessViews.exactKey T g q d).equation
    · exact (WitnessElimination.ex (BaseStructure.heapSubst N) d ⟨es, empty⟩).equation
    · exact (combined T c es ok d).equation

-- In the empty table the witness need not have a base sort. In
-- particular the test applies to the three-sort diagonal.
theorem large_exceptions (c : Code N A) (out : Outside P) (d : EqAt L.wk t.wk u.wk P)
    (bad : ¬ EqAt L t u (hidden P)) (es : List (Tm sig .pure Γ Y)) (n : ℕ) :
    ∃ γ x w, w ∈ (remaining P es).sat (γ, x) ∧ n < (exceptions P γ x w).card := by
  classical
  by_contra no
  apply bad
  apply (remaining_iff (BaseStructure.heapSubst N) (typed d) es).mpr
  rw [← pending_ex]
  have sub : SubD (.arr A P .none) (.arr A (pending P es) .none) := .arr (fun _ _ p => p.1) (Fx.le_refl _)
  refine of_bound c ?_ n ?_ (d.subEq sub)
  · rintro γ x w ⟨y, a, r⟩
    obtain ⟨z, b, e⟩ := out γ x w ⟨y, a⟩
    exact ⟨z, ⟨b, r⟩, e⟩
  · rintro γ x w ⟨_, _, r⟩
    apply le_trans (Finset.card_le_card ?_) (Nat.le_of_not_gt (fun h => no ⟨γ, x, w, r, h⟩))
    intro k m
    obtain ⟨o, f⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨o, fun ⟨y, h, a⟩ => f ⟨y, h, a, r⟩⟩

end SSA.WitnessElimination.Proofs
