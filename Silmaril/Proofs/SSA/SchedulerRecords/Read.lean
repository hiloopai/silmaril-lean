module

public import Silmaril.SSA.SchedulerRecords.History.Defs
public import Silmaril.SSA.SchedulerRecords.Observable.Thms
import Silmaril.SSA.RuleCorrespondence.Derived
import Silmaril.SSA.HandlerChains.Thms
import Silmaril.Proofs.SSA.SchedulerRecords.Types

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.History.Proofs
open Ref SSA.Std ReturningRecords.Scheduler Nom
open ReturningRecords.Example (Loc K)
open Silmaril.SSA.AssertionCompleteness (realize)
variable {Γ : Ctx sig}
local notation "I" => model ℕ

open RuleCorrespondence BasePreservation.Escape SepAlg
local notation "H" => Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)
variable (n : ℕ) (F : Assn (model ℕ) (Loc :: Γ))

private theorem ret (b c : Bool) (v : Tm sig .pure Γ V) (P : Assn I Γ) :
    Proven (.reg .tot exits (realize I (emit b c v)) P Fx.none) :=
  .conseq (.app .stoup (.pair (bit b) (.pair (bit c) v)) (Fx.le_none _)) (fun _ _ _ => trivial)

private theorem get (b c : Bool) :
    Proven (.reg .tot exits (.op .read (.var .z) (realize I (emit b c (.var .z)))) (input n F) Fx.none) := by
  have op := Der.op (Sg := specs ℕ) (𝓔 := HeapTypicality.effects ℕ) (f := .read)
    (F := F) (L := exits) (ε := Fx.none) (.var .z) (number n) (ret b c (.var .z) _)
  exact op.subEffectReg (Fx.le_none _)

private theorem reduce (b c : Bool) :
    H (.eqReg exits (.op .read (.var .z) (realize I (emit b c (.var .z))))
      (realize I (emit b c (number n))) (input n F)) := by
  have rule := HeapRule.read (P := input n F) (.var .z) (number n) (realize I (emit b c (.var .z)))
    (fun _ _ ⟨w, q, hw, _, j⟩ => ⟨w, q, hw, trivial, j⟩)
  have sub : (realize I (emit b c (.var .z)) : RTm I (V :: Loc :: Γ) Out .reg).subst₁ (number n) =
      realize I (emit b c (number n)) := by
    cases b <;> cases c <;> dsimp [realize, emit, RTm.subst₁, RTm.subst, Tm.subst, bit, Subst.cons] <;> simp
  rw [sub] at rule
  exact derive rule (HandlerChains.extend (baseSpecs ℕ) (get n F b c))
    (HandlerChains.extend (baseSpecs ℕ) (ret b c (number n) (input n F)))

theorem leaf_type (r b c : Bool) :
    Proven (.lab .tot exits (realize I (leaf r b c)) (.arr Loc (input n F) .none)) := by
  unfold leaf
  split
  · exact .lam (L := exits (Γ := Γ)) (get n F b c)
  · exact .lam (L := exits (Γ := Γ)) (ret b c (number 0) (input n F))

theorem all_typed (r : Bool) : Proven (.lab .tot exits (term r) (.arr Loc (input n F) .none)) :=
  typed (M := .arr Loc (input n F) .none)
    (fun b => typed (M := .arr Loc (input n F) .none) (fun c => leaf_type n F r b c))

theorem packet (r b c : Bool) :
    H (.eqLab exits (realize I (leaf r b c))
      (realize I (.lam (emit b c (number (if r && !b && c then n else 0))))) (.arr Loc (input n F) .none)) := by
  unfold leaf
  split
  · exact .congLam (reduce n F b c)
  · have d := (leaf_type n F false b c).forgetLab.reflLab
    exact HandlerChains.extend (baseSpecs ℕ) d

private theorem put {p q : Bool → Lbl sig Γ Out K} {M : LTyR I Γ K}
    (h : ∀ b, H (.eqLab exits (realize I (p b)) (realize I (q b)) M)) :
    H (.eqLab exits (realize I (scheduled p)) (realize I (scheduled q)) M) :=
  ((Der.congPair (h false) (h true)).congSletLab
    (HandlerChains.extend (baseSpecs ℕ) (SchedulerRecords.Proofs.routing M).reflLab)).effEqLab rfl (LTyR.set_set ..)

theorem side (φ : Fx) :
    H (.eqLab exits (term true) (term false) (.arr Loc (input 0 F) φ)) := by
  refine (put (M := .arr Loc (input 0 F) .none) (p := second true) (q := second false)
    (fun b => put (p := leaf true b) (q := leaf false b) ?_)).effEqLab rfl rfl
  intro c
  have p := packet 0 F true b c
  have q := packet 0 F false b c
  simp only [ite_self] at p q
  exact p.transLab q.symmLab

end SSA.SchedulerRecords.History.Proofs
