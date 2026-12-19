module

public import Silmaril.SSA.FeedbackMeet.Cells.Defs
public import Silmaril.SSA.FeedbackMeet.Thms
public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.Proofs.SSA.FeedbackMeet.Cells.Cover
import Silmaril.Proofs.SSA.FeedbackMeet.Cells.Effects
import Silmaril.Proofs.SSA.FeedbackMeet.Cells.Reach
import Silmaril.Proofs.SSA.FeedbackMeet.Cells.Square
import Silmaril.Proofs.SSA.FeedbackMeet.Cells.Types
import Silmaril.SSA.HandlerChains.Thms

/-! # Two valid simulations with no joint effect test

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Cells

open Ref SSA.Std HeapTypicality RecordBasis.Example ReturningRecords.Scheduler
local notation "I" => model ℕ
local notation "D" => Der (specs ℕ) (effects ℕ)
open BaseRuleRepair RuleCorrespondence SepAlg

/-- The address argument need not name the owned cell. -/
theorem sample (x p n : ℕ) : Heap.single p (.num n) ∈ (admits n).sat ((), x) :=
  ⟨_, emp, ⟨p, rfl⟩, trivial, join_emp _⟩

/-- The mediator is deterministic. -/
theorem grades₀ : Grades (specs ℕ) (effects ℕ) exits body body mediator first first
    .nbOnly .nbOnly .detNb :=
  Proofs.grades₀

/-- The first round is deterministic and the second is nonblocking. -/
theorem grades₁ : Grades (specs ℕ) (effects ℕ) exits body body mediator second second
    .detNb .detNb .nbOnly :=
  Proofs.grades₁

/-- The two open compositions are derivably equal on the union. -/
theorem square : D (.eqLab ((exits.set .none).prod (bank .top .top .top))
    (via body mediator) (.slet body mediator) both) :=
  Proofs.square

/-- The original simulation rules prove both premise equations. -/
theorem sides : D (.eqLab exits loop shifted first) ∧ D (.eqLab exits loop shifted second) :=
  ⟨(grades₀.simulate .stoup (.left _ _) square).equation,
   (grades₁.simulate .stoup (.right _ _) square).equation⟩

/-- One allocation makes a left-hand comparison available on the disputed entry. -/
theorem reached : Reach (specs ℕ) (effects ℕ) exits body both first second both :=
  Proofs.reached

/-- Binary meet with incompatible simulation guarantees. -/
theorem joined : TypedEquation (specs ℕ) (effects ℕ) exits loop shifted both :=
  Proofs.joined

/-- This derivation also applies with the typed heap equations. -/
theorem with_heap : Der (baseSpecs ℕ) (effects ℕ) (.eqLab exits loop shifted both) :=
  HandlerChains.extend (baseSpecs ℕ) joined.equation

/-- Framing both input domains leaves a conflict. -/
theorem no_cover : ¬ BaseRecordEquality.Covered first second :=
  Proofs.no_cover

/-- No deterministic grade on this round at the union, at any exits or mode. -/
theorem round_nondet {m : Mode} {K : LTyR I [] (.prod Port State)} {φ : Fx}
    (d : ValidLab m K body (both.set φ)) : ¬ φ.det :=
  Proofs.round_nondet d

/-- The same semantic obstruction at a different bit entry of the mediator. -/
theorem map_nondet {m : Mode} {K : LTyR I [] State} {φ : Fx}
    (d : ValidLab m K mediator (both.set φ)) : ¬ φ.det :=
  Proofs.map_nondet d

/-- Changing the grades or the other invariant cannot satisfy the original
simulation test for these particular programs on the union. -/
theorem no_joint (K : LTyR I [] Port) (X : LTyR I [] State) (a b c : Fx) :
    ¬ Grades (baseSpecs ℕ) (effects ℕ) K body body mediator both X a b c :=
  Proofs.no_joint K X a b c

end SSA.FeedbackMeet.Cells
