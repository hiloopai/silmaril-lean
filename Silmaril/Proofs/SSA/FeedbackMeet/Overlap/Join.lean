module

public import Silmaril.SSA.FeedbackMeet.Overlap.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Overlap.Exits
import Silmaril.Proofs.SSA.FeedbackMeet.Overlap.Types
import Silmaril.SSA.FeedbackMeet.Cycles.Thms

/-! # Unbounded recursive meet on the original one-cell inputs

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Overlap.Proofs

open Ref SSA.Std HeapTypicality RecordBasis.Example Cycles
local notation "I" => model ℕ
local notation "D" => Der (specs ℕ) (effects ℕ)
local notation "A₀" => (RecordBasis.Example.cell 0)
local notation "A₁" => (RecordBasis.Example.cell 1)
local notation "KeyR" => (fun (A : Assn I [Loc]) => LTyR.arr Loc A Fx.none)
local notation "Rest" => (LTyR.prod out out)
local notation "Wide" => (fun (A : Assn I [Loc]) => LTyR.prod (KeyR A) Rest)
local notation "Edge" => (fun i => LTyR.prod (empty I [] Key) (gate i))

private theorem included (i : Bool) (P : Assn I [Loc]) : Inside (Edge i) (Wide P) := by
  intro γ z
  rcases z with x | (x | x)
  · exact fun _ h => h.elim
  · exact fun _ _ => trivial
  · exact fun _ _ => trivial

private theorem onKey (P : Assn I [Loc]) :
    D (.eqLab out (.fst (loop false)) (.fst (loop true)) (KeyR P)) := by
  have c : Inside (focus (KeyR P) Ends) (Wide P) := by
    intro γ z
    rcases z with x | (x | x)
    · exact Set.Subset.rfl
    · exact fun _ _ => trivial
    · exact fun _ _ => trivial
  have e := component (s := .stoup) Der.stoup (included false P) (included true P) c
    (splitType false P) (splitType true P) (part P _ _) (edge false) (edge true)
  exact e.equation.congFst

theorem side (i : Bool) (φ : Fx) : D (.eqLab out (loop false) (loop true) (record i φ)) := by
  let P := RecordBasis.Example.cell (if i then 1 else 0)
  have sub : SubD (Wide P) ((record i φ).set .none) := .prod (.refl _) ((subGate i).trans (.set_none _))
  exact BaseRecordEquality.record_ext ((loopType false P).subLab sub) ((loopType true P).subLab sub)
    ((onKey P).effEqLab rfl rfl) (frontier.subEq (subGate i))

private theorem ends (i : Bool) (φ ψ : Fx) :
    D (.lab .part (full out ((record false φ).meet (record true ψ))) (tail i)
      (((gate false).meet (gate true)).set .none)) := by
  have eq : ((record false φ).meet (record true ψ)).set .none = Wide (Assn.or A₀ A₁) := by
    exact congrArg (LTyR.prod (KeyR (Assn.or A₀ A₁))) allEnds
  unfold full inputs
  rw [eq, allEnds]
  exact endType i (Assn.or A₀ A₁)

theorem joined (φ ψ : Fx) :
    D (.eqLab out (loop false) (loop true) ((record false φ).meet (record true ψ))) := by
  have b := part (Assn.or A₀ A₁) (.arr Loc A₀ φ) (.arr Loc A₁ ψ)
  exact (Cycles.meet Der.stoup covered b (ends false φ ψ) (ends true φ ψ)
    (side false φ) (side true ψ)).equation

end SSA.FeedbackMeet.Overlap.Proofs
