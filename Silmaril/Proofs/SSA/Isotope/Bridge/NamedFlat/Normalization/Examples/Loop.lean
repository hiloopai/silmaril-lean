module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Outcomes

/-! # Executions of the actual accepted recursive table -/

public section

namespace Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat Silmaril.Isotope.Bridge.NamedFlat.Normalization
open Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution
open Silmaril.Isotope.Bridge.NamedFlat.Normalization.Examples
open LambdaSSA.Semantics.Region (Eval Follow)
open LambdaSSA.Semantics.Interaction.Typed (AtomValues)
open Silmaril.Isotope.Semantics (encodeValue)

local notation "C" => AtomValues.carrier (κ := Sorts)
local notation "call" => transitions clockModel.raw
local notation "env" => Entry.inputEnv port.context (toRecord port.context initial)
private abbrev code := (normalize admitted).val.code.erase

private def packet (b : Value (Atoms Sorts)) := Value.pair .unit (.pair b .unit)

private def jump : LambdaSSA.Region sig.Instr := .br 0 (.pair .unit (.pair (.var 0) .unit))

private def rows (_ : Fin 1) : LambdaSSA.Region sig.Instr :=
  .let₂ (.var 0) (.let₂ (.var 0) (.case (.op PUnit.unit .unit) (.br 1 (.var 2)) jump))

private theorem compiled : code = .cfg jump 1 rows := by
  change LambdaSSA.Region.cfg jump 1 _ = _
  congr 1
  funext i
  rw [Fin.eq_zero i]
  rfl

private theorem tick_returns (v : Ty.denote C reply) (n : Nat) :
    call PUnit.unit .unit ⟨n⟩ (encodeValue C reply v) ⟨n + 1⟩ :=
  returns_bind.mpr ⟨v, ⟨n + 1⟩, rfl, returns_pure.mpr ⟨rfl, rfl⟩⟩

private theorem stop (b : Value (Atoms Sorts)) (n : Nat) :
    Follow call env rows 0 (packet b) ⟨n⟩ 0 b ⟨n + 1⟩ :=
  .step (by decide)
    (.let₂ .var (.let₂ .var (.case_inl (.op .unit (tick_returns (.inl .unit) n)) (.br .var))))
    (.exit (by decide))

private theorem back (b : Value (Atoms Sorts)) (n k : Nat)
    (tail : Follow call env rows 0 (packet (.inr .unit)) ⟨n + 1⟩ 0 (.inr .unit) ⟨k⟩) :
    Follow call env rows 0 (packet b) ⟨n⟩ 0 (.inr .unit) ⟨k⟩ :=
  .step (by decide)
    (.let₂ .var (.let₂ .var (.case_inr (.op .unit (tick_returns (.inr (.inr .unit)) n))
      (.br (.pair .unit (.pair .var .unit)))))) tail

private theorem repeats (n k : Nat) :
    Follow call env rows 0 (packet (.inr .unit)) ⟨n⟩ 0 (.inr .unit) ⟨n + k + 1⟩ := by
  induction k generalizing n with
  | zero => exact stop _ n
  | succ k ih =>
    rw [show n + (k + 1) + 1 = (n + 1) + k + 1 by omega]
    exact back _ n _ (ih (n + 1))

theorem immediate :
    returns (positionalOp (I := port) Counter (normalize admitted).val clockModel initial)
      ⟨0⟩ (0, .inl .unit) ⟨1⟩ := by
  change Eval call env code _ _ _ _
  rw [compiled]
  exact .cfg (.br (.pair .unit (.pair .var .unit))) (stop _ 0)

theorem overwritten (k : Nat) :
    returns (positionalOp (I := port) Counter (normalize admitted).val clockModel initial)
      ⟨0⟩ (0, .inr .unit) ⟨k + 2⟩ := by
  change Eval call env code _ _ _ _
  rw [compiled, show k + 2 = 1 + k + 1 by omega]
  exact .cfg (.br (.pair .unit (.pair .var .unit))) (back _ 0 _ (repeats 1 k))

theorem poll_blocked (ρ : Input port) :
    positionalOp (I := port) Counter (normalize admitted).val blocked ρ = stuck := by
  apply returns_ext
  rintro s ⟨i, x⟩ t
  change Eval (transitions blocked.raw) _ code s i x t ↔ False
  rw [compiled, iff_false]
  intro run
  cases run with
  | cfg first rest =>
    cases first
    cases rest with
    | exit outside => omega
    | step _ row _ =>
      cases row with
      | let₂ _ body =>
        cases body with
        | let₂ _ test =>
          cases test with
          | case_inl arg _ => cases arg with | op _ impossible => exact impossible
          | case_inr arg _ => cases arg with | op _ impossible => exact impossible

private theorem cannot_leave {n i j : Nat} {bs : Fin n → LambdaSSA.Region sig.Instr}
    {e : LambdaSSA.Semantics.Env (Atoms Sorts)} {s t : Counter} {x y : Value (Atoms Sorts)}
    (M : Model (May Counter) sig) (run : Follow (transitions M.raw) e bs i x s j y t) :
    (∀ k {e s l x t}, Eval (transitions M.raw) e (bs k) s l x t → l < n) → i < n → False := by
  induction run using Follow.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | exit outside => exact fun _ inside => Nat.not_lt.mpr outside inside
  | step _ h _ _ ih => exact fun closed _ => ih closed (closed _ h)
  | _ => trivial

theorem no_exit (M : Model (May Counter) sig) (ρ : Input port) :
    positionalOp (I := port) Counter (normalize spinning).val M ρ = stuck := by
  let enter : LambdaSSA.Region sig.Instr := .br 0 (.pair .unit .unit)
  let blocks : Fin 1 → LambdaSSA.Region sig.Instr := fun _ => .let₂ (.var 0) enter
  have shape : (normalize spinning).val.code.erase = .cfg enter 1 blocks := by
    change LambdaSSA.Region.cfg enter 1 _ = _
    congr 1
    funext i
    rw [Fin.eq_zero i]
    rfl
  apply returns_ext
  rintro s ⟨i, x⟩ t
  change Eval (transitions M.raw) _ (normalize spinning).val.code.erase s i x t ↔ False
  rw [shape, iff_false]
  intro run
  cases run with
  | cfg first rest =>
    dsimp only [enter] at first
    cases first
    refine cannot_leave M rest ?_ (by decide)
    intro k e a l v b h
    dsimp only [blocks, enter] at h
    cases h with | let₂ _ next => cases next; decide

end Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples
