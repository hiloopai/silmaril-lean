module

public import Silmaril.Semantics.MaurerExamples.Defs
import Silmaril.Proofs.Semantics.MaurerExamples.Simulation

/-! Execution, replies and program categories for the flag embedding. -/

public section

namespace Silmaril.Semantics.MaurerExamples

open CategoryTheory MaurerMachine

/-- Identical endpoints do not identify programs. -/
theorem flipLoop_ne_id (s : Bit.machine.StateObj) : flipLoop s ≠ 𝟙 s := by
  intro h
  cases congrArg Word.Hom.word h

theorem map_flipLoop (r : Bank.Registers) (s : Bit.machine.StateObj) :
    ((includeFlag r).stateFunctor.map (flipLoop s)).word = [.onFlag .flip, .onFlag .flip] := rfl

theorem embed_injective (r : Bank.Registers) : Function.Injective (embed r) :=
  Function.LeftInverse.injective (project_embed r)

theorem liftOp_injective : Function.Injective liftOp :=
  Proofs.Semantics.MaurerExamples.liftOp_injective

/-- The diagram commutes for arbitrary operation words of the original computer. -/
theorem run_liftOp (w : List Bit.computer.Op) (r : Bank.Registers) (s : Bit.State) :
    Bank.computer.run (w.map liftOp) (embed r s) = embed r (Bit.computer.run w s) :=
  ((includeBit r).map_run w s).symm

/-- From any bank state the translated program updates exactly the bit component. -/
theorem run_onFlag (w : List Bit.Action) (s : Bank.State) :
    Bank.machine.run (w.map Bank.Action.onFlag) s =
      embed (Bank.regs s) (Bit.machine.run w (project s)) := by
  conv_lhs => rw [← embed_project s]
  exact ((includeFlag (Bank.regs s)).map_run w (project s)).symm

theorem project_run (w : List Bit.Action) (s : Bank.State) :
    project (Bank.machine.run (w.map Bank.Action.onFlag) s) =
      Bit.machine.run w (project s) := by rw [run_onFlag, project_embed]

theorem replies_onFlag (w : List Bit.Action) (s : Bank.State) :
    Bank.machine.replies (w.map Bank.Action.onFlag) s = Bit.machine.replies w (project s) := by
  conv_lhs => rw [← embed_project s]
  exact ((includeFlag (Bank.regs s)).map_replies w (project s)).symm

/-- Translating before or after interpreting the instructions gives the same functor. -/
theorem include_interpret (r : Bank.Registers) :
    (includeFlag r).stateFunctor ⋙ Bank.machine.interpret =
      Bit.machine.interpret ⋙ (includeBit r).stateFunctor :=
  Machine.interpret_naturality (includeFlag r)

/-- Distinct source paths stay distinct at both levels. -/
theorem includeBit_faithful (r : Bank.Registers) : (includeBit r).stateFunctor.Faithful := by
  refine ⟨fun {_ _ _ _} he => Word.Hom.ext ?_⟩
  exact List.map_injective_iff.mpr liftOp_injective (congrArg Word.Hom.word he)

theorem includeFlag_faithful (r : Bank.Registers) : (includeFlag r).stateFunctor.Faithful :=
  Proofs.Semantics.MaurerExamples.includeFlag_faithful r

/-- Even between embedded endpoints, a bank path can contain a register instruction. -/
theorem includeFlag_not_full (r : Bank.Registers) : ¬(includeFlag r).stateFunctor.Full :=
  Proofs.Semantics.MaurerExamples.includeFlag_not_full r

/-- No operation translation extends flag projection to the whole bank. -/
theorem no_projection (f : Computer.Hom Bank.computer Bit.computer) : f.state ≠ project :=
  Proofs.Semantics.MaurerExamples.no_projection f

end Silmaril.Semantics.MaurerExamples
