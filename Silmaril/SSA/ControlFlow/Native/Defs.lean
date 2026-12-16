module

public import Silmaril.SSA.ControlFlow.Defs
public import Silmaril.SSA.MLIR.CF.Basic.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Fuel.Defs

/-! Adapt two native CFGs without changing label lookup, the passing
of block arguments or the lifetime of a register store. -/

@[expose] public section
namespace Silmaril.SSA.ControlFlow.Native
open Silmaril.MLIR
open LambdaRTL.CFG.Cyclic (Transfer)

variable {Op : Pure.OpSignature} {Label : List Arith.Width → Type} {I O : List Arith.Width}

/-- The entry is distinct from all branch targets. A successor receives
its edge arguments followed by the invariant function inputs. -/
def mlir (g : CF.Cfg Op Label I O) (eval : Pure.Eval Op) (input : Arith.Env I) :
    Driver (Option (CF.Frame Label)) (Arith.Env O) (Option (Sigma Label)) Unit where
  label f := f.map fun a => ⟨a.argsTy, a.label⟩
  exit _ := ()
  next f :=
    let result : CF.Frame Label ⊕ Arith.Env O := match f with
      | none => g.entry.eval eval (fun term vals => CF.Terminator.eval vals term) input
      | some p => (g.block p.label).eval eval (fun term vals => CF.Terminator.eval vals term) (p.args.append input)
    some (result.map some id)

variable {V K F α : Type} [DecidableEq V] [DecidableEq K]

/-- Full-table lookup with the native parameter write. An absent target
is an open exit with its complete store. A failed operation is stuck. -/
def rtl (g : LambdaRTL.CFG V K F) (m : LambdaRTL.Model F Option α) :
    Driver (Transfer V K α) (Transfer V K α) K K where
  label := Prod.fst
  exit := Prod.fst
  next t := (LambdaRTL.CFG.Cyclic.step m g.blocks t).map Sum.swap

/-- Retain the native first-match model for reasoning about raw tables.
Translation validation admits only tables with unambiguous labels. -/
def rtl? (g : LambdaRTL.CFG V K F) (m : LambdaRTL.Model F Option α) :
    Option (Driver (Transfer V K α) (Transfer V K α) K K) :=
  if (g.blocks.map Prod.fst).Nodup then some (rtl g m) else none

end Silmaril.SSA.ControlFlow.Native
