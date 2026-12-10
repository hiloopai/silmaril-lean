module

public import Silmaril.SSA.LambdaRTL.StatefulSSA.Thms

/-! # Register overwrites and backward jumps -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.StatefulSSA.Examples

/-- Splitting a positive count returns its predecessor on the right. -/
def model : Model Unit Option Nat where
  unit := 0
  pair := Nat.add
  inl := id
  inr := id
  unpair n := some (n, n)
  split n := some (if n = 0 then .inl 0 else .inr (n - 1))
  app _ n := some (n + 1)
  abort _ := none

/-- Register zero is clobbered on the way to a join. -/
def clobber : Region Nat Nat Unit :=
  .join (.let1 0 (.val .unit) (.br 1 .unit)) 1 2 (.br 7 (.var 0))

example : clobber.evalSSA model (fun _ => 42) = some (7, 42) := rfl

example : clobber.evalRTL model (fun _ => 42) =
    some (7, 0, upd (upd (fun _ => 42) 0 0) 2 0) := rfl

/-- A two-block loop counts in register one. The second definition of
label 9 is unreachable under first-match lookup. -/
def countdown : CFG Nat Nat Unit :=
  ⟨.term (.br 9 (.var 0)),
    [(9, ⟨0, .term (.case (.val (.var 0)) 2 (.br 7 (.var 1)) 2 (.br 4 (.var 2)))⟩),
     (4, ⟨0, .let1 1 (.app () (.var 1)) (.term (.br 9 (.var 0)))⟩),
     (9, ⟨0, .term (.br 99 .unit)⟩)]⟩

def initial (n : Nat) : Nat → Nat := upd (fun _ => 0) 0 n

/-- Observe the label, argument and two registers. -/
def observe (e : CFG.Cyclic.Transfer Nat Nat Nat) : Nat × Nat × Nat × Nat :=
  (e.1, e.2.1, e.2.2 0, e.2.2 1)

example : (CFG.Cyclic.runFuel model countdown 8 (initial 3)).map observe =
    some (7, 3, 0, 3) := by decide

example (env : Silmaril.Isotope.LambdaSSA.Semantics.Env Nat) :
    Silmaril.Isotope.LambdaSSA.Semantics.Region.Eval (step model) env (region id clobber)
      (fun _ => 42) 7 (.atom 0) (upd (upd (fun _ => 42) 0 0) 2 0) :=
  region_eval model env id (out := (7, 0, _)) rfl

end Silmaril.SSA.LambdaRTL.StatefulSSA.Examples
