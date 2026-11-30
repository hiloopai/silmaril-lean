module

import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Theta.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Thms

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi

open SeaOfNodes.MLIR (Word sourceInputs)
open Silmaril.MLIR.Arith (Env Width)

private def i8 : Width := ⟨8, by decide⟩
private def i16 : Width := ⟨16, by decide⟩
private abbrev byte : Diamond.Ty Width := .value (.data i8)
private abbrev half : Diamond.Ty Width := .value (.data i16)
private abbrev pred : Diamond.Ty Width := .value .predicate

-- Entry carries (seed, 11). A continuing header increments the byte
-- counter and replaces the halfword with 19. Exit returns the halfword.
private def graph : Bank.Program [i8, i8] [i8, i16] i16 [[half]] [[byte], [byte], [pred], [half]] where
  preheader := .cons (.arithmetic (.constant (11 : Word i16))) .nil .nil
  header :=
    .cons (.arithmetic (.constant (1 : Word i8))) .nil
      (.cons (.arithmetic (.binary .addi))
        (.cons (.arg (.tail (.tail .head))) (.cons (.output (0 : Fin 1) .head) .nil))
        (.cons (.ult i8)
          (.cons (.arg (.tail (.tail .head))) (.cons (.arg (.tail .head)) .nil))
          (.cons (.arithmetic (.constant (19 : Word i16))) .nil .nil)))
  phiInputs
    | .entry => .cons (.arg .head) (.cons (.output (0 : Fin 1) .head) .nil)
    | .backedge => .cons (.output (1 : Fin 4) .head) (.cons (.output (3 : Fin 4) .head) .nil)
  predicate := .output (2 : Fin 4) .head
  result := .arg (.tail (.tail (.tail .head)))

private def input : Env [i8, i8] := .cons 2 (.cons 3 .nil)
private def old : Values [i8, i16] := .cons (2 : Word i8) (.cons (11 : Word i16) .nil)
private def next : Values [i8, i16] := .cons (3 : Word i8) (.cons (19 : Word i16) .nil)

private def rows : Rows graph := (readRows graph).get rfl

example : rows.occurrence .entry ≠ rows.occurrence .backedge := rows.occurrences_distinct

-- The two rows recover different scoped references in the same typed order.
example : rows.edge .entry = ⟨.header, .cons (.there .here) (.cons .here .nil)⟩ := rfl
example : rows.edge .backedge = ⟨.header, .cons (.there (.there .here)) (.cons .here .nil)⟩ := rfl

example : rows.frame .entry input = ⟨.header, .cons (2 : Word i8) (.cons (11 : Word i16) .nil)⟩ :=
  rows.entry_frame input

example : rows.frame .backedge ((bankEnv old).append input) =
    ⟨.header, .cons (3 : Word i8) (.cons (19 : Word i16) .nil)⟩ :=
  rows.backedge_frame input old next rfl

example :
    ((Bank.lower graph).block .header).eval evalOp (fun term env => term.eval env)
      ((bankEnv next).append input) = .inl ⟨.exit, .cons (19 : Word i16) .nil⟩ :=
  rfl

example : (Bank.lower graph).run evalOp 3 input = none := rfl
example : (Bank.lower graph).run evalOp 4 input = some (.cons (19 : Word i16) .nil) := rfl

example : rows.enter input = ⟨.header, bankEnv old⟩ := rfl
example : rows.headerStep? input (bankEnv old) = some ⟨.header, bankEnv next⟩ := rfl
example : rows.headerStep? input (bankEnv next) = some ⟨.exit, .cons (19 : Word i16) .nil⟩ := rfl

example : rows.run input 3 = none := rfl
example : rows.run input 4 = some (.cons (19 : Word i16) .nil) := rfl
example : rows.run (.cons 3 (.cons 3 .nil)) 2 = none := rfl
example : rows.run (.cons 3 (.cons 3 .nil)) 3 = some (.cons (11 : Word i16) .nil) := rfl

-- Substituting the entry packet at the latch would miss the return.
example : rows.runFrom input 2 ⟨.header, bankEnv old⟩ = none := rfl
example : rows.runFrom input 2 ⟨.header, bankEnv next⟩ = some (.cons (19 : Word i16) .nil) := rfl
example : rows.runFrom input 2 ⟨.header, bankEnv old⟩ ≠
    rows.runFrom input 2 ⟨.header, bankEnv next⟩ := nofun

example (fuel : Nat) : rows.run input fuel = (Bank.lower graph).run evalOp fuel input :=
  rows.run_eq input fuel

example : graph.lowerTheta.run (thetaRuntime model) 1 (sourceInputs input) = none := rfl
example : graph.lowerTheta.run (thetaRuntime model) 2 (sourceInputs input) =
    some (.cons (19 : Word i16) .nil) := rfl

example : ∃ thetaFuel, graph.lowerTheta.run (thetaRuntime model) thetaFuel (sourceInputs input) =
    some (.cons (19 : Word i16) .nil) :=
  (rows.returns_iff_theta input 19).mp ⟨4, rfl⟩

example : ∃ cfFuel, rows.run input cfFuel = some (.cons (19 : Word i16) .nil) :=
  (rows.returns_iff_theta input 19).mpr ⟨2, rfl⟩

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi
