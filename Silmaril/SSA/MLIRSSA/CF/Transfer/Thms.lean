module

public import Silmaril.SSA.MLIRSSA.CF.Transfer.Defs
public import Silmaril.SSA.MLIR.CF.SwitchAssert.Denotation.Thms
import Silmaril.Proofs.SSA.MLIRSSA.CF.Transfer.Simulation

/-! Sound validation at all fuel budgets, including nontermination. -/

public section

namespace Silmaril.MLIRSSA.CF.Transfer

open MLIR.Arith (Env Width)
open MLIR.Pure (OpSignature Eval)

universe u v w

variable {D : List (List Width)} {I R : List Width} {O P : OpSignature}
  {B : List Width → List Width → Type u} {C : List Width → List Width → Type w}

/-- Necessary and sufficient for agreement on every block input.
Program equivalence need not imply such agreement on unreachable inputs. -/
theorem check_iff {V : Type v} [DecidableEq V] (a b : Table D I V) :
    check a b = true ↔ a = b :=
  Proofs.MLIRSSA.CF.Transfer.check_iff a b

theorem ordered_run {M : Type → Type v} [Monad M]
    (g : MLIR.CF.Ordered.Cfg B (Label D) I R) (ev : ∀ {A K}, B A K → Env A → M (Env K))
    (h : MLIR.CF.Ordered.Cfg C (Label D) I R) (ew : ∀ {A K}, C A K → Env A → M (Env K))
    (cert : ordered g ev = ordered h ew) (n : Nat) (x : Env I) : g.run ev n x = h.run ew n x :=
  run_eq g h ev ew x (congrArg (fun t => t.entry x) cert)
    (fun fr => congrArg (fun t => t.next fr.label (fr.args.append x)) cert) n

/-- Validate a Basic candidate against any total deterministic multi-result body. -/
theorem ordered_basic (g : MLIR.CF.Ordered.Cfg B (Label D) I R) (ev : ∀ {A K}, B A K → Env A → Id (Env K))
    (h : MLIR.CF.Cfg O (Label D) I R) (ew : Eval O) (cert : ordered g ev = basic h ew)
    (n : Nat) (x : Env I) : g.run ev n x = h.run ew n x :=
  Proofs.MLIRSSA.CF.Transfer.ordered_basic g ev h ew cert n x

open MLIR.CF.SwitchAssert (Cfg Outcome)

theorem switch_run (g : Cfg O (Label D) I R) (ev : Eval O)
    (h : Cfg P (Label D) I R) (ew : Eval P) (cert : switches g ev = switches h ew)
    (n : Nat) (x : Env I) : g.run ev n x = h.run ew n x :=
  Proofs.MLIRSSA.CF.Transfer.switch_runBlock g ev h ew cert n x g.entry h.entry x
    (congrArg (fun t => t.entry x) cert)

theorem switch_part (g : Cfg O (Label D) I R) (ev : Eval O)
    (h : Cfg P (Label D) I R) (ew : Eval P) (cert : switches g ev = switches h ew)
    (x : Env I) : g.denotePart ev x = h.denotePart ew x := by
  apply Part.ext
  intro y
  simp only [Cfg.mem_denotePart_iff, switch_run g ev h ew cert]

theorem switch_basic (g : Cfg O (Label D) I R) (ev : Eval O) (h : MLIR.CF.Cfg P (Label D) I R) (ew : Eval P)
    (cert : switches g ev = switches (Cfg.embed h) ew) (n : Nat) (x : Env I) :
    g.run ev n x = (h.run ew n x).map Outcome.returned :=
  (switch_run g ev (Cfg.embed h) ew cert n x).trans (Cfg.embed_run h ew n x)

end Silmaril.MLIRSSA.CF.Transfer
