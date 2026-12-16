module

public import Silmaril.SSA.SSAClosurePaths.Graph.Defs
public import Silmaril.SSA.SSAClosurePaths.Schedule.Thms
import Silmaril.Proofs.SSA.SSAClosurePaths.Edges

/-! # Actual transfers of the ordinary block table and their lexical schedule -/

public section

namespace SSA.Closure.Paths.Graph

open SSA.Ord

variable {M : Schema} (I : Runtime M) {Γ L : Ctx M.sig}
  {Q : Iface M.sig Γ L} {keep : Lab Q.N → Prop} {D : Q.KLab keep → Option (Q.KLab keep)}

/-- Exactly one internal graph jump follows the list of primitive responses. -/
theorem step_edge (G : Prog Q) {a p : PC I Q keep D} {w : Word I} (h : (machine I G).Step a w p) :
    none ∉ w ∧ ∃ b, p.node = some b ∧ Q.flow.edge a.node b :=
  Proofs.step_edge G h

/-- Operational interpretation of the reconstruction, including every jump.
This uses the actual block syntax and does not pass through equational equality. -/
theorem start_run (G : Prog Q) (d : Q.Der keep D Γ Q.inpName L Q.exitName none) (γ : I.ctx Γ) :
    (machine I G).run (start I d γ) = region I false (d.reg G) γ Process.ret :=
  Proofs.start_run I G d γ

theorem compiled_run {R : M.T} (P : Program M Γ R) (γ : I.ctx Γ) :
    (compiled I P).run (entry I P γ) = region I true P.lexical γ Process.ret := by
  erw [compiled, entry, start_run, Program.ordinary, SRgn.reg_blocksDer]
  exact normalize_runs I _ _ _

end SSA.Closure.Paths.Graph
