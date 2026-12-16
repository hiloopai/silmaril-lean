module

public import Silmaril.SSA.SSAClosurePaths.Registers.Defs
public import Silmaril.SSA.SSAClosurePaths.Graph.Thms
public import Silmaril.SSA.SSAClosurePaths.Infinite.Thms
public import Silmaril.SSA.SSAClosurePaths.Finite.Thms
import Silmaril.Proofs.SSA.SSAClosurePaths.Registers
import Silmaril.Proofs.SSA.SSAClosurePaths.Transfer

/-! # Sound transfers and independence from the choice of dominance derivation -/

public section

namespace SSA.Closure.Paths.Registers

open SSA.Ord

variable {M : Schema} (I : Runtime M) {Γ L : Ctx M.sig} {Q : Iface M.sig Γ L} (G : Prog Q)

/-- Exactly execute the unrenamed block and send its selected payload to its named destination. -/
theorem step_iff (a b : PC I Q) (w : Word I) :
    (machine I G).Step a w b ↔
      ∃ δ u, a.file.load (Q.use a.node) (Q.useName a.node) = some δ ∧
        (Graph.locals I (G.blk a.node) (push _ a.arg δ)).Exec w u ∧
        ∃ (A : M.sig.Ty) (i : Var (Q.jmp a.node) A) (j : Var Q.N A) (v : I.val A),
          Graph.target I (G.blk a.node).tmr u = .mk i v ∧ Q.jmpName a.node i = .blk j ∧
          b = ⟨some ⟨A, j⟩, v, a.file.write _ u⟩ :=
  Proofs.transfer_iff G

/-- A completed transfer contributes precisely one jump, after the effects
in its word. The edge has an occurrence in the original terminator. -/
theorem step_edge {a b : PC I Q} {w : Word I} (h : (machine I G).Step a w b) :
    none ∉ w ∧ ∃ (A : M.sig.Ty) (i : Var (Q.jmp a.node) A) (j : Var Q.N A), (G.blk a.node).Occ i ∧
      Q.jmpName a.node i = .blk j ∧ b.node = some ⟨A, j⟩ ∧ Q.flow.edge a.node ⟨A, j⟩ :=
  Proofs.register_edge G h

variable {keep : Lab Q.N → Prop} {D : Q.KLab keep → Option (Q.KLab keep)}
    (r : Flow.Rooted D) (d : Q.Der keep D Γ Q.inpName L Q.exitName none) (γ : I.ctx Γ)

include r in
/-- No derivation or renaming is used by the left machine. -/
theorem start_run :
    (machine I G).run (start I Q γ) = success ∘ (Graph.machine I G).run (Graph.start I d γ) :=
  Proofs.register_run I G r d γ

include r d in
theorem no_fault (w : Word I) : ¬ (machine I G).Reaches (start I Q γ) w (.ret none) :=
  Proofs.no_fault (start_run I G r d γ) w

include r in
theorem path_iff (t : Tape I) :
    (machine I G).Path (start I Q γ) t ↔ (Graph.machine I G).Path (Graph.start I d γ) t := by
  rw [Machine.path_iff, Machine.path_iff, start_run I G r d γ, Proofs.success_along]

include r in
theorem prefix_iff (w : Word I) (h : Head I (Target I L)) :
    (machine I G).Reaches (start I Q γ) w (success h) ↔
      (Graph.machine I G).Reaches (Graph.start I d γ) w h :=
  Proofs.success_reaches (start_run I G r d γ) w h

include r in
/-- Even after pruning, any two rooted reconstructions of the same table
give the same observations, including the same silent transfers. -/
theorem independent {keep' : Lab Q.N → Prop} {D' : Q.KLab keep' → Option (Q.KLab keep')}
    (r' : Flow.Rooted D') (d' : Q.Der keep' D' Γ Q.inpName L Q.exitName none) :
    region I false (d.reg G) γ Process.ret = region I false (d'.reg G) γ Process.ret := by
  rw [← Graph.start_run, ← Graph.start_run]
  funext w
  exact Proofs.success_inj.mp (congrFun ((start_run I G r d γ).symm.trans (start_run I G r' d' γ)) w)

end SSA.Closure.Paths.Registers
