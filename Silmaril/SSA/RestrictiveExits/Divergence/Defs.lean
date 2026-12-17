module

public import Silmaril.SSA.RestrictiveExits.ReadOnly.Defs
public import Silmaril.SSA.Krishnaswami.Thread.Cut.Thms
public import Silmaril.SSA.Krishnaswami.Std.Model.Thms

/-! Divergent inputs of real programs in Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`, `notes/concurrent/theorems.md` §6.1. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Divergence
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "T" => thr N

/-- Some run of the first segment on the owned physical heap diverges.
Ordinary exits remain possible. There is no frame or observer. -/
def MayDiverge (r : Reg sig Γ l) (γ : (model N).env Γ) (g : Owned T) : Prop :=
  (model N).Mt.Diverges (Tree.cut ((r.emb T).den γ)) g.1.1

/-- Restrict the original precondition to the inputs with a diverging run. -/
def region (r : Reg sig Γ l) (P : CAssn T Γ) : CAssn T Γ where
  sat γ := {g | g ∈ P.sat γ ∧ MayDiverge r γ g}
  smul_mem π γ g h := by
    have e : π • (r.emb T).den γ = (r.emb T).den (π • γ) := CTm.den_smul π (r.emb T) γ
    refine ⟨P.smul_mem π γ g h.1, ?_⟩
    rw [MayDiverge, ← e, ← Tree.smul_cut]; exact h.2.smul (Model.mt_equivariant equivariant) π

/-- Keep exactly the divergent inputs of each arrow without changing any grade. -/
def label : {k : sig.LTy} → Lbl sig Γ l k → LTyR (thr N).parts Γ k → LTyR (thr N).parts Γ k
  | _, _, .top => .top
  | _, t, .prod K H => .prod (label (.fst t) K) (label (.snd t) H)
  | .arr A, t, .arr _ P φ => .arr A (region (.app t.wk (.var .z)) P) φ

end Silmaril.SSA.RestrictiveExits.Divergence
