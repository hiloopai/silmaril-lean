module

public import Silmaril.SSA.SSAParameters.Ordinary.Defs
public import Silmaril.SSA.SSAParameters.Prune.Thms
import Silmaril.Proofs.SSA.SSAParameters.Ordinary

/-! Equality of the original and regenerated programs in Krishnaswami's lexical theory. -/

public section

namespace SSA.Parameters

variable {S : Sig} {Γ L : Ctx S} {P : Ord.Iface S Γ L} {keep : Ord.Lab P.N → Prop}
  {D : P.KLab keep → Option (P.KLab keep)}

theorem trim_eqv (r : Rgn S Γ L) : Rgn.Eqv (trim r) r :=
  Proofs.trim_eqv r

theorem normalize_eqv (n : Nat) (r : Rgn S Γ L) : Rgn.Eqv (normalize n r).rgn r :=
  (Ord.SRgn.strict_renest_eqv _).trans ((trim_eqv _).trans (simplify_eqv n r))

/-- For a typed ordinary program and entry derivation, read back the new
flat program with its generated derivation. Block numbers may change. -/
theorem normalize_blocks (n : Nat) (G : Ord.Prog P)
    (d : P.Der keep D Γ P.inpName L P.exitName none) :
    let β := normalize n (d.reg G)
    Rgn.Eqv (β.blocksDer.reg β.blocks) (d.reg G) := by
  dsimp only
  rw [Ord.SRgn.reg_blocksDer]
  exact normalize_eqv _ _

end SSA.Parameters
