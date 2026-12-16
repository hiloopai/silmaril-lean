module

public import Silmaril.SSA.SSAClosure.Convert.Defs

/-! # Ordinary scope and inherited equality of the converted program -/

public section

namespace SSA.Closure.Program

open SSA.Ord

variable {M : Schema} {Γ : Ctx M.sig} {R : M.T} (P : Program M Γ R)

/-- No acyclicity or dominance hypothesis on dynamic calls. On the exact
graph, (D1) now applies to every free variable and every entry path. -/
theorem derives : P.strict.blocksIface.Derives (fun _ => True) P.strict.par :=
  ⟨P.strict.rooted, ⟨P.strict.blocksDer⟩⟩

theorem exact_jumps : P.ordinary.Exact :=
  P.strict.blocks_exact

/-- Bound for the shared strictification, measured against the emitted loop. -/
theorem strict_size : Sharing.rgnSize P.strict.rgn ≤ 64 * Sharing.rgnSize P.lexical :=
  Sharing.strict_size P.lexical

theorem strict_eqv : Rgn.Eqv P.strict.rgn P.lexical :=
  Sharing.strict_eqv P.lexical

/-- Any derivation of the compiled ordinary table gives the lexical loop. -/
theorem ordinary_eqv {D : TLab P.strict.blocksIface.N → Option (TLab P.strict.blocksIface.N)}
    (hD : Flow.Rooted D)
    (d : P.strict.blocksIface.Der (fun _ => True) D Γ P.strict.blocksIface.inpName
      [R] P.strict.blocksIface.exitName none) : Rgn.Eqv (d.reg P.ordinary) P.lexical :=
  (d.reg_eqv_general hD P.strict.rooted P.strict.blocksDer).trans
    (P.strict.reg_blocksDer.symm ▸ P.strict_eqv)

/-- After pruning, the direct label translation on immediate dominators
has the same meaning in every model of the extended signature. -/
theorem dominators : LEqv P.strict.domRegion.direct P.lexical.tr :=
  P.strict.domRegion.tr_direct.symm.trans (P.strict.domRegion_eqv.trans P.strict_eqv)

end SSA.Closure.Program
