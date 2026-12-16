module

public import Silmaril.SSA.SSAClosure.Convert.Defs
import Silmaril.Proofs.SSA.SSAClosure.Packets

/-! # Ordinary scope and inherited equality of the converted program -/

public section

namespace SSA.Closure

/-- Extracting fields from a captured product agrees pointwise with the
original scope, in Krishnaswami's equational theory. -/
theorem unpack_capture {S : Sig} {Γ : Ctx S} (E : Ctx S) (ρ : Ren E Γ) :
    SubstEqv (unpack E (capture E ρ).tm) (Subst.ofRen ρ) :=
  Proofs.unpack_capture E ρ

namespace Program

open SSA.Ord

variable {M : Schema} {Γ : Ctx M.sig} {R : M.T} (P : Program M Γ R)

/-- Dispatch of an explicit tagged packet reduces to the selected open
body with creation scope and argument substituted. The equation holds
for any ambient substitution and uses no primitive equations. -/
theorem dispatch_beta {Ξ Φ : Ctx M.sig} {k : M.Kind} {E : Ctx M.sig}
    (i : M.Site k E) (ρ : Ren E Ξ) (a : Tm M.sig .pure Ξ (M.arg k)) (σ : Subst Φ Ξ) :
    Eqv ((dispatch M.sites P.block).subst (σ.cons (inject i (.pair (capture E ρ).tm a))))
      ((P.block i).step.subst ((Subst.ofRen ρ).cons a)) :=
  Closure.Proofs.dispatch_beta P i ρ a σ

/-- No acyclicity or dominance hypothesis on dynamic calls. On the exact
graph, (D1) now applies to every free variable and every entry path. -/
theorem derives : P.strict.blocksIface.Derives (fun _ => True) P.strict.par :=
  ⟨P.strict.rooted, ⟨P.strict.blocksDer⟩⟩

theorem exact_jumps : P.ordinary.Exact :=
  P.strict.blocks_exact

/-- Every external assumption of a compiled block names an input or
a definition at a strict dominator of that block in the actual graph. -/
theorem uses_dominated :
    let F := P.strict.blocksIface.flowOn (fun _ => True)
    ∀ n x, x ∈ F.use n → x ∈ F.inp ∨ ∃ p, F.SDom p n ∧ x ∈ F.bound p :=
  fun _ _ hx => (Iface.derives_iff.mp P.derives).use_sdom hx

/-- After discarding the unreachable part, the immediate-dominator
parent function always supports a typed derivation. -/
theorem derives_dominators :
    let Q := P.strict.blocksIface
    Q.Derives (Q.reachKeep (fun _ => True)) (Q.domParents (fun _ => True)) :=
  (show P.strict.blocksIface.Derives _ _ from ⟨P.strict.blocksDer.rooted_reachPar P.strict.rooted,
    P.strict.blocksDer.exists_der_reachPar P.strict.rooted⟩).domTree
      Iface.reach_reachKeep Iface.domParents_spec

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

end Program

end SSA.Closure
