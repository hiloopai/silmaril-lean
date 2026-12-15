module

public import Silmaril.SSA.SSANesting.Lexical.Defs

/-! Comparing the least nesting tree with other trees via (H1), Krishnaswami's (H2) and (DC2). -/

public section

namespace SSA.Ord.Iface.Proofs

open Flow

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {D : P.KLab keep → Option (P.KLab keep)}

/-- (H1) and (H2) give equality with every rederivation on the least tree. -/
theorem hoist_reg_eqv (G : Prog P) (hr : ∀ b, (P.flowOn keep).Reach (some b))
    (h : Rooted D) (d : P.Der keep D Γ P.inpName L P.exitName none)
    (e : P.Der keep (P.flowOn keep).nestingTree Γ P.inpName L P.exitName none) :
    Rgn.Eqv (e.reg G) (d.reg G) := by
  have hd := Iface.derives_iff.mp ⟨h, ⟨d⟩⟩
  obtain ⟨hf, hn⟩ := nesting_of_isDer hd
  have hs := sinks_of_hoists hr hd (hoist_nestingTree hr hd)
  exact Der.reg_eqv_of_sinks hs (nestingTree_isDer hf hn hr) e d

/-- Any typed derivation, including the dominator tree, gives the same lexical meaning. -/
theorem nestingDer_reg_eqv (G : Prog P)
    (hf : (P.flowOn keep).UseFresh) (hn : (P.flowOn keep).Nesting)
    (hr : ∀ b, (P.flowOn keep).Reach (some b)) (h : Rooted D)
    (d : P.Der keep D Γ P.inpName L P.exitName none) :
    Rgn.Eqv ((P.nestingDer hf hn hr).reg G) (d.reg G) := by
  exact hoist_reg_eqv G hr h d _

/-- Normalizing an ordinary program works even if its original tree has dead subtrees. -/
theorem renest_reg_eqv (G : Prog P) (d : P.Der keep D Γ P.inpName L P.exitName none)
    (h : Rooted D) : Rgn.Eqv ((d.renest h).reg G) (d.reg G) := by
  obtain ⟨e⟩ := Der.exists_der_reachPar h d
  have h' := Der.rooted_reachPar h d
  exact (hoist_reg_eqv G reach_reachKeep h' e _).trans (Der.reg_eqv_reachPar h d e).symm

end SSA.Ord.Iface.Proofs

namespace SSA.Ord.SRgn.Proofs

variable {S : Sig} {Γ L : Ctx S}

/-- The exact flat interfaces of every strict lexical region satisfy (N). -/
theorem blocks_nesting (β : SRgn S Γ L) :
    (β.blocksIface.flowOn (fun _ => True)).UseFresh ∧
      (β.blocksIface.flowOn (fun _ => True)).Nesting := by
  exact Iface.nesting_of_derives ⟨β.rooted, ⟨β.blocksDer⟩⟩

/-- Flattening, pruning and rebinding on the least tree preserves lexical equality. -/
theorem renest_eqv (β : SRgn S Γ L) : Rgn.Eqv β.renest.rgn β.rgn := by
  have e := Iface.Der.rgn_sreg β.blocks (β.blocksDer.renest β.rooted)
  exact (congrArg₂ Rgn.Eqv e.symm β.reg_blocksDer).mp
    (Iface.Proofs.renest_reg_eqv β.blocks β.blocksDer β.rooted)

/-- The result also applies after strictification of an arbitrary lexical region. -/
theorem strict_renest_eqv (r : Rgn S Γ L) : Rgn.Eqv r.strict.renest.rgn r := by
  exact (renest_eqv r.strict).trans r.strict_eqv

end SSA.Ord.SRgn.Proofs
