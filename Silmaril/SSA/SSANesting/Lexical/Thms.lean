module

public import Silmaril.SSA.SSANesting.Lexical.Defs
import Silmaril.Proofs.SSA.SSANesting.Lexical.Regions

/-! Ordinary and lexical SSA on the nesting tree, after Neel Krishnaswami. -/

public section

namespace SSA.Ord.Iface

open Flow

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {D : P.KLab keep → Option (P.KLab keep)}

/-- (H1) and (H2) give equality with every rederivation on the least tree. -/
theorem hoist_reg_eqv (G : Prog P) (hr : ∀ b, (P.flowOn keep).Reach (some b))
    (h : Rooted D) (d : P.Der keep D Γ P.inpName L P.exitName none)
    (e : P.Der keep (P.flowOn keep).nestingTree Γ P.inpName L P.exitName none) :
    Rgn.Eqv (e.reg G) (d.reg G) :=
  Proofs.hoist_reg_eqv G hr h d e

/-- Any typed derivation, including the dominator tree, gives the same lexical meaning. -/
theorem nestingDer_reg_eqv (G : Prog P)
    (hf : (P.flowOn keep).UseFresh) (hn : (P.flowOn keep).Nesting)
    (hr : ∀ b, (P.flowOn keep).Reach (some b)) (h : Rooted D)
    (d : P.Der keep D Γ P.inpName L P.exitName none) :
    Rgn.Eqv ((P.nestingDer hf hn hr).reg G) (d.reg G) :=
  Proofs.nestingDer_reg_eqv G hf hn hr h d

/-- Normalizing an ordinary program works even if its original tree has dead subtrees. -/
theorem renest_reg_eqv (G : Prog P) (d : P.Der keep D Γ P.inpName L P.exitName none)
    (h : Rooted D) : Rgn.Eqv ((d.renest h).reg G) (d.reg G) :=
  Proofs.renest_reg_eqv G d h

end SSA.Ord.Iface

namespace SSA.Ord.SRgn

variable {S : Sig} {Γ L : Ctx S}

/-- The exact flat interfaces of every strict lexical region satisfy (N). -/
theorem blocks_nesting (β : SRgn S Γ L) :
    (β.blocksIface.flowOn (fun _ => True)).UseFresh ∧
      (β.blocksIface.flowOn (fun _ => True)).Nesting :=
  Proofs.blocks_nesting β

/-- Flattening, pruning and rebinding on the least tree preserves lexical equality. -/
theorem renest_eqv (β : SRgn S Γ L) : Rgn.Eqv β.renest.rgn β.rgn :=
  Proofs.renest_eqv β

/-- The result also applies after strictification of an arbitrary lexical region. -/
theorem strict_renest_eqv (r : Rgn S Γ L) : Rgn.Eqv r.strict.renest.rgn r :=
  Proofs.strict_renest_eqv r

end SSA.Ord.SRgn
