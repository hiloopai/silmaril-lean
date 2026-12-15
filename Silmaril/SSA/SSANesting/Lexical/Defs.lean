module

public import Silmaril.SSA.SSANesting.Typed.Thms
public import Silmaril.SSA.SSANesting.Hoist.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Reorder.Thms

/-! The nesting tree in Neel Krishnaswami's ordinary and lexical SSA calculi. -/

@[expose] public section

namespace SSA.Ord

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {D : P.KLab keep → Option (P.KLab keep)}

/-- Discard unreachable blocks and rederive the survivors on their least tree. -/
noncomputable def Iface.Der.renest (d : P.Der keep D Γ P.inpName L P.exitName none)
    (h : Flow.Rooted D) :
    P.Der (P.reachKeep keep) (P.flowOn (P.reachKeep keep)).nestingTree
      Γ P.inpName L P.exitName none :=
  let hn := Flow.nesting_of_isDer (Iface.isDer_reachPar (Iface.derives_iff.mp ⟨h, ⟨d⟩⟩))
  P.nestingDer hn.1 hn.2 Iface.reach_reachKeep

/-- Use the exact jump labels and free variables of the flattened blocks. -/
noncomputable def SRgn.renest (β : SRgn S Γ L) : SRgn S Γ L :=
  (β.blocksDer.renest β.rooted).sreg β.blocks

end SSA.Ord
