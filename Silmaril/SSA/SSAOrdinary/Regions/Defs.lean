module

public import Silmaril.SSA.Krishnaswami.Ord.Reorder.Thms

/-! # Reconstructing ordinary SSA on the reachable dominator tree

New compositions of Neel Krishnaswami's (D2), (R4), (R5) and (DC2).
See `NOTICES/KrishnaswamiSSA`, `notes/ssa.md` §§3.5, 4.2 and 4.4.
-/

@[expose] public section

namespace SSA.Ord

variable {S : Sig} {Γ L : Ctx S} (P : Iface S Γ L) (keep : Lab P.N → Prop)

/-- Immediate dominators on the reachable part of the declared graph. -/
noncomputable def Iface.domParents :
    P.KLab (P.reachKeep keep) → Option (P.KLab (P.reachKeep keep)) :=
  (Flow.exists_domTree (Iface.reach_reachKeep (P := P) (keep := keep))).choose

variable {P keep} {D : P.KLab keep → Option (P.KLab keep)}

/-- Rebuild a derivation on the dominator tree after pruning. -/
noncomputable def Iface.Der.onDominators (d : P.Der keep D Γ P.inpName L P.exitName none)
    (h : Flow.Rooted D) :
    P.Der (P.reachKeep keep) (P.domParents keep) Γ P.inpName L P.exitName none :=
  let hd : P.Derives _ _ := ⟨d.rooted_reachPar h, d.exists_der_reachPar h⟩
  let hi := (Flow.exists_domTree (Iface.reach_reachKeep (P := P) (keep := keep))).choose_spec
  Classical.choice (hd.domTree Iface.reach_reachKeep hi).2

/-- Flatten, restrict to actual jumps and free variables, prune, then rebind. -/
noncomputable def SRgn.domRegion (β : SRgn S Γ L) : SRgn S Γ L :=
  (β.blocksDer.onDominators β.rooted).sreg β.blocks

end SSA.Ord
