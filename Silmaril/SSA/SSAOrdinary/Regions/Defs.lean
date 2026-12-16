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

/-- Direct §4.1 translation. Jumps project from the stoup and cases bind
the selected payload. No continuation translation of values is needed. -/
def Tmr.direct {J : Ctx S} : {Γ : Ctx S} → Tmr S Γ J → Reg S Γ (lty J)
  | _, .br i v => .app (LTm.proj i .stoup) v.tm
  | _, .case v t u => .case v.tm t.direct u.direct
  | _, .abort v => .abort v.tm

/-- Translate a strict tree using lets, operations and a simultaneous fix. -/
def SRgn.direct : {Γ L : Ctx S} → SRgn S Γ L → Reg S Γ (lty L)
  | _, _, .tmr N t W =>
      .slet (LTm.cat N .stoup (LTm.whFix N fun _ i => (W i).direct)) t.direct
  | _, _, .let_ v r => .let_ v.tm r.direct
  | _, _, .pop p v r => .let_ (.pop p v.tm) r.direct
  | _, _, .eop f v r => .op f v.tm r.direct
  | _, _, .letpair v r => .letpair v.tm r.direct

end SSA.Ord
