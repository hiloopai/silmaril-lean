module

public import Silmaril.SSA.SSAOrdinary.Regions.Defs
public import Silmaril.SSA.SSAOrdinary.Paper.Thms
import Silmaril.SSA.SSAReorder.Thms
import Silmaril.Proofs.SSA.SSAOrdinary.Regions

/-! # From exact jumps to the ordinary SSA round trips -/

public section

namespace SSA.Ord

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {D : P.KLab keep → Option (P.KLab keep)}

/-- Exact successors are the global names of labels used by the terminator.
This also works when multiple local labels have the same name. -/
theorem Prog.exact_jump (G : Prog P) (n : P.Node) {A : S.Ty} (y : P.LabName A) :
    ⟨A, y⟩ ∈ G.exactIface.flow.jump n ↔
      ∃ i, (G.blk n).Occ i ∧ P.jmpName n i = y :=
  RegionProofs.exact_jump G n y

theorem SRgn.blocks_exact (β : SRgn S Γ L) : β.blocks.Exact :=
  β.prog.exact_fv_exact

theorem Iface.domParents_spec (b : P.KLab (P.reachKeep keep)) :
    (P.flowOn (P.reachKeep keep)).IsIdom (P.domParents keep b) b :=
  (Flow.exists_domTree (Iface.reach_reachKeep (P := P) (keep := keep))).choose_spec b

theorem Iface.Der.reg_onDominators (G : Prog P) (d : P.Der keep D Γ P.inpName L P.exitName none)
    (h : Flow.Rooted D) : Rgn.Eqv ((d.onDominators h).reg G) (d.reg G) :=
  RegionProofs.reg_onDominators G d h

theorem SRgn.domRegion_eqv (β : SRgn S Γ L) : Rgn.Eqv β.domRegion.rgn β.rgn :=
  RegionProofs.domRegion_eqv β

/-- The ordinary-to-ordinary round trip also works with unreachable blocks. -/
theorem Iface.Der.strict_domRegion (G : Prog P) (d : P.Der keep D Γ P.inpName L P.exitName none) :
    Rgn.Eqv (d.reg G).strict.domRegion.rgn (d.reg G) :=
  (d.reg G).strict.domRegion_eqv.trans (d.reg G).strict_eqv

/-- §4.2. On the original erasure tree the reconstructed region is
literally the strictification. On the pruned dominator tree it is equivalent. -/
theorem back_ordinary {K : S.LTy} (r : Reg S Γ K) :
    LEqv ((r.backRgn.strict.blocksDer.reg r.backRgn.strict.blocks).tr.ssubst (LTm.flat K)) r := by
  rw [SRgn.reg_blocksDer]
  exact (LEqv.ssubst r.backRgn.strict_eqv (.refl _)).trans (LTm.tr_back r)

theorem back_dominators {K : S.LTy} (r : Reg S Γ K) :
    LEqv (r.backRgn.strict.domRegion.rgn.tr.ssubst (LTm.flat K)) r :=
  (LEqv.ssubst (r.backRgn.strict.domRegion_eqv.trans r.backRgn.strict_eqv)
    (.refl _)).trans (LTm.tr_back r)

/-- The direct clauses of §4.1 compute the same label term up to label equality. -/
theorem Tmr.tr_direct (τ : Tmr S Γ L) : LEqv τ.rgn.tr τ.direct :=
  RegionProofs.tr_tmr τ

theorem SRgn.tr_direct (r : SRgn S Γ L) : LEqv r.rgn.tr r.direct :=
  RegionProofs.tr_strict r

/-- Transfer well-formedness to the renamed program on the mapped tree.
The direction matters if the two local interfaces contain unused permissions. -/
theorem Prog.Reorder.derives_pull {Q : Iface S Γ L} {G : Prog P} {H : Prog Q} (w : G.Reorder H)
    {T : TLab Q.N → Option (TLab Q.N)} (h : Q.Derives (fun _ => True) T) :
    P.Derives (fun _ => True) (mapPar w.f w.g T) :=
  RegionProofs.derives_pull w h

/-- From a label term through the printed rules, exact ordinary blocks and
reachable dominators, back by the direct translation of §4.1. -/
theorem Paper.back_dominators {K : S.LTy} (r : Reg S Γ K) (keepCases := true) :
    LEqv ((Paper.strict r.backRgn keepCases).domRegion.direct.ssubst (LTm.flat K)) r :=
  let β := Paper.strict r.backRgn keepCases
  (LEqv.ssubst_left (β.domRegion.tr_direct.symm.trans
    (β.domRegion_eqv.trans (Paper.strict_eqv _ _))) _).trans (LTm.tr_back r)

end SSA.Ord
