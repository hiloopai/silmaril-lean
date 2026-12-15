module

public import Silmaril.SSA.Krishnaswami.Ord.Reorder.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Reorder.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Reorder.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace Iface

section Pull

variable {Γ L : Ctx S} {P : Iface S Γ L} {N' : Ctx S}
  {f : ∀ ⦃A : S.Ty⦄, Var N' A → Var P.N A} {g : ∀ ⦃A : S.Ty⦄, Var P.N A → Var N' A}
  {use' jmp' : Option (Lab N') → Ctx S}
  {un : ∀ (n : Option (Lab N')) ⦃A : S.Ty⦄, Var (use' n) A →
    GVar Γ N' (fun n => P.bnd (mapNode f n)) A}
  {jn : ∀ (n : Option (Lab N')) ⦃A : S.Ty⦄, Var (jmp' n) A → GLab N' L A}

variable {hb : ∀ n : Option (Lab N'), P.bnd (mapNode f n) = P.bnd (mapNode f n)}

variable (fg : ∀ ⦃A : S.Ty⦄ (x : Var P.N A), f (g x) = x)
  (gf : ∀ ⦃A : S.Ty⦄ (x : Var N' A), g (f x) = x)
  (ρu : ∀ n, Ren (P.use (mapNode f n)) (use' n))
  (hu : ∀ n ⦃A : S.Ty⦄ (x : Var (P.use (mapNode f n)) A),
    GVar.relab f hb (un n (ρu n x)) = P.useName (mapNode f n) x)
  (κj : ∀ n, Ren (P.jmp (mapNode f n)) (jmp' n))
  (hj : ∀ n ⦃A : S.Ty⦄ (x : Var (P.jmp (mapNode f n)) A),
    GLab.relab f (jn n (κj n x)) = P.jmpName (mapNode f n) x)
  {par' : TLab N' → Option (TLab N')}

/-- The derivation for `P` has the same region: `reg` does not mention the names of the labels.
(The two regions are typed in `ent n ++ Γs` for corresponding nodes `n`, which are the same scope
for `main` and for each block; hence `HEq`.) -/
theorem Der.reg_pull (G : Prog P) (G' : Prog (P.pulled f use' jmp' un jn))
    (hG : ∀ n, HEq (G'.blk n) ((G.blk (mapNode f n)).ren (κj n) (Ren.appLift _ (ρu n))))
    {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → (P.pulled f use' jmp' un jn).VarName A}
    {Ks : Ctx S} {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → (P.pulled f use' jmp' un jn).LabName A}
    {n : Option ((P.pulled f use' jmp' un jn).KLab fun _ => True)}
    (d : (P.pulled f use' jmp' un jn).Der (fun _ => True) par' Γs νΓ Ks νK n)
    (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A)
    (hν : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν x = GVar.relab f hb (νΓ x))
    (μ : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A)
    (hμ : ∀ ⦃A : S.Ty⦄ (x : Var Ks A), μ x = GLab.relab f (νK x)) :
    HEq ((d.pull fg gf ρu hu κj hj ν hν μ hμ).reg G) (d.reg G') :=
  Der.proof_reg_pull fg gf ρu hu κj hj G G' hG d ν hν μ hμ

end Pull

end Iface

/-- (R3) across a reordering, ssa.md §4.2: if `G'` is `G` with its blocks in another order, then
dominance derivations `Σ | Γ; L ⊢ D` for `G` and `Σ' | Γ; L ⊢ D'` for `G'`, over any two trees, have
`reg(D) ≈ reg(D')`. -/
theorem Prog.Reorder.reg_eqv {Γ L : Ctx S} {P P' : Iface S Γ L} {G : Prog P} {G' : Prog P'}
    (h : G.Reorder G') {par : P.KLab (fun _ => True) → Option (P.KLab fun _ => True)}
    {par' : P'.KLab (fun _ => True) → Option (P'.KLab fun _ => True)}
    (hroot : Rooted par) (hroot' : Rooted par')
    (d : P.Der (fun _ => True) par Γ P.inpName L P.exitName none)
    (d' : P'.Der (fun _ => True) par' Γ P'.inpName L P'.exitName none) :
    Rgn.Eqv (d.reg G) (d'.reg G') :=
  proof_reg_eqv_of_fields G P'.N P'.use P'.bnd P'.jmp P'.useName P'.jmpName G' h.f h.g h.fg h.gf h.bnd
    h.use h.useName h.jmp h.jmpName h.blk hroot hroot' d d'

namespace SRgn

variable {Γ L : Ctx S}

/-- ssa.md §4.2: "strict regions with the same blocks are equal: if `Γ ⊢ β ▷ L` and `Γ ⊢ β' ▷ L` are
strict regions with the same erasure up to the order of blocks, and their typings give every
bound variable the same type, then `β ≈ β'`".

The hypothesis is `Prog.Reorder` between the blocks of `β` and of `β'`, which are their erasures
with each `J` exact and each `Γ'` restricted to the free variables of its block.  "The trees `D_β`
and `D_β'` are derivations for the same program with the same shrunk interfaces, so (R3) of §4.3
gives `reg(D_β) ≈ reg(D_β')`". -/
theorem eqv_of_reorder (β β' : SRgn S Γ L) (h : β.blocks.Reorder β'.blocks) :
    Rgn.Eqv β.rgn β'.rgn := by
  rw [← β.reg_blocksDer, ← β'.reg_blocksDer]
  exact h.reg_eqv β.rooted β'.rooted _ _

end SRgn

end SSA.Ord
