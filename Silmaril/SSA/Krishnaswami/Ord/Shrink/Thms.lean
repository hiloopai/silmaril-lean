module

public import Silmaril.SSA.Krishnaswami.Ord.Shrink.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Shrink.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Shrink.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace Iface

variable {Γ L : Ctx S}

variable {P : Iface S Γ L} {use' : P.Node → Ctx S} {ι : ∀ n, Ren (use' n) (P.use n)}
  {keep : Lab P.N → Prop} {par : P.KLab keep → Option (P.KLab keep)}

theorem Der.reg_shrinkTo (G : Prog P) (G' : Prog (P.shrink use' ι))
    (hG : ∀ n, (G'.blk n).ren (Ren.id _) (Ren.appLift (ent n) (ι n)) = G.blk n)
    {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) (νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), νΓ' x = νΓ x) : (d.shrinkTo νΓ' h).reg G' = d.reg G :=
  Der.proof_reg_shrinkTo G G' hG d νΓ' h

/-- (R5): `reg(D)` is the same region for the smaller interfaces.  `G'` is the program typed by
them: `G` is its renaming along `ι`. -/
theorem Der.reg_shrink (G : Prog P) (G' : Prog (P.shrink use' ι))
    (hG : ∀ n, (G'.blk n).ren (Ren.id _) (Ren.appLift (ent n) (ι n)) = G.blk n)
    {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) : d.shrink.reg G' = d.reg G :=
  Der.reg_shrinkTo G G' hG d _ _

end Iface

namespace Prog

variable {Γ L : Ctx S} {P : Iface S Γ L} (G : Prog P)

/-- In `Σ⁻` every block assumes only variables that are free in it. -/
theorem fv_exact (n : P.Node) ⦃A : S.Ty⦄ (c : Var (G.fvCtx n) A) :
    (G.fv.blk n).FV (Var.appR (ent n) c) :=
  proof_fv_exact G n c

end Prog

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {par : P.KLab keep → Option (P.KLab keep)}

/-- (R5): the derivation for `Σ⁻` has the same region. -/
theorem Der.reg_fv (G : Prog P) {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    {Ks : Ctx S} {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) :
    (d.shrink (use' := G.fvCtx) (ι := G.fvRen)).reg G.fv = d.reg G :=
  Der.reg_shrink G G.fv G.fv_blk d

end Iface

end SSA.Ord
