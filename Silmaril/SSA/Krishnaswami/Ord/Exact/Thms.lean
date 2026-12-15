module

public import Silmaril.SSA.Krishnaswami.Ord.Exact.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Exact.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Exact.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace Iface

variable {Γ L : Ctx S}

variable {P : Iface S Γ L} {jmp' : P.Node → Ctx S} {κ : ∀ n, Ren (jmp' n) (P.jmp n)}
  {keep : Lab P.N → Prop} {par : P.KLab keep → Option (P.KLab keep)}

theorem Der.reg_shrinkJTo (G : Prog P) (G' : Prog (P.shrinkJ jmp' κ))
    (hG : ∀ n, (G'.blk n).ren (κ n) (Ren.id _) = G.blk n)
    {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) (νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), νΓ' x = νΓ x) : (d.shrinkJTo νΓ' h).reg G' = d.reg G :=
  Der.proof_reg_shrinkJTo G G' hG d νΓ' h

/-- (R5) for `J`: `reg(D)` is the same region for the interfaces with fewer labels.  `G'` is the
program typed by them: `G` is its renaming along `κ`. -/
theorem Der.reg_shrinkJ (G : Prog P) (G' : Prog (P.shrinkJ jmp' κ))
    (hG : ∀ n, (G'.blk n).ren (κ n) (Ren.id _) = G.blk n)
    {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) : d.shrinkJ.reg G' = d.reg G :=
  Der.reg_shrinkJTo G G' hG d _ _

end Iface

namespace Prog

variable {Γ L : Ctx S} {P : Iface S Γ L} (G : Prog P)

/-- In `G.exact`, the `J` of every block is exactly the set of labels that occur in it. -/
theorem exact_exact : G.exact.Exact :=
  proof_exact_exact G

end Prog

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {par : P.KLab keep → Option (P.KLab keep)}

/-- (R5) for `J`: the derivation for the interfaces with exact labels has the same region. -/
theorem Der.reg_exact (G : Prog P) {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    {Ks : Ctx S} {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) :
    (d.shrinkJ (jmp' := G.occCtx) (κ := G.occRen)).reg G.exact = d.reg G :=
  Der.reg_shrinkJ G G.exact G.exact_blk d

end Iface

end SSA.Ord
