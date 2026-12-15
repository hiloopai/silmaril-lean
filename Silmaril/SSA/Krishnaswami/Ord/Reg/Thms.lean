module

public import Silmaril.SSA.Krishnaswami.Ord.Dominance.Thms
public import Silmaril.SSA.Krishnaswami.Lex.Lets.Thms
public import Silmaril.SSA.Krishnaswami.Lex.Back.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Reg.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# From ordinary SSA to strict regions (ssa.md §4.1)

`Tmr.rgn` reads a terminator as a region and `Blk.lets` reads the bindings of a block as a
sequence of lets, so that the block `β` is `β.lets; β.tmr`.  `Iface.Der.reg` is `reg(D)`: the
block of the root, with a where-block around its terminator that declares the children.

(R1), that `reg(D)` is well typed, is the type of `Der.reg`: for `Σ | Γ; K ⊢ D` with root
`ℓ(x : A)` it is a region in the scope `Γ, x : A` with the labels `K`.  That it is a strict region
is `Der.reg_isStrict`, in `SSA/Ord/Strict.lean`, where strict regions are defined.
-/

@[expose] public section

namespace SSA.Ord

variable {S : Sig}

/-- A terminator as a region. -/
def Tmr.rgn {J : Ctx S} : {Γ : Ctx S} → Tmr S Γ J → Rgn S Γ J
  | _, .br ℓ v => .br ℓ v.tm
  | _, .case v τ₁ τ₂ => .case v.tm τ₁.rgn τ₂.rgn
  | _, .abort v => Rgn.abort v.tm

/-- The bindings of a block, as a sequence of lets. -/
def Blk.lets : {Γ Δ J : Ctx S} → Blk S Γ Δ J → Lets S Γ (ext Γ Δ)
  | _, _, _, .end_ _ => .nil
  | _, _, _, .let_ v β => .let_ v.tm β.lets
  | _, _, _, .pop p v β => .let_ (Tm.pop p v.tm) β.lets
  | _, _, _, .eop f v β => .let_ (Tm.eop f v.tm.up) β.lets
  | _, _, _, .letpair v β => .letpair v.tm β.lets

/-- A block as a region: its bindings, then its terminator. -/
def Blk.rgn {Γ Δ J : Ctx S} (β : Blk S Γ Δ J) : Rgn S Γ J := β.lets.plug β.tmr.rgn

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {par : P.KLab keep → Option (P.KLab keep)}

/-- `reg(D)` (ssa.md §4.1): for `D = ℓ{D₁, …, Dₘ}` with `G(ℓ) = e; τ`,

    reg(D) = e; (τ where (ℓᵢ(xᵢ) : {reg(Dᵢ)},)ᵢ).

The block is taken from `G` and put in the scope and the labels of the derivation by the maps
`ρ` and `κ` of the rule dom. -/
def Der.reg (G : Prog P) : {Γs : Ctx S} → {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} →
    {Ks : Ctx S} → {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} → {n : Option (P.KLab keep)} →
    P.Der keep par Γs νΓ Ks νK n → Rgn S (ent (n.map Subtype.val) ++ Γs) Ks
  | _, _, _, _, _, .dom n C _ _ _ _ _ ρ _ κ _ sub =>
      let β := (G.blk (n.map Subtype.val)).ren κ (Ren.appLift _ ρ)
      β.lets.plug (.wh C β.tmr.rgn fun _ c => (sub c).reg G)

end Iface

end SSA.Ord
