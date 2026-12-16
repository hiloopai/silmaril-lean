module

public import Silmaril.SSA.Krishnaswami.Ord.DC3.Thms

/-! # The descendant condition in Neel Krishnaswami's (DC3)

See `NOTICES/KrishnaswamiSSA`, `notes/ssa.md` §4.4.
-/

@[expose] public section

namespace SSA.Ord.Iface

variable {S : Sig} {Γ L : Ctx S} (P : Iface S Γ L)

/-- A definition assumed by a strict descendant must survive thinning.
Parameters, inputs and the jump contexts are unchanged. -/
def RetainsBelow {bnd' : P.Node → Ctx S} (θ : ∀ n, Ren (bnd' n) (P.bnd n))
    {keep : Lab P.N → Prop} (D : P.KLab keep → Option (P.KLab keep)) : Prop :=
  ∀ p n, Flow.SAnc D p n → ∀ ⦃A : S.Ty⦄ (x : Var (P.use (n.map Subtype.val)) A)
    (y : Var (P.bnd (p.map Subtype.val)) A),
    P.useName _ x = .bnd _ y → ∃ z, θ _ z = y

end SSA.Ord.Iface
