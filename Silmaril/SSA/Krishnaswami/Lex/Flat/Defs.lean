module

public import Silmaril.SSA.Krishnaswami.Lex.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Flat.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Leaves of a label type, `flat` and `unflat` (ssa.md §2.8, "Paths")

A *leaf* of a label type `L` is a path to an `A ⇒ R` in it.  `leaves L` is the label context
`L̂ = leaves(k : L)`, with one label for each leaf of `L`, in order; a leaf of `L` whose end is
`A ⇒ R` is a label `Var (leaves L) A`.  Since label contexts have the most recent label at the
head, `leaves (L & M) = leaves M ++ leaves L`: the leaves `l·p` are the labels `Var.appR _ p`
and the leaves `r·p` are the labels `p.appL`.

* `LTm.leaf p t` is `p(t)`, the projection of `t : L` along the leaf `p`.
* `LTm.flat L` is `flat_L = ⟨p(k)⟩_p`, an `L̂`-record in stoup `k : L`.
* `LTm.unflat L` is `unflat_L : L`, in stoup `k : ⟦L̂⟧`.

(Flat) is `LEqv.leaf_unflat`, `LEqv.leaf_ext`, `LEqv.unflat_flat` and `LEqv.flat_unflat`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-- `L̂ = leaves(k : L)`: the label context with one label for each leaf of `L`, in order. -/
@[reducible]
def leaves : S.LTy → Ctx S
  | .arr A => [A]
  | .prod L M => leaves M ++ leaves L
  | .top => []

open LTm

namespace LTm

variable {Γ Δ : Ctx S} {L L₀ : S.LTy}

/-- `p(t)`: the projection of the label term `t : M` along the leaf `p` of `M`.
`•(t) = t`, `(l·p)(t) = p(fst t)` and `(r·p)(t) = p(snd t)`. -/
def leaf : {M : S.LTy} → {A : S.Ty} → Var (leaves M) A → Lbl S Γ L M → Lbl S Γ L (.arr A)
  | .arr _, _, .z, t => t
  | .arr _, _, .s x, _ => nomatch x
  | .prod _ M₂, A, x, t =>
      Var.appCases (leaves M₂) (motive := fun _ => Lbl S Γ L (.arr A))
        (fun y => leaf y (snd t)) (fun y => leaf y (fst t)) x
  | .top, _, x, _ => nomatch x

/-- `(r·p)(t) = p(snd t)`. -/
theorem leaf_appL {M₁ M₂ : S.LTy} {A : S.Ty} (y : Var (leaves M₂) A)
    (t : Lbl S Γ L (.prod M₁ M₂)) : leaf (M := .prod M₁ M₂) y.appL t = leaf y (snd t) :=
  Var.appCases_appL (motive := fun _ => Lbl S Γ L (.arr A)) _ _ y

/-- `(l·p)(t) = p(fst t)`. -/
theorem leaf_appR {M₁ M₂ : S.LTy} {A : S.Ty} (y : Var (leaves M₁) A)
    (t : Lbl S Γ L (.prod M₁ M₂)) :
    leaf (M := .prod M₁ M₂) (Var.appR (leaves M₂) y) t = leaf y (fst t) :=
  Var.appCases_appR (leaves M₂) (motive := fun _ => Lbl S Γ L (.arr A)) _ _ y

/-- `flat_L = ⟨p(k)⟩_p`, an `L̂`-record in stoup `k : L`. -/
def flat (L : S.LTy) : Lbl S Γ L (lty (leaves L)) :=
  rcd (leaves L) fun _ x => leaf x stoup

/-- `unflat_L : L`, in stoup `k : ⟦L̂⟧`:  `unflat_⊤ = ⟨⟩`, `unflat_{A ⇒ R} = π_•(k)` and
`unflat_{L & M} = ⟨unflat_L[k|_l / k], unflat_M[k|_r / k]⟩`. -/
def unflat : (L : S.LTy) → Lbl S Γ (lty (leaves L)) L
  | .arr _ => proj .z stoup
  | .prod L M =>
      pair ((unflat L).ssubst (rstr (Ren.appR (leaves M)) stoup))
        ((unflat M).ssubst (rstr Ren.appL stoup))
  | .top => top

end LTm

end SSA
