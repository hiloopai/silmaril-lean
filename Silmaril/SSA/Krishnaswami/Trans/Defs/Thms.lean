module

public import Silmaril.SSA.Krishnaswami.Lab.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Defs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The translations between λ_iter and λ_lab (notes §4.2, §4.3)

* `D`: λ_lab to λ_iter.  A region with label record `L` becomes a term of type `|L|`; a label
  term of type `M` becomes a term with one more variable, of type `|M|`.
* `C`: λ_iter to λ_lab, a CPS translation with the continuation given as a region.
* `dispatch`: the region `d_L(v, t)` of proofs.md §2.2, which jumps to the block of `t` that the
  tag `v` selects.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-- The context of the translation of a term of computation type `P`: a label term gets one
more variable, of the erased type. -/
@[reducible]
def CTy.ext (Γ : Ctx S) : S.CTy → Ctx S
  | .lab M => M.erase :: Γ
  | .reg => Γ

namespace LTm

/-- The `D` clause for the stoup let, by cases on the computation type. -/
@[reducible]
def sletD {Γ : Ctx S} {L M : S.LTy} : (P : S.CTy) → Tm S .imp (P.ext Γ) M.erase →
    Tm S .imp (M.erase :: Γ) L.erase → Tm S .imp (P.ext Γ) L.erase
  | .lab _, s, t => .let_ s t.wk₁
  | .reg, r, t => .let_ r t

/-- `D_y⟦t⟧` and `D⟦r⟧` (notes §4.3). -/
def D : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P → Tm S .imp (P.ext Γ) L.erase
  | _, _, _, .stoup => .var .z
  | _, _, _, .fst t => (D t).substTop (.inl (.var .z))
  | _, _, _, .snd t => (D t).substTop (.inr (.var .z))
  | _, _, _, .pair t s => .case (.var .z) (D t).wk₁ (D s).wk₁
  | _, _, _, .top => .abort (.var .z)
  | Γ, _, _, .lam (A := A) r => D (Γ := A :: Γ) (P := .reg) r
  | _, _, _, .fix s t => .let_ (.iter (.var .z) (D t).wk₁) (D s).wk₁
  | _, _, _, .app t v => (D t).subst₁ v
  | _, _, _, .let_ v r => .let_ v.up (D r)
  | _, _, _, .op f v r => .let_ (.eop f v.up) (D r)
  | _, _, _, .letpair v r => .letpair v.up (D r)
  | _, _, _, .case v r₁ r₂ => .case v.up (D r₁) (D r₂)
  | _, _, _, .abort v => .abort v.up
  | _, _, P, .slet t u => sletD P (D u) (D t)

/-- `d_L(v, t)`: dispatch on the tag `v` into the label record `t` (proofs.md §2.2). -/
def dispatch {K₀ : S.LTy} : {Γ : Ctx S} → (L : S.LTy) → Tm S .pure Γ L.erase → Lbl S Γ K₀ L →
    Reg S Γ K₀
  | _, .arr _, v, t => .app t v
  | _, .prod L M, v, t =>
      .case v (dispatch L (.var .z) (.fst t.wk)) (dispatch M (.var .z) (.snd t.wk))
  | _, .top, v, _ => .abort v

end LTm

namespace Tm

/-- `C⟦a[ρ]⟧(x. r)`: the translation `C`, with a renaming accumulated so that the recursion is
structural.  `C` itself is the case of the identity renaming. -/
def Cren : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} → {L : S.LTy} → Tm S ε Γ A → Ren Γ Δ →
    Reg S (A :: Δ) L → Reg S Δ L
  | _, _, _, _, _, .var x, ρ, r => r.subst₁ (.var (ρ x))
  | _, _, _, _, _, .pop p a, ρ, r => Cren a ρ (.let_ (.pop p (.var .z)) r.wk₁)
  | _, _, _, _, _, .eop f a, ρ, r => Cren a ρ (.op f (.var .z) r.wk₁)
  | _, _, _, _, _, .let_ a b, ρ, r => Cren a ρ (Cren b ρ.lift r.wk₁)
  | _, _, _, _, _, .unit, _, r => r.subst₁ .unit
  | _, _, _, _, _, .pair a b, ρ, r =>
      Cren a ρ (Cren b (ρ.comp Ren.wk)
        (.let_ (.pair (.var (.s .z)) (.var .z)) (r.ren (Ren.wk.comp Ren.wk).lift)))
  | _, _, _, _, _, .letpair a b, ρ, r =>
      Cren a ρ (.letpair (.var .z)
        (Cren b (ρ.comp Ren.wk).lift.lift (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)))
  | _, _, _, _, _, .inl a, ρ, r => Cren a ρ (.let_ (.inl (.var .z)) r.wk₁)
  | _, _, _, _, _, .inr a, ρ, r => Cren a ρ (.let_ (.inr (.var .z)) r.wk₁)
  | _, _, _, _, _, .case a b c, ρ, r =>
      Cren a ρ (.slet (.lam r.wk₁)
        (.case (.var .z) (Cren b (ρ.comp Ren.wk).lift (.app .stoup (.var .z)))
          (Cren c (ρ.comp Ren.wk).lift (.app .stoup (.var .z)))))
  | _, _, _, _, _, .abort a, ρ, _ => Cren a ρ (.abort (.var .z))
  | _, _, _, _, _, .iter a b, ρ, r =>
      Cren a ρ (.app (.fix (.lam r.wk₁)
        (.lam (Cren b (ρ.comp Ren.wk).lift
          (.case (.var .z) (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z))))))
        (.var .z))

/-- `C⟦a⟧(x. r)` (notes §4.2). -/
abbrev C {ε : Eff} {Γ : Ctx S} {A : S.Ty} {L : S.LTy} (a : Tm S ε Γ A) (r : Reg S (A :: Γ) L) :
    Reg S Γ L :=
  a.Cren (Ren.id Γ) r

end Tm

end SSA
