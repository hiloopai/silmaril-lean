module

public import Silmaril.SSA.Krishnaswami.Lex.WhereEqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Subst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Lexical SSA: substitution (ssa.md §2.3, (E2))

* `Rgn.subst`, `Rgn.tr_subst`: (E2)(a), `⟦[σ]r⟧ = ⟦r⟧[σ]` for a substitution of values.
* `Rgn.lsubst`, `Rgn.tr_lsubst`: (E2)(b), `⟦[σ]r⟧_K = ⟦r⟧_L[⟦σ⟧/k]` for a label substitution.
* `Rgn.Eqv` is closed under both, and under renaming of labels (ssa.md §2.4).

(E2)(c) is `Rgn.tr_lren`, proved before (b) as in ssa.md.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

theorem LTm.subst_lift_ren_wk {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} {A B : S.Ty}
    (t : LTm S (A :: Γ) L P) (σ : Subst Γ Δ) :
    (t.ren (Ren.wk (A := B)).lift).subst σ.lift.lift = (t.subst σ.lift).ren Ren.wk.lift := by
  rw [LTm.subst_ren, LTm.ren_subst, ← Subst.lift_renL, ← Subst.lift_renR]
  rfl

theorem LTm.subst_lift_lift_ren_wk {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} {A B C : S.Ty}
    (t : LTm S (B :: A :: Γ) L P) (σ : Subst Γ Δ) :
    (t.ren (Ren.wk (A := C)).lift.lift).subst σ.lift.lift.lift =
      (t.subst σ.lift.lift).ren Ren.wk.lift.lift := by
  rw [LTm.subst_ren, LTm.ren_subst, ← Subst.lift_renL, ← Subst.lift_renR, ← Subst.lift_renL,
    ← Subst.lift_renR]
  rfl

namespace Rgn

variable {Γ Δ : Ctx S} {K K' L N : Ctx S}

/-! ## Substitution of values -/

/-- Substitute values for the variables of a region. -/
def subst : {Γ Δ : Ctx S} → {L : Ctx S} → Rgn S Γ L → Subst Γ Δ → Rgn S Δ L
  | _, _, _, .br x a, σ => .br x (a.subst σ)
  | _, _, _, .let_ a r, σ => .let_ (a.subst σ) (r.subst σ.lift)
  | _, _, _, .letpair e r, σ => .letpair (e.subst σ) (r.subst σ.lift.lift)
  | _, _, _, .case e r s, σ => .case (e.subst σ) (r.subst σ.lift) (s.subst σ.lift)
  | _, _, _, .wh N r W, σ => .wh N (r.subst σ) fun _ x => (W x).subst σ.lift

/-- `[a/x]r`. -/
abbrev subst₁ {A : S.Ty} (r : Rgn S (A :: Γ) L) (a : Tm S .pure Γ A) : Rgn S Γ L :=
  r.subst ((Subst.id Γ).cons a)

/-! ## Label substitutions -/

/-- A label substitution `σ : K ⇝ K'`: for each label `ℓ(A)` of `K`, a region
`Γ, x : A ⊢ σ(ℓ) ▷ K'`. -/
abbrev LSubst (S : Sig) (Γ K K' : Ctx S) : Type := ∀ ⦃A : S.Ty⦄, Var K A → Rgn S (A :: Γ) K'

namespace LSubst

/-- A label substitution in a context with one more variable. -/
def wk {B : S.Ty} (σ : LSubst S Γ K K') : LSubst S (B :: Γ) K K' :=
  fun _ x => (σ x).ren Ren.wk.lift

/-- `σ' : K, N ⇝ K', N`: `σ` on `K`, weakened, and `ℓᵢ ↦ br ℓᵢ xᵢ` on `N`. -/
def up (N : Ctx S) (σ : LSubst S Γ K K') : LSubst S Γ (N ++ K) (N ++ K') :=
  fun A x => Var.appCases N (motive := fun _ => Rgn S (A :: Γ) (N ++ K'))
    (fun y => .br y.appL (.var .z)) (fun z => (σ z).lren (Ren.appR N)) x

/-- `⟦σ⟧ = ⟨λx. ⟦σ(ℓ)⟧⟩_{ℓ ∈ K}`, a `K`-record in stoup `k : ⟦K'⟧`. -/
def tr (σ : LSubst S Γ K K') : Lbl S Γ (lty K') (lty K) := rcd K fun _ x => .lam (σ x).tr

end LSubst

/-- `[σ]r`, [SSA] Figure 13. -/
def lsubst : {Γ : Ctx S} → {K K' : Ctx S} → Rgn S Γ K → LSubst S Γ K K' → Rgn S Γ K'
  | _, _, _, .br x a, σ => (σ x).subst₁ a
  | _, _, _, .let_ a r, σ => .let_ a (r.lsubst σ.wk)
  | _, _, _, .letpair e r, σ => .letpair e (r.lsubst σ.wk.wk)
  | _, _, _, .case e r s, σ => .case e (r.lsubst σ.wk) (s.lsubst σ.wk)
  | _, _, _, .wh N r W, σ =>
      .wh N (r.lsubst (σ.up N)) fun _ x => (W x).lsubst (σ.up N).wk

end Rgn

end SSA
