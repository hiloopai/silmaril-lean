module

public import Silmaril.SSA.Krishnaswami.Complete.Rules.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Complete.Rules

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Rules.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open Tm

namespace Eqv

variable {Γ : Ctx S}

/-! ## Commuting conversions -/

/-- `case (case a {b; c}) {d; e} ≈ case a {case b {d; e}; case c {d; e}}`.  Uses the binding
rule for `case` and let-case. -/
theorem case_case {A B C D E : S.Ty} (a : Tm S .imp Γ (.sum A B))
    (b : Tm S .imp (A :: Γ) (.sum C D)) (c : Tm S .imp (B :: Γ) (.sum C D))
    (d : Tm S .imp (C :: Γ) E) (e : Tm S .imp (D :: Γ) E) :
    Eqv (case (case a b c) d e) (case a (case b d.wk₁ e.wk₁) (case c d.wk₁ e.wk₁)) :=
  proof_case_case a b c d e

/-- `let (x, y) = v; c ≈ c[π₁ v/x, π₂ v/y]` for pure `v`.  Uses the strong η-rule for pairs at a
pure scrutinee (`Eqv.letpair_eta_pure`) and pair-β. -/
theorem letpair_pure {A B C : S.Ty} (v : Tm S .pure Γ (.prod A B))
    (c : Tm S .imp (B :: A :: Γ) C) : Eqv (letpair v.up c) (c.subst₂ (pr₁ v) (pr₂ v)) :=
  proof_letpair_pure v c

end Eqv

namespace Tm

variable {Γ Δ : Ctx S} {A B : S.Ty}

@[tmnorm] theorem app_subst (e : Tm S .pure [A] B) (a : Tm S .imp Γ A) (σ : Subst Γ Δ) :
    (e.app a).subst σ = e.app (a.subst σ) := by
  simp only [app, tmnorm]

@[tmnorm] theorem app_ren (e : Tm S .pure [A] B) (a : Tm S .imp Γ A) (ρ : Ren Γ Δ) :
    (e.app a).ren ρ = e.app (a.ren ρ) := by
  simp only [app, tmnorm]

@[tmnorm] theorem app_inst {X : S.Ty} (e : Tm S .pure [A] B) (a : Tm S .imp [X] A)
    (v : Tm S .pure Γ X) : (e.app a).inst v = e.app (a.inst v) := by
  simp only [app, tmnorm]

end Tm

namespace Eqv

variable {Γ : Ctx S} {A B C : S.Ty}

theorem app_congr (e : Tm S .pure [A] B) {a a' : Tm S .imp Γ A} (h : Eqv a a') :
    Eqv (e.app a) (e.app a') :=
  .let_congr h (.refl _)

/-- Applying provably equal pure terms. -/
theorem app_congr_left {e e' : Tm S .pure [A] B} (h : PEqv e e') (a : Tm S .imp Γ A) :
    Eqv (e.app a) (e'.app a) :=
  .let_congr (.refl a) (PEqv.inst_congr h (.refl _))

/-- `let x = v; e⟨x⟩ ≈ e⟨v⟩` for pure `v`.  Uses let-β. -/
theorem app_pure (e : Tm S .pure [A] B) (v : Tm S .pure Γ A) :
    Eqv (e.app v.up) (e.inst v).up := by
  have h := Eqv.let_beta v (e.inst (.var .z)).up
  simpa only [Tm.app, tmnorm] using h

/-- `let x = a; x ≈ a`.  Uses let-η. -/
theorem app_var (a : Tm S .imp Γ A) : Eqv ((Tm.var .z : Tm S .pure [A] A).app a) a := by
  simpa only [Tm.app, tmnorm] using Eqv.let_eta a

/-- `let y = (let x = a; e⟨x⟩); c ≈ let x = a; c[e⟨x⟩/y]`.  Uses let-assoc and let-β. -/
theorem let_app (e : Tm S .pure [A] B) (a : Tm S .imp Γ A) (c : Tm S .imp (B :: Γ) C) :
    Eqv (let_ (e.app a) c) (let_ a (c.substTop (e.inst (.var .z)))) :=
  (Eqv.let_assoc a _ c).trans (.let_congr (.refl a) (let_pure_wk₁ _ c))

/-- `let y = (let x = a; b); e⟨y⟩ ≈ let x = a; let y = b; e⟨y⟩`.  Uses let-assoc. -/
theorem app_let {X : S.Ty} (e : Tm S .pure [A] B) (a : Tm S .imp Γ X) (b : Tm S .imp (X :: Γ) A) :
    Eqv (e.app (let_ a b)) (let_ a (e.app b)) := by
  have h := Eqv.let_assoc a b (e.inst (.var .z)).up
  simpa only [Tm.app, tmnorm] using h

/-- `e'⟨e⟨a⟩⟩`: two applications compose.  Uses let-assoc and let-β. -/
theorem app_app {D : S.Ty} (e' : Tm S .pure [B] D) (e : Tm S .pure [A] B) (a : Tm S .imp Γ A) :
    Eqv (e'.app (e.app a)) ((e'.inst e).app a) := by
  have h := let_app e a (e'.inst (.var .z)).up
  simpa only [Tm.app, tmnorm] using h

end Eqv

end SSA
