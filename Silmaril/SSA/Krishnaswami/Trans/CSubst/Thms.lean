module

public import Silmaril.SSA.Krishnaswami.Trans.CSubst.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Trans.CSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/CSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace LTm

variable {Γ Γ' Δ Θ : Ctx S} {L : S.LTy} {P : S.CTy} {A B C : S.Ty}

theorem ren_wk_lift_lift_subst (e : LTm S (C :: B :: Γ) L P) (v : Tm S .pure Γ A) :
    (e.ren Ren.wk.lift.lift).subst ((Subst.id Γ).cons v).lift.lift = e :=
  proof_ren_wk_lift_lift_subst e v

theorem let_wk₁_subst₁ (w : Tm S .pure (A :: Γ) B) (r : Reg S (B :: Γ) L) (v : Tm S .pure Γ A) :
    (LTm.let_ w r.wk₁).subst₁ v = .let_ (w.subst₁ v) r :=
  proof_let_wk₁_subst₁ w r v

theorem op_wk₁_subst₁ (f : S.EOp) (r : Reg S (S.etrg f :: Γ) L) (v : Tm S .pure Γ (S.esrc f)) :
    (LTm.op f (.var .z) r.wk₁).subst₁ v = .op f v r := by
  simp only [subst₁, LTm.subst, wk₁_subst_cons_id_lift, Tm.subst, Subst.cons, Tm.up_pure]

theorem case_wk₁_subst₁ (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L)
    (v : Tm S .pure Γ (.sum A B)) :
    (LTm.case (.var .z) r₁.wk₁ r₂.wk₁).subst₁ v = .case v r₁ r₂ :=
  proof_case_wk₁_subst₁ r₁ r₂ v

theorem letpair_wk_subst₁ (r : Reg S (B :: A :: Γ) L) (v : Tm S .pure Γ (.prod A B)) :
    (LTm.letpair (.var .z) (r.ren Ren.wk.lift.lift)).subst₁ v = .letpair v r := by
  simp only [subst₁, LTm.subst, ren_wk_lift_lift_subst, Tm.subst, Subst.cons, Tm.up_pure]

theorem abort_var_subst₁ (v : Tm S .pure Γ .zero) :
    (LTm.abort (L := L) (.var .z)).subst₁ v = .abort v :=
  proof_abort_var_subst₁ v

/-- A renaming under a binder followed by a substitution under the binder, when the two commute
below the binder. -/
theorem ren_lift_subst_lift (r : LTm S (A :: Γ) L P) {ρ : Ren Γ Δ} {σ : Subst Δ Θ}
    {τ : Subst Γ Γ'} {ρ' : Ren Γ' Θ} (h : Subst.renL ρ σ = Subst.renR τ ρ') :
    (r.ren ρ.lift).subst σ.lift = (r.subst τ.lift).ren ρ'.lift :=
  proof_ren_lift_subst_lift r h

theorem wk₁_subst_lift_lift (r : LTm S (A :: Γ) L P) (σ : Subst Γ Δ) :
    (r.wk₁ (C := B)).subst σ.lift.lift = (r.subst σ.lift).wk₁ :=
  proof_wk₁_subst_lift_lift r σ

theorem let_pair_subst₁_subst₁ (r : Reg S (.prod A B :: Γ) L) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) :
    ((LTm.let_ (.pair (.var (.s .z)) (.var .z)) (r.ren (Ren.wk.comp Ren.wk).lift)).subst₁
      w.wk).subst₁ v = .let_ (.pair v w) r :=
  proof_let_pair_subst₁_subst₁ r v w

theorem letpair_subst₁_subst₁ (r : Reg S (C :: Γ) L) (v : Tm S .pure Γ (.prod A B))
    (w : Tm S .pure (B :: A :: Γ) C) :
    (LTm.letpair (.var .z) ((r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift).subst₁
      (w.ren Ren.wk.lift.lift))).subst₁ v
      = .letpair v ((r.ren (Ren.wk.comp Ren.wk).lift).subst₁ w) :=
  proof_letpair_subst₁_subst₁ r v w

end LTm

namespace LEqv

variable {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} {A B C : S.Ty}

open LTm

/-! ## Value eliminations commute with substitution into a region -/

/-- `(λx. r)(x) = r`, with the abstraction weakened. -/
theorem app_lam_wk (r : Reg S (A :: Γ) L) : LEqv (.app (LTm.lam r).wk (.var .z)) r :=
  (LEqv.arr_beta _ _).trans (.of_eq (wk₁_subst₁_var r))

/-- `abort v = r[abort v/z]`. -/
theorem abort_subst₁ (r : Reg S (C :: Γ) L) (v : Tm S .pure Γ .zero) :
    LEqv (.abort v) (r.subst₁ (.abort v)) :=
  proof_abort_subst₁ r v

/-- `case v {ιl x. r[w₁/z]; ιr y. r[w₂/z]} = r[case v {ιl x. w₁; ιr y. w₂}/z]`. -/
theorem case_subst₁ (r : Reg S (C :: Γ) L) (v : Tm S .pure Γ (.sum A B))
    (w₁ : Tm S .pure (A :: Γ) C) (w₂ : Tm S .pure (B :: Γ) C) :
    LEqv (.case v (r.wk₁.subst₁ w₁) (r.wk₁.subst₁ w₂)) (r.subst₁ (.case v w₁ w₂)) :=
  proof_case_subst₁ r v w₁ w₂

/-- `let (x, y) = v; r[w/z] = r[(let (x, y) = v; w)/z]`. -/
theorem letpair_subst₁ (r : Reg S (C :: Γ) L) (v : Tm S .pure Γ (.prod A B))
    (w : Tm S .pure (B :: A :: Γ) C) :
    LEqv (.letpair v ((r.ren (Ren.wk.comp Ren.wk).lift).subst₁ w)) (r.subst₁ (.letpair v w)) :=
  proof_letpair_subst₁ r v w

end LEqv

namespace Tm

variable {Γ Γ' Δ Θ : Ctx S} {A B C : S.Ty} {L : S.LTy} {ε : Eff}

open LTm

/-! ## `Cren` and renaming -/

/-- Renaming the term is absorbed by the renaming of `Cren`:
`C⟦a[ρ'][ρ]⟧(x. r) ≡ C⟦a[ρ' ; ρ]⟧(x. r)`. -/
theorem Cren_ren : {ε : Eff} → {Γ Γ' Δ : Ctx S} → {A : S.Ty} → {L : S.LTy} →
    (a : Tm S ε Γ A) → (ρ' : Ren Γ Γ') → (ρ : Ren Γ' Δ) → (r : Reg S (A :: Δ) L) →
    (a.ren ρ').Cren ρ r = a.Cren (ρ'.comp ρ) r :=
  proof_Cren_ren

/-- `C⟦a⟧(x. r)` at a renaming is `C` of the renamed term. -/
theorem Cren_eq_C (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    a.Cren ρ r = (a.ren ρ).C r :=
  (Cren_ren a ρ (Ren.id Δ) r).symm

/-- Renaming the result goes into the renaming and the continuation:
`(C⟦a[ρ]⟧(x. r))[ρ'] ≡ C⟦a[ρ ; ρ']⟧(x. r[ρ'])`. -/
theorem ren_Cren : {ε : Eff} → {Γ Δ Θ : Ctx S} → {A : S.Ty} → {L : S.LTy} →
    (a : Tm S ε Γ A) → (ρ : Ren Γ Δ) → (r : Reg S (A :: Δ) L) → (ρ' : Ren Δ Θ) →
    (a.Cren ρ r).ren ρ' = a.Cren (ρ.comp ρ') (r.ren ρ'.lift) :=
  proof_ren_Cren

/-- Subsumption does not change the translation. -/
theorem Cren_up {ε : Eff} : {Γ Δ : Ctx S} → {A : S.Ty} → {L : S.LTy} →
    (a : Tm S .pure Γ A) → (ρ : Ren Γ Δ) → (r : Reg S (A :: Δ) L) →
    (a.up (ε := ε)).Cren ρ r = a.Cren ρ r :=
  @proof_Cren_up S ε

theorem LoopBody_ren (b : Tm S ε (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (LoopBody b ρ).ren ρ' = LoopBody b (ρ.comp ρ') := by
  simp only [LoopBody, LTm.ren, ren_Cren, Tm.ren, Ren.lift_z, ← Ren.lift_comp]

theorem LoopBody_tm_ren (b : Tm S ε (A :: Γ) (.sum B A)) (ρ' : Ren Γ Γ') (ρ : Ren Γ' Δ) :
    LoopBody (b.ren ρ'.lift) ρ = LoopBody b (ρ'.comp ρ) := by
  simp only [LoopBody, Cren_ren, ← Ren.lift_comp]

theorem Loop_ren (b : Tm S ε (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ) (r : Reg S (B :: Δ) L)
    (ρ' : Ren Δ Θ) : (Loop b ρ r).ren ρ' = Loop b (ρ.comp ρ') (r.ren ρ'.lift) := by
  simp only [Loop, LTm.ren, LoopBody_ren]

theorem Loop_tm_ren (b : Tm S ε (A :: Γ) (.sum B A)) (ρ' : Ren Γ Γ') (ρ : Ren Γ' Δ)
    (r : Reg S (B :: Δ) L) : Loop (b.ren ρ'.lift) ρ r = Loop b (ρ'.comp ρ) r := by
  simp only [Loop, LoopBody_tm_ren]

/-- `C⟦iter a {ιr x : b}⟧(y. r) ≡ C⟦a⟧(x₀. Loop(b; y. r)(x₀))`. -/
theorem Cren_iter (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ)
    (r : Reg S (B :: Δ) L) :
    (Tm.iter a b).Cren ρ r = a.Cren ρ (.app (Loop b ρ r).wk (.var .z)) := by
  simp only [Tm.Cren, LTm.wk, Loop_ren]
  rfl

/-! ## 6.1(c) with the branches weakened as a whole -/

/-- proofs.md 6.1(c), with the translated branches weakened by the variable that holds the
scrutinee. -/
theorem Cren_case' (a : Tm S ε Γ (.sum A B)) (b : Tm S ε (A :: Γ) C) (c : Tm S ε (B :: Γ) C)
    (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    LEqv ((Tm.case a b c).Cren ρ r)
      (a.Cren ρ (.case (.var .z) (b.Cren ρ.lift r.wk₁).wk₁ (c.Cren ρ.lift r.wk₁).wk₁)) :=
  proof_Cren_case' a b c ρ r

/-! ## 6.2: `C` on pure terms -/

/-- proofs.md 6.2: `C⟦a⟧(x. r) = r[a/x]` for pure `a`. -/
theorem Cren_pure : {Γ Δ : Ctx S} → {A : S.Ty} → {L : S.LTy} → (a : Tm S .pure Γ A) →
    (ρ : Ren Γ Δ) → (r : Reg S (A :: Δ) L) → LEqv (a.Cren ρ r) (r.subst₁ (a.ren ρ)) :=
  proof_Cren_pure

/-- proofs.md 6.2 for `C`: `C⟦a⟧(x. r) = r[a/x]` for pure `a`. -/
theorem C_pure (a : Tm S .pure Γ A) (r : Reg S (A :: Γ) L) : LEqv (a.C r) (r.subst₁ a) := by
  simpa only [Tm.ren_id] using Cren_pure a (Ren.id Γ) r

/-- proofs.md 6.2 for a pure term used at any effect. -/
theorem Cren_up_pure (a : Tm S .pure Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    LEqv ((a.up (ε := ε)).Cren ρ r) (r.subst₁ (a.ren ρ)) :=
  proof_Cren_up_pure a ρ r

/-! ## 6.3: `C` and substitution of values -/

/-- proofs.md 6.3 in the form in which the induction goes through:
`(C⟦b[ρ]⟧(y. r))[σ] = C⟦b[τ][ρ']⟧(y. r[σ])` whenever `ρ ; σ = τ ; ρ'`. -/
theorem Cren_subst_gen : {ε : Eff} → {Γ Γ' Δ Θ : Ctx S} → {B : S.Ty} → {L : S.LTy} →
    (b : Tm S ε Γ B) → (ρ : Ren Γ Δ) → (σ : Subst Δ Θ) → (r : Reg S (B :: Δ) L) →
    (ρ' : Ren Γ' Θ) → (τ : Subst Γ Γ') → Subst.renL ρ σ = Subst.renR τ ρ' →
    LEqv ((b.Cren ρ r).subst σ) ((b.subst τ).Cren ρ' (r.subst σ.lift)) :=
  proof_Cren_subst_gen

variable {A' : S.Ty}

/-- proofs.md 6.3 for simultaneous substitutions: `(C⟦b[ρ]⟧(y. r))[σ] = C⟦b[ρ][σ]⟧(y. r[σ])`. -/
theorem Cren_subst (b : Tm S ε Γ B) (ρ : Ren Γ Δ) (σ : Subst Δ Θ) (r : Reg S (B :: Δ) L) :
    LEqv ((b.Cren ρ r).subst σ) ((b.subst (Subst.renL ρ σ)).C (r.subst σ.lift)) :=
  Cren_subst_gen b ρ σ r (Ren.id Θ) _ (by funext A x; simp [Subst.renR])

/-- proofs.md 6.3 for `C` and simultaneous substitutions: `(C⟦b⟧(y. r))[σ] = C⟦[σ]b⟧(y. r[σ])`. -/
theorem C_subst (b : Tm S ε Γ B) (σ : Subst Γ Δ) (r : Reg S (B :: Γ) L) :
    LEqv ((b.C r).subst σ) ((b.subst σ).C (r.subst σ.lift)) :=
  Cren_subst b (Ren.id Γ) σ r

/-- proofs.md 6.3: `(C⟦b⟧(y. r))[v/x] = C⟦[v/x]b⟧(y. r[v/x])`. -/
theorem C_subst₁ (b : Tm S ε (A :: Γ) B) (v : Tm S .pure Γ A) (r : Reg S (B :: A :: Γ) L) :
    LEqv ((b.C r).subst₁ v) ((b.subst₁ v).C (r.subst ((Subst.id Γ).cons v).lift)) :=
  C_subst b _ r

/-- proofs.md 6.3, second statement: if `x` is not free in `r` then
`(C⟦b⟧(y. r))[v/x] = C⟦[v/x]b⟧(y. r)`. -/
theorem C_wk₁_subst₁ (b : Tm S ε (A :: Γ) B) (v : Tm S .pure Γ A) (r : Reg S (B :: Γ) L) :
    LEqv ((b.C r.wk₁).subst₁ v) ((b.subst₁ v).C r) := by
  simpa only [wk₁_subst_cons_id_lift] using C_subst₁ b v r.wk₁

/-- proofs.md 6.3 for `substTop`: `(C⟦b⟧(y. r))[h/x'] = C⟦[h/x']b⟧(y. r[h/x'])`. -/
theorem C_substTop (b : Tm S ε (A' :: Γ) B) (h : Tm S .pure (A :: Γ) A')
    (r : Reg S (B :: A' :: Γ) L) :
    LEqv ((b.C r).substTop h) ((b.substTop h).C (r.subst (Subst.wk.cons h).lift)) :=
  C_subst b _ r

/-- proofs.md 6.3 for `substTop`, when `x'` is not free in `r`. -/
theorem C_wk₁_substTop (b : Tm S ε (A' :: Γ) B) (h : Tm S .pure (A :: Γ) A')
    (r : Reg S (B :: Γ) L) :
    LEqv ((b.C r.wk₁).substTop h) ((b.substTop h).C r.wk₁) := by
  simpa only [wk₁_subst_lift_cons, subst_wk_lift] using C_substTop b h r.wk₁

/-- proofs.md 6.3 at a renaming, for a single substitution with `x` not free in `r`. -/
theorem Cren_lift_wk₁_subst₁ (b : Tm S ε (A :: Γ) B) (v : Tm S .pure Γ A) (ρ : Ren Γ Δ)
    (r : Reg S (B :: Δ) L) :
    LEqv ((b.Cren ρ.lift r.wk₁).subst₁ (v.ren ρ)) ((b.subst₁ v).Cren ρ r) := by
  simpa only [wk₁_subst_cons_id_lift] using
    Cren_subst_gen b ρ.lift ((Subst.id Δ).cons (v.ren ρ)) r.wk₁ ρ ((Subst.id Γ).cons v)
      (SubstAlg.renR_cons_id v ρ).symm

/-- proofs.md 6.3 at a renaming, for `substTop`. -/
theorem Cren_lift_substTop (b : Tm S ε (A' :: Γ) B) (h : Tm S .pure (A :: Γ) A') (ρ : Ren Γ Δ)
    (r : Reg S (B :: A' :: Δ) L) :
    LEqv ((b.Cren ρ.lift r).substTop (h.ren ρ.lift))
      ((b.substTop h).Cren ρ.lift (r.subst (Subst.wk.cons (h.ren ρ.lift)).lift)) :=
  Cren_subst_gen b ρ.lift (Subst.wk.cons (h.ren ρ.lift)) r ρ.lift (Subst.wk.cons h)
    (SubstAlg.renR_wk_cons h ρ).symm

end Tm

/-! ## Tactics for identities between translations -/

/-- Close a goal that is an identity between terms built from the same constructors, where the
renamings that occur agree on every variable. -/
macro "ren_congr" : tactic =>
  `(tactic| repeat' (first | rfl | ren_ext | (refine LTm.ren_eq_self _ ?_) |
      (refine (LTm.ren_eq_self _ ?_).symm) | congr 1))

/-- Unfold `Cren` and push renamings to the leaves. -/
macro "cren_simp" : tactic =>
  `(tactic| simp only [Tm.Cren, Tm.ren, Tm.ren_ren, Tm.Cren_ren, Tm.ren_Cren, LTm.subst₁_var,
      LTm.subst₂_var,
      LTm.ren, LTm.ren_ren, LTm.wk, LTm.wk₁, Tm.wk, Tm.wk₁, Tm.wk₁₂, Ren.lift_z, Ren.lift_s,
      Ren.cons_z, Ren.cons_s, Ren.comp_apply, Ren.wk_apply, Ren.id_apply, Tm.Loop, Tm.LoopBody,
      LTm.jump])

/-- Prove an identity between translations that holds up to identities between renamings. -/
macro "cren_eq" : tactic => `(tactic| (cren_simp; ren_congr))

end SSA
