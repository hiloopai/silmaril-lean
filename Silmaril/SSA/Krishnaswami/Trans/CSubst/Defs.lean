module

public import Silmaril.SSA.Krishnaswami.Trans.CLemmas.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/CSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The translation `C`: renaming, pure terms and substitution (proofs.md §6.2, §6.3)

`C⟦a⟧(x. r)` is `Tm.Cren a ρ r` at the identity renaming `ρ` (`Tm.C`).

* Renamings: `Ren.cons`, the simp set for applied renamings, and the tactic `ren_ext` for
  identities between renamings of contexts with finitely many named variables.
* `Tm.Cren_ren`, `Tm.ren_Cren`, `Tm.Cren_up`, `Tm.Cren_eq_C`: the interaction of `Cren` with
  renaming and with subsumption, as identities of terms.
* `LTm.jump`, `Tm.LoopBody`, `Tm.Loop`, `Tm.Cren_iter`: the abbreviation `Loop(b; y. r)` of
  proofs.md §6, with `C⟦iter a {ιr x : b}⟧(y. r) ≡ C⟦a⟧(x₀. Loop(b; y. r)(x₀))`.
* `Tm.Cren_case'`: 6.1(c) with the branches weakened as a whole.
* `Tm.Cren_pure` (6.2): `C⟦a⟧(x. r) = r[a/x]` for pure `a`.
* `Tm.Cren_subst` (6.3): `(C⟦b⟧(y. r))[σ] = C⟦[σ]b⟧(y. r[σ])` for a simultaneous pure
  substitution `σ`, with the special cases `Tm.C_subst`, `Tm.C_subst₁`, `Tm.C_wk₁_subst₁` and
  `Tm.C_substTop`, `Tm.C_wk₁_substTop`.
* The tactics `ren_congr`, `cren_simp` and `cren_eq` for identities between translations, used in
  `SSA.Trans.CEqv` and `SSA.Trans.RoundTripLab`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-! ## Renamings -/

/-- Extend a renaming by a variable for the newest variable. -/
def Ren.cons {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (x : Var Δ A) : Ren (A :: Γ) Δ
  | _, .z => x
  | _, .s y => ρ y

namespace Ren

variable {Γ Δ Θ : Ctx S} {A B : S.Ty}

attribute [simp] comp_apply wk_apply id_apply

@[simp] theorem lift_z (ρ : Ren Γ Δ) : ρ.lift (.z : Var (A :: Γ) A) = .z := rfl

@[simp] theorem lift_s (ρ : Ren Γ Δ) (x : Var Γ A) : ρ.lift (.s x : Var (B :: Γ) A) = .s (ρ x) :=
  rfl

@[simp] theorem cons_z (ρ : Ren Γ Δ) (x : Var Δ A) : ρ.cons x (.z : Var (A :: Γ) A) = x := rfl

@[simp] theorem cons_s (ρ : Ren Γ Δ) (x : Var Δ B) (y : Var Γ A) :
    ρ.cons x (.s y : Var (B :: Γ) A) = ρ y := rfl

theorem comp_assoc {Ξ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (ρ'' : Ren Θ Ξ) :
    (ρ.comp ρ').comp ρ'' = ρ.comp (ρ'.comp ρ'') := rfl

end Ren

/-- Prove an identity between renamings out of a context with at most five named variables, by
cases on the variable. -/
macro "ren_ext" : tactic =>
  `(tactic| (funext _ x; first | rfl | (cases x with | z => rfl | s x => first | rfl |
      (cases x with | z => rfl | s x => first | rfl | (cases x with | z => rfl | s x => first | rfl |
      (cases x with | z => rfl | s x => first | rfl | (cases x with | z => rfl | s x => rfl)))))))

/-- Unfold substitutions and renamings applied to a variable. -/
macro "subst_simp" : tactic =>
  `(tactic| simp [Subst.comp, Subst.renL, Subst.renR, Subst.cons, Subst.lift, Subst.id, Subst.wk,
      Subst.wk₂, Subst.pair, Subst.ofRen, Tm.subst, Tm.ren, Ren.lift, Ren.wk, Ren.comp, Ren.id,
      Ren.cons])

/-- Prove an identity between substitutions out of a context with at most three named
variables, by cases on the variable. -/
macro "subst_ext" : tactic =>
  `(tactic| (funext _ x; first | (subst_simp; done) | (cases x with | z => subst_simp | s x =>
      first | (subst_simp; done) | (cases x with | z => subst_simp | s x =>
      first | (subst_simp; done) | (cases x with | z => subst_simp | s x => subst_simp)))))

/-- A substitution of a variable for the newest variable is a renaming. -/
theorem Subst.ofRen_cons {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (x : Var Δ A) :
    (Subst.ofRen ρ).cons (.var x) = Subst.ofRen (ρ.cons x) := by
  funext B y; cases y <;> rfl

theorem Subst.id_cons_var {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) :
    (Subst.id Γ).cons (.var x) = Subst.ofRen ((Ren.id Γ).cons x) :=
  Subst.ofRen_cons (Ren.id Γ) x

namespace Subst

variable {Γ Γ' Δ Θ : Ctx S} {A : S.Ty}

/-! Commuting squares of renamings and substitutions, `ρ ; σ = τ ; ρ'`, are preserved by lifting
and by weakening.  They are the side conditions of `Tm.Cren_subst_gen`. -/

theorem sq_lift {ρ : Ren Γ Δ} {σ : Subst Δ Θ} {τ : Subst Γ Γ'} {ρ' : Ren Γ' Θ}
    (h : Subst.renL ρ σ = Subst.renR τ ρ') :
    Subst.renL (ρ.lift (A := A)) σ.lift = Subst.renR τ.lift ρ'.lift := by
  rw [← Subst.lift_renL, ← Subst.lift_renR, h]

theorem sq_wk {ρ : Ren Γ Δ} {σ : Subst Δ Θ} {τ : Subst Γ Γ'} {ρ' : Ren Γ' Θ}
    (h : Subst.renL ρ σ = Subst.renR τ ρ') :
    Subst.renL (ρ.comp (Ren.wk (A := A))) σ.lift = Subst.renR τ (ρ'.comp Ren.wk) := by
  rw [Subst.renR_comp, ← h]; rfl

theorem sq_wk_wk (σ : Subst Γ Δ) {A B : S.Ty} :
    Subst.renL ((Ren.wk (A := A)).comp (Ren.wk (A := B))) σ.lift.lift
      = Subst.renR σ (Ren.wk.comp Ren.wk) := by
  rw [Subst.renR_comp]; rfl

theorem sq_wk_wk_wk (σ : Subst Γ Δ) {A B C : S.Ty} :
    Subst.renL (((Ren.wk (A := A)).comp (Ren.wk (A := B))).comp (Ren.wk (A := C))) σ.lift.lift.lift
      = Subst.renR σ ((Ren.wk.comp Ren.wk).comp Ren.wk) := by
  rw [Subst.renR_comp, Subst.renR_comp]; rfl

end Subst

namespace LTm

variable {Γ Γ' Δ Θ : Ctx S} {L : S.LTy} {P : S.CTy} {A B C : S.Ty}

/-- `e[y/x]` for a variable `y` is a renaming. -/
theorem subst₁_var (e : LTm S (A :: Γ) L P) (x : Var Γ A) :
    e.subst₁ (.var x) = e.ren ((Ren.id Γ).cons x) := by
  rw [subst₁, Subst.id_cons_var, subst_ofRen]

/-- `e[y₁/x₁, y₂/x₂]` for variables `y₁`, `y₂` is a renaming. -/
theorem subst₂_var (e : LTm S (B :: A :: Γ) L P) (x : Var Γ A) (y : Var Γ B) :
    e.subst₂ (.var x) (.var y) = e.ren (((Ren.id Γ).cons x).cons y) := by
  rw [subst₂, Subst.id_cons_var, Subst.ofRen_cons, subst_ofRen]

/-- A renaming that is the identity does nothing. -/
theorem ren_eq_self (e : LTm S Γ L P) {ρ : Ren Γ Γ} (h : ρ = Ren.id Γ) : e.ren ρ = e := by
  rw [h, ren_id]

/-- The region `d(w, k')` for `k' : (B ⇒ R) & (A ⇒ R)`: leave the loop with a `B`, or go round
again with an `A`.  It is the region that the `iter` clause of `C` passes to the loop body, and
it is `LTm.dispatch` at this type. -/
abbrev jump {Γ : Ctx S} {A B : S.Ty} : Reg S (.sum B A :: Γ) (.prod (.arr B) (.arr A)) :=
  .case (.var .z) (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z))

theorem jump_eq_dispatch {Γ : Ctx S} {A B : S.Ty} :
    (jump : Reg S (.sum B A :: Γ) (.prod (.arr B) (.arr A)))
      = dispatch (.prod (.arr B) (.arr A)) (.var .z) .stoup := rfl

/-- `jump` mentions only the newest variable. -/
theorem jump_ren_lift (ρ : Ren Γ Δ) :
    (jump : Reg S (.sum B A :: Γ) (.prod (.arr B) (.arr A))).ren ρ.lift = jump := by
  simp only [LTm.ren, Tm.ren, Ren.lift]

theorem jump_subst_lift (σ : Subst Γ Δ) :
    (jump : Reg S (.sum B A :: Γ) (.prod (.arr B) (.arr A))).subst σ.lift = jump := by
  simp only [LTm.subst, Tm.subst, Subst.lift, Tm.up]

/-! ## Substituting into a term that was weakened under its binders -/

theorem wk₁_subst_cons_id_lift (e : LTm S (B :: Γ) L P) (v : Tm S .pure Γ A) :
    e.wk₁.subst ((Subst.id Γ).cons v).lift = e := by
  rw [wk₁_subst_lift_cons, Subst.lift_id, subst_id]

end LTm

namespace Tm

variable {Γ Γ' Δ Θ : Ctx S} {A B C : S.Ty} {L : S.LTy} {ε : Eff}

open LTm

/-! ## Loops -/

/-- The body of the loop: `λx. C⟦b⟧(w. d(w, k'))`, in stoup `k' : (B ⇒ R) & (A ⇒ R)`. -/
def LoopBody (b : Tm S ε (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ) :
    Lbl S Δ (.prod (.arr B) (.arr A)) (.arr A) :=
  .lam (b.Cren ρ.lift jump)

/-- `Loop(b; y. r) ≡ fix (λy. r) (k'. λx. C⟦b⟧(w. d(w, k')))` (proofs.md §6): the label that runs the
loop with body `b` and exits to the continuation `r`. -/
def Loop (b : Tm S ε (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ) (r : Reg S (B :: Δ) L) :
    Lbl S Δ L (.arr A) :=
  .fix (.lam r) (LoopBody b ρ)

end Tm

end SSA
