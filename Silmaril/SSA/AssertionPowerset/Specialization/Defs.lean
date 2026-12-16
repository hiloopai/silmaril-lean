module

public import Silmaril.SSA.AssertionPowerset.Erasure.Thms

/-! # Single equation instances and specialization at immutable values

The schemas in `Plain` are Neel Krishnaswami's unconditional λ_lab
equations in `lean/SSA/Lab/Eqv.lean`. They exclude closure, congruence
and the conditional uniformity rule.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Spec

open _root_.SSA
universe u
variable {S : Sig}

open LTm in
inductive Plain : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P → LTm S Γ L P → Prop
  | arr_beta {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (r : Reg S (A :: Γ) L) (v : Tm S .pure Γ A) :
      Plain (app (lam r) v) (r.subst₁ v)
  | arr_eta {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (t : Lbl S Γ L (.arr A)) :
      Plain (lam (app t.wk (.var .z))) t
  | fst_pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : Lbl S Γ L M₁) (s : Lbl S Γ L M₂) :
      Plain (fst (pair t s)) t
  | snd_pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : Lbl S Γ L M₁) (s : Lbl S Γ L M₂) :
      Plain (snd (pair t s)) s
  | pair_eta {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : Lbl S Γ L (.prod M₁ M₂)) :
      Plain (pair (fst t) (snd t)) t
  | top_eta {Γ : Ctx S} {L : S.LTy} (t : Lbl S Γ L .top) : Plain t top
  | letpair_beta {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
      (r : Reg S (B :: A :: Γ) L) :
      Plain (letpair (.pair v w) r) (r.subst₂ v w)
  | letpair_eta {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.prod A B))
      (r : Reg S (.prod A B :: Γ) L) :
      Plain (letpair v (r.subst Subst.pair)) (r.subst₁ v)
  | case_beta_l {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ A)
      (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L) :
      Plain (case (.inl v) r₁ r₂) (r₁.subst₁ v)
  | case_beta_r {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ B)
      (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L) :
      Plain (case (.inr v) r₁ r₂) (r₂.subst₁ v)
  | case_eta {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
      (r : Reg S (.sum A B :: Γ) L) :
      Plain (case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v)
  | zero_eta {Γ : Ctx S} {L : S.LTy} (v : Tm S .pure Γ .zero) (r : Reg S (.zero :: Γ) L) :
      Plain (abort v) (r.subst₁ v)
  | let_beta {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A) (r : Reg S (A :: Γ) L) :
      Plain (let_ v r) (r.subst₁ v)
  | slet_beta {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} (t : Lbl S Γ L M) (u : LTm S Γ M P) :
      Plain (slet t u) (u.ssubst t)
  | fix_beta {Γ : Ctx S} {L L' M : S.LTy} (s : Lbl S Γ L L') (t : Lbl S Γ (.prod L' M) M) :
      Plain (fix s t) (t.ssubst (pair s (fix s t)))
  | fix_nat {Γ : Ctx S} {L₀ L L' M : S.LTy} (s : Lbl S Γ L₀ L') (u : Lbl S Γ L' L)
      (t : Lbl S Γ (.prod L M) M) :
      Plain (fix (u.ssubst s) t) (fix s (t.ssubst (pair (u.ssubst (fst stoup)) (snd stoup))))
  | fix_diag {Γ : Ctx S} {L₀ L M : S.LTy} (s : Lbl S Γ L₀ L)
      (t : Lbl S Γ (.prod (.prod L M) M) M) :
      Plain (fix s (fix stoup t)) (fix s (t.ssubst (pair stoup (snd stoup))))

variable {H : Type u} [SepAlg H] (C : Spec H S)

/-- Syntax at a fixed immutable input. Keeping the term makes the equation
judgement intensional, even when two primitive implementations coincide. -/
structure Point (L : S.LTy) where
  {Γ : Ctx S}
  {P : S.CTy}
  t : LTm S Γ L P
  γ : C.Env Γ
  x : C.Arg P

variable {C} {L : S.LTy}

noncomputable abbrev Point.eval (p : C.Point L) := C.eval p.t p.γ p.x
abbrev Point.der (p : C.Point L) (U : Set H) (Q : Post H (C.Exit L)) :=
  C.Der false p.t p.γ p.x U Q

/-- Specializing value binders, pure control, or a single unconditional
λ_lab equation. This relation has no tests on primitive behaviours. -/
inductive Step : C.Point L → C.Point L → Prop
  | plain {Γ P γ x} {t s : LTm S Γ L P} :
      Plain t s → Step ⟨t, γ, x⟩ ⟨s, γ, x⟩
  | ren {Γ Δ P γ x} (ρ : Ren Γ Δ) (t : LTm S Γ L P) :
      Step ⟨t.ren ρ, γ, x⟩ ⟨t, C.interp.ren ρ γ, x⟩
  | subst {Γ Δ P γ x} (σ : Subst Γ Δ) (t : LTm S Γ L P) :
      Step ⟨t.subst σ, γ, x⟩ ⟨t, C.interp.subst σ γ, x⟩
  | fst {Γ M N γ x} (t : Lbl S Γ L (.prod M N)) :
      Step ⟨.fst t, γ, x⟩ ⟨t, γ, .inl x⟩
  | snd {Γ M N γ x} (t : Lbl S Γ L (.prod M N)) :
      Step ⟨.snd t, γ, x⟩ ⟨t, γ, .inr x⟩
  | left {Γ M N γ x} (t : Lbl S Γ L M) (s : Lbl S Γ L N) :
      Step ⟨.pair t s, γ, .inl x⟩ ⟨t, γ, x⟩
  | right {Γ M N γ x} (t : Lbl S Γ L M) (s : Lbl S Γ L N) :
      Step ⟨.pair t s, γ, .inr x⟩ ⟨s, γ, x⟩
  | lam {Γ A γ x} (t : Reg S (A :: Γ) L) :
      Step ⟨.lam t, γ, x⟩ ⟨t, (γ, x), .unit⟩
  | app {Γ A γ} (t : Lbl S Γ L (.arr A)) (v : Tm S .pure Γ A) :
      Step ⟨.app t v, γ, .unit⟩ ⟨t, γ, C.interp.interpP v γ⟩
  | let_ {Γ A γ} (v : Tm S .pure Γ A) (t : Reg S (A :: Γ) L) :
      Step ⟨.let_ v t, γ, .unit⟩ ⟨t, (γ, C.interp.interpP v γ), .unit⟩
  | letpair {Γ A B γ} (v : Tm S .pure Γ (.prod A B)) (t : Reg S (B :: A :: Γ) L) :
      Step ⟨.letpair v t, γ, .unit⟩
        ⟨t, ((γ, (C.interp.interpP v γ).1), (C.interp.interpP v γ).2), .unit⟩
  | caseL {Γ A B γ x} (v : Tm S .pure Γ (.sum A B)) (l : Reg S (A :: Γ) L) (r : Reg S (B :: Γ) L) :
      C.interp.interpP v γ = .inl x → Step ⟨.case v l r, γ, .unit⟩ ⟨l, (γ, x), .unit⟩
  | caseR {Γ A B γ x} (v : Tm S .pure Γ (.sum A B)) (l : Reg S (A :: Γ) L) (r : Reg S (B :: Γ) L) :
      C.interp.interpP v γ = .inr x → Step ⟨.case v l r, γ, .unit⟩ ⟨r, (γ, x), .unit⟩

end Silmaril.SSA.AssertionPowerset.Spec
