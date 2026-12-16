module

public import Silmaril.SSA.Krishnaswami599.Sig.ETm.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Des.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Syntax/Sig/ETm.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

/-- **The erased terms**: label terms and regions with the formers of λ_lab and of threads and
locks, and no ghost code and no annotation.  `𝒩` has the base types of the names of
threads and of locks. -/
inductive ETm {S : Sig} (𝒩 : S.ThrDes) : Ctx S → S.LTy → S.CTy → Type
  /-- the stoup variable `k` -/
  | stoup {Γ : Ctx S} {L : S.LTy} : ETm 𝒩 Γ L (.lab L)
  | fst {Γ : Ctx S} {L M₁ M₂ : S.LTy} :
      ETm 𝒩 Γ L (.lab (.prod M₁ M₂)) → ETm 𝒩 Γ L (.lab M₁)
  | snd {Γ : Ctx S} {L M₁ M₂ : S.LTy} :
      ETm 𝒩 Γ L (.lab (.prod M₁ M₂)) → ETm 𝒩 Γ L (.lab M₂)
  | pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} :
      ETm 𝒩 Γ L (.lab M₁) → ETm 𝒩 Γ L (.lab M₂) →
      ETm 𝒩 Γ L (.lab (.prod M₁ M₂))
  | top {Γ : Ctx S} {L : S.LTy} : ETm 𝒩 Γ L (.lab .top)
  /-- `λx. r` -/
  | lam {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      ETm 𝒩 (A :: Γ) L .reg → ETm 𝒩 Γ L (.lab (.arr A))
  /-- `fix s (k'. t)` -/
  | fix {Γ : Ctx S} {L L' M : S.LTy} :
      ETm 𝒩 Γ L (.lab L') → ETm 𝒩 Γ (.prod L' M) (.lab M) →
      ETm 𝒩 Γ L (.lab M)
  /-- `t(v)` -/
  | app {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      ETm 𝒩 Γ L (.lab (.arr A)) → Tm S .pure Γ A → ETm 𝒩 Γ L .reg
  /-- `let x = v; r` -/
  | let_ {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Tm S .pure Γ A → ETm 𝒩 (A :: Γ) L .reg → ETm 𝒩 Γ L .reg
  /-- `let x = f(v); r` -/
  | op {Γ : Ctx S} {L : S.LTy} (f : S.EOp) :
      Tm S .pure Γ (S.esrc f) → ETm 𝒩 (S.etrg f :: Γ) L .reg → ETm 𝒩 Γ L .reg
  /-- `let (x, y) = v; r` -/
  | letpair {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.prod A B) → ETm 𝒩 (B :: A :: Γ) L .reg → ETm 𝒩 Γ L .reg
  | case {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.sum A B) → ETm 𝒩 (A :: Γ) L .reg → ETm 𝒩 (B :: Γ) L .reg →
      ETm 𝒩 Γ L .reg
  | abort {Γ : Ctx S} {L : S.LTy} : Tm S .pure Γ .zero → ETm 𝒩 Γ L .reg
  /-- the stoup let `let k' = t; u` -/
  | slet {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} :
      ETm 𝒩 Γ L (.lab M) → ETm 𝒩 Γ M P → ETm 𝒩 Γ L P
  /-- `let a = fork (k'. r_c); r` -/
  | fork {Γ : Ctx S} {L : S.LTy} :
      ETm 𝒩 Γ (.arr .unit) .reg → ETm 𝒩 (.base 𝒩.tid :: Γ) L .reg →
      ETm 𝒩 Γ L .reg
  /-- `join v; r` -/
  | join {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base 𝒩.tid) → ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg
  /-- `detach v; r` -/
  | detach {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base 𝒩.tid) → ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg
  /-- `let ℓ = newlock; r` -/
  | newlock {Γ : Ctx S} {L : S.LTy} :
      ETm 𝒩 (.base 𝒩.lck :: Γ) L .reg → ETm 𝒩 Γ L .reg
  /-- `acquire v; r` -/
  | acquire {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base 𝒩.lck) → ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg
  /-- `release v; r` -/
  | release {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base 𝒩.lck) → ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg
  /-- `destroy v; r` -/
  | destroy {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base 𝒩.lck) → ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg

namespace ETm

variable {S : Sig} {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

/-- Rename the variables. -/
def ren {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (ρ : Ren Γ Δ) :
    ETm 𝒩 Γ L P → ETm 𝒩 Δ L P
  | .stoup => .stoup
  | .fst t => .fst (t.ren ρ)
  | .snd t => .snd (t.ren ρ)
  | .pair t s => .pair (t.ren ρ) (s.ren ρ)
  | .top => .top
  | .lam r => .lam (r.ren ρ.lift)
  | .fix s t => .fix (s.ren ρ) (t.ren ρ)
  | .app t v => .app (t.ren ρ) (v.ren ρ)
  | .let_ v r => .let_ (v.ren ρ) (r.ren ρ.lift)
  | .op f v r => .op f (v.ren ρ) (r.ren ρ.lift)
  | .letpair v r => .letpair (v.ren ρ) (r.ren ρ.lift.lift)
  | .case v r₁ r₂ => .case (v.ren ρ) (r₁.ren ρ.lift) (r₂.ren ρ.lift)
  | .abort v => .abort (v.ren ρ)
  | .slet t u => .slet (t.ren ρ) (u.ren ρ)
  | .fork c r => .fork (c.ren ρ) (r.ren ρ.lift)
  | .join v r => .join (v.ren ρ) (r.ren ρ)
  | .detach v r => .detach (v.ren ρ) (r.ren ρ)
  | .newlock r => .newlock (r.ren ρ.lift)
  | .acquire v r => .acquire (v.ren ρ) (r.ren ρ)
  | .release v r => .release (v.ren ρ) (r.ren ρ)
  | .destroy v r => .destroy (v.ren ρ) (r.ren ρ)

/-- Weaken by one variable. -/
abbrev wk {B : S.Ty} (t : ETm 𝒩 Γ L P) : ETm 𝒩 (B :: Γ) L P :=
  t.ren Ren.wk

/-- Substitute values for the variables. -/
def subst {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (σ : Subst Γ Δ) :
    ETm 𝒩 Γ L P → ETm 𝒩 Δ L P
  | .stoup => .stoup
  | .fst t => .fst (t.subst σ)
  | .snd t => .snd (t.subst σ)
  | .pair t s => .pair (t.subst σ) (s.subst σ)
  | .top => .top
  | .lam r => .lam (r.subst σ.lift)
  | .fix s t => .fix (s.subst σ) (t.subst σ)
  | .app t v => .app (t.subst σ) (v.subst σ)
  | .let_ v r => .let_ (v.subst σ) (r.subst σ.lift)
  | .op f v r => .op f (v.subst σ) (r.subst σ.lift)
  | .letpair v r => .letpair (v.subst σ) (r.subst σ.lift.lift)
  | .case v r₁ r₂ => .case (v.subst σ) (r₁.subst σ.lift) (r₂.subst σ.lift)
  | .abort v => .abort (v.subst σ)
  | .slet t u => .slet (t.subst σ) (u.subst σ)
  | .fork c r => .fork (c.subst σ) (r.subst σ.lift)
  | .join v r => .join (v.subst σ) (r.subst σ)
  | .detach v r => .detach (v.subst σ) (r.subst σ)
  | .newlock r => .newlock (r.subst σ.lift)
  | .acquire v r => .acquire (v.subst σ) (r.subst σ)
  | .release v r => .release (v.subst σ) (r.subst σ)
  | .destroy v r => .destroy (v.subst σ) (r.subst σ)

/-- `e[v/x]` -/
abbrev subst₁ {A : S.Ty} (e : ETm 𝒩 (A :: Γ) L P) (v : Tm S .pure Γ A) :
    ETm 𝒩 Γ L P :=
  e.subst ((Subst.id Γ).cons v)

/-- `u[θ/k]`: replace the stoup variable of `u` by the label term `θ`.  The body of `fix`, the
second part of a stoup let and the child of `fork` have a stoup of their own. -/
def ssubst {Γ : Ctx S} {L₀ L : S.LTy} {P : S.CTy} :
    ETm 𝒩 Γ L P → ETm 𝒩 Γ L₀ (.lab L) → ETm 𝒩 Γ L₀ P
  | .stoup, θ => θ
  | .fst t, θ => .fst (t.ssubst θ)
  | .snd t, θ => .snd (t.ssubst θ)
  | .pair t s, θ => .pair (t.ssubst θ) (s.ssubst θ)
  | .top, _ => .top
  | .lam r, θ => .lam (r.ssubst θ.wk)
  | .fix s t, θ => .fix (s.ssubst θ) t
  | .app t v, θ => .app (t.ssubst θ) v
  | .let_ v r, θ => .let_ v (r.ssubst θ.wk)
  | .op f v r, θ => .op f v (r.ssubst θ.wk)
  | .letpair v r, θ => .letpair v (r.ssubst θ.wk.wk)
  | .case v r₁ r₂, θ => .case v (r₁.ssubst θ.wk) (r₂.ssubst θ.wk)
  | .abort v, _ => .abort v
  | .slet t u, θ => .slet (t.ssubst θ) u
  | .fork c r, θ => .fork c (r.ssubst θ.wk)
  | .join v r, θ => .join v (r.ssubst θ)
  | .detach v r, θ => .detach v (r.ssubst θ)
  | .newlock r, θ => .newlock (r.ssubst θ.wk)
  | .acquire v r, θ => .acquire v (r.ssubst θ)
  | .release v r, θ => .release v (r.ssubst θ)
  | .destroy v r, θ => .destroy v (r.ssubst θ)

@[simp]
theorem ren_id (t : ETm 𝒩 Γ L P) : t.ren (Ren.id Γ) = t := by
  induction t <;> simp_all [ETm.ren]

@[simp]
theorem subst_id (t : ETm 𝒩 Γ L P) : t.subst (Subst.id Γ) = t := by
  induction t <;> simp_all [ETm.subst]

theorem subst_ofRen (t : ETm 𝒩 Γ L P) (ρ : Ren Γ Δ) :
    t.subst (Subst.ofRen ρ) = t.ren ρ := by
  induction t generalizing Δ <;>
    simp_all [ETm.subst, ETm.ren, Tm.subst_ofRen, Subst.lift_ofRen]

/-- An erased term with no former of threads or locks, as a term of λ_lab. -/
def toL : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → ETm 𝒩 Γ L P → Option (LTm S Γ L P)
  | _, _, _, .stoup => some .stoup
  | _, _, _, .fst t => t.toL.map .fst
  | _, _, _, .snd t => t.toL.map .snd
  | _, _, _, .pair t s => t.toL.bind fun t' => s.toL.map (.pair t')
  | _, _, _, .top => some .top
  | _, _, _, .lam r => r.toL.map .lam
  | _, _, _, .fix s t => s.toL.bind fun s' => t.toL.map (.fix s')
  | _, _, _, .app t v => t.toL.map fun t' => .app t' v
  | _, _, _, .let_ v r => r.toL.map (.let_ v)
  | _, _, _, .op f v r => r.toL.map (.op f v)
  | _, _, _, .letpair v r => r.toL.map (.letpair v)
  | _, _, _, .case v r₁ r₂ => r₁.toL.bind fun a => r₂.toL.map (.case v a)
  | _, _, _, .abort v => some (.abort v)
  | _, _, _, .slet t u => t.toL.bind fun t' => u.toL.map (.slet t')
  | _, _, _, .fork _ _ => none
  | _, _, _, .join _ _ => none
  | _, _, _, .detach _ _ => none
  | _, _, _, .newlock _ => none
  | _, _, _, .acquire _ _ => none
  | _, _, _, .release _ _ => none
  | _, _, _, .destroy _ _ => none

end ETm

/-- A term of λ_lab is an erased term. -/
def _root_.SSA.LTm.toDesignated {S : Sig} (𝒩 : S.ThrDes) : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} →
    LTm S Γ L P → ETm 𝒩 Γ L P
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (t.toDesignated 𝒩)
  | _, _, _, .snd t => .snd (t.toDesignated 𝒩)
  | _, _, _, .pair t s => .pair (t.toDesignated 𝒩) (s.toDesignated 𝒩)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (r.toDesignated 𝒩)
  | _, _, _, .fix s t => .fix (s.toDesignated 𝒩) (t.toDesignated 𝒩)
  | _, _, _, .app t v => .app (t.toDesignated 𝒩) v
  | _, _, _, .let_ v r => .let_ v (r.toDesignated 𝒩)
  | _, _, _, .op f v r => .op f v (r.toDesignated 𝒩)
  | _, _, _, .letpair v r => .letpair v (r.toDesignated 𝒩)
  | _, _, _, .case v r₁ r₂ => .case v (r₁.toDesignated 𝒩) (r₂.toDesignated 𝒩)
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet (t.toDesignated 𝒩) (u.toDesignated 𝒩)

namespace ETm

variable {S : Sig} {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

/-- A term of λ_lab, as an erased term, is a term of λ_lab: itself. -/
@[simp]
theorem toL_toE (u : LTm S Γ L P) : (u.toDesignated 𝒩).toL = some u := by
  induction u <;> simp_all [_root_.SSA.LTm.toDesignated, ETm.toL]

end ETm

end SSA.Designated
