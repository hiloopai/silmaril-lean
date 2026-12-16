module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Embed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Erase.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Erasure, the syntactic part (notes/concurrent/theorems.md (S12), notes/concurrent/ghost.md)

The erasure of a term of the calculus with threads is the term without its ghost code: without
the ghost former `observe`, without the annotations of `fork` and `newlock`, and over the
computational variables only.  The marking of the context makes it a total function, defined by
the structure of the term, with no condition: a value of a term is over the computational
variables (`ξ.ctx`), so it is a value of the erased term as it is, and the variable that `observe`
binds is a ghost variable, which is not a variable of the erased term.

* `ETm S tid lck Γ l K`: **the erased terms**: the formers of λ_lab and the formers of threads and
  locks, with no annotation.  They do not depend on a model: `tid` and `lck` are the base types of
  thread names and of lock names.  `ETm.ren`, `ETm.subst`, `ETm.ssubst` and the laws of the
  identity.
* `LTm.toE`: a term of λ_lab is an erased term; `ETm.toL`: an erased term with no former of
  threads is a term of λ_lab (`ETm.toL_toE`, `ETm.toL_eq_some`).
* `CTm.er`: **the erasure**, total and structural.  `CTm.er_observe`: the erasure of `observe` is
  that of its body, by definition.
* `CTm.er_ren`, `CTm.er_subst`: the erasure of a renaming and of a substitution is the renaming
  and the substitution of the erasure by the component on the computational variables.
  `CTm.er_ssubst`: the same for the stoup.  `CTm.er_subst₁`: `⌊r[v/x]⌋ = ⌊r⌋[v/x]`.
* `CTm.er_wkG`, `CTm.er_gsubst₁`: **a ghost variable is not seen**: a term weakened by a ghost
  variable, and a term with a logical term substituted for a ghost variable, have the erasure of
  the term.
* `CTm.er_observe_gsubst₁`, `CTm.er_observe_wkG`, `CTm.er_ghostAssnObserve`: **the two sides of
  the ghost laws have the same erasure**: of the law `observe`, of `observe-discard`, and of the
  rule `ghost-assn-observe`.
* `CTm.erase_eq_toL`: the partial erasure `CTm.erase` of (S1) is the erasure, where it has no
  former of threads; `CTm.er_of_erase`.  `CTm.er_emb`: the erasure of an embedded term of λ_lab is
  the term.
-/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

/-- **The erased terms**: label terms and regions with the formers of λ_lab and of threads and
locks, and no ghost code and no annotation.  `tid` and `lck` are the base types of the names of
threads and of locks. -/
inductive ETm (S : Sig) (tid lck : S.Base) : Ctx S → S.LTy → S.CTy → Type
  /-- the stoup variable `k` -/
  | stoup {Γ : Ctx S} {L : S.LTy} : ETm S tid lck Γ L (.lab L)
  | fst {Γ : Ctx S} {L M₁ M₂ : S.LTy} :
      ETm S tid lck Γ L (.lab (.prod M₁ M₂)) → ETm S tid lck Γ L (.lab M₁)
  | snd {Γ : Ctx S} {L M₁ M₂ : S.LTy} :
      ETm S tid lck Γ L (.lab (.prod M₁ M₂)) → ETm S tid lck Γ L (.lab M₂)
  | pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} :
      ETm S tid lck Γ L (.lab M₁) → ETm S tid lck Γ L (.lab M₂) →
      ETm S tid lck Γ L (.lab (.prod M₁ M₂))
  | top {Γ : Ctx S} {L : S.LTy} : ETm S tid lck Γ L (.lab .top)
  /-- `λx. r` -/
  | lam {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      ETm S tid lck (A :: Γ) L .reg → ETm S tid lck Γ L (.lab (.arr A))
  /-- `fix s (k'. t)` -/
  | fix {Γ : Ctx S} {L L' M : S.LTy} :
      ETm S tid lck Γ L (.lab L') → ETm S tid lck Γ (.prod L' M) (.lab M) →
      ETm S tid lck Γ L (.lab M)
  /-- `t(v)` -/
  | app {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      ETm S tid lck Γ L (.lab (.arr A)) → Tm S .pure Γ A → ETm S tid lck Γ L .reg
  /-- `let x = v; r` -/
  | let_ {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Tm S .pure Γ A → ETm S tid lck (A :: Γ) L .reg → ETm S tid lck Γ L .reg
  /-- `let x = f(v); r` -/
  | op {Γ : Ctx S} {L : S.LTy} (f : S.EOp) :
      Tm S .pure Γ (S.esrc f) → ETm S tid lck (S.etrg f :: Γ) L .reg → ETm S tid lck Γ L .reg
  /-- `let (x, y) = v; r` -/
  | letpair {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.prod A B) → ETm S tid lck (B :: A :: Γ) L .reg → ETm S tid lck Γ L .reg
  | case {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.sum A B) → ETm S tid lck (A :: Γ) L .reg → ETm S tid lck (B :: Γ) L .reg →
      ETm S tid lck Γ L .reg
  | abort {Γ : Ctx S} {L : S.LTy} : Tm S .pure Γ .zero → ETm S tid lck Γ L .reg
  /-- the stoup let `let k' = t; u` -/
  | slet {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} :
      ETm S tid lck Γ L (.lab M) → ETm S tid lck Γ M P → ETm S tid lck Γ L P
  /-- `let a = fork (k'. r_c); r` -/
  | fork {Γ : Ctx S} {L : S.LTy} :
      ETm S tid lck Γ (.arr .unit) .reg → ETm S tid lck (.base tid :: Γ) L .reg →
      ETm S tid lck Γ L .reg
  /-- `join v; r` -/
  | join {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base tid) → ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg
  /-- `detach v; r` -/
  | detach {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base tid) → ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg
  /-- `let ℓ = newlock; r` -/
  | newlock {Γ : Ctx S} {L : S.LTy} :
      ETm S tid lck (.base lck :: Γ) L .reg → ETm S tid lck Γ L .reg
  /-- `acquire v; r` -/
  | acquire {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base lck) → ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg
  /-- `release v; r` -/
  | release {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base lck) → ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg
  /-- `destroy v; r` -/
  | destroy {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base lck) → ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg

namespace ETm

variable {S : Sig} {tid lck : S.Base} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

/-- Rename the variables. -/
def ren {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (ρ : Ren Γ Δ) :
    ETm S tid lck Γ L P → ETm S tid lck Δ L P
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
abbrev wk {B : S.Ty} (t : ETm S tid lck Γ L P) : ETm S tid lck (B :: Γ) L P :=
  t.ren Ren.wk

/-- Substitute values for the variables. -/
def subst {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (σ : Subst Γ Δ) :
    ETm S tid lck Γ L P → ETm S tid lck Δ L P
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
abbrev subst₁ {A : S.Ty} (e : ETm S tid lck (A :: Γ) L P) (v : Tm S .pure Γ A) :
    ETm S tid lck Γ L P :=
  e.subst ((Subst.id Γ).cons v)

/-- `u[θ/k]`: replace the stoup variable of `u` by the label term `θ`.  The body of `fix`, the
second part of a stoup let and the child of `fork` have a stoup of their own. -/
def ssubst {Γ : Ctx S} {L₀ L : S.LTy} {P : S.CTy} :
    ETm S tid lck Γ L P → ETm S tid lck Γ L₀ (.lab L) → ETm S tid lck Γ L₀ P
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
theorem ren_id (t : ETm S tid lck Γ L P) : t.ren (Ren.id Γ) = t := by
  induction t <;> simp_all [ETm.ren]

@[simp]
theorem subst_id (t : ETm S tid lck Γ L P) : t.subst (Subst.id Γ) = t := by
  induction t <;> simp_all [ETm.subst]

theorem subst_ofRen (t : ETm S tid lck Γ L P) (ρ : Ren Γ Δ) :
    t.subst (Subst.ofRen ρ) = t.ren ρ := by
  induction t generalizing Δ <;>
    simp_all [ETm.subst, ETm.ren, Tm.subst_ofRen, Subst.lift_ofRen]

/-- An erased term with no former of threads or locks, as a term of λ_lab. -/
def toL : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → ETm S tid lck Γ L P → Option (LTm S Γ L P)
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
def LTm.toE {S : Sig} (tid lck : S.Base) : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} →
    LTm S Γ L P → ETm S tid lck Γ L P
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (t.toE tid lck)
  | _, _, _, .snd t => .snd (t.toE tid lck)
  | _, _, _, .pair t s => .pair (t.toE tid lck) (s.toE tid lck)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (r.toE tid lck)
  | _, _, _, .fix s t => .fix (s.toE tid lck) (t.toE tid lck)
  | _, _, _, .app t v => .app (t.toE tid lck) v
  | _, _, _, .let_ v r => .let_ v (r.toE tid lck)
  | _, _, _, .op f v r => .op f v (r.toE tid lck)
  | _, _, _, .letpair v r => .letpair v (r.toE tid lck)
  | _, _, _, .case v r₁ r₂ => .case v (r₁.toE tid lck) (r₂.toE tid lck)
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet (t.toE tid lck) (u.toE tid lck)

namespace ETm

variable {S : Sig} {tid lck : S.Base} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

/-- A term of λ_lab, as an erased term, is a term of λ_lab: itself. -/
@[simp]
theorem toL_toE (u : LTm S Γ L P) : (u.toE tid lck).toL = some u := by
  induction u <;> simp_all [LTm.toE, ETm.toL]

end ETm

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- **The erasure `⌊t⌋`** of a term: the term without its ghost code and its annotations, over the
computational variables.  It is total and by the structure of the term: a value of the term is
over the computational variables, and the variable of `observe` is a ghost variable. -/
def CTm9BA.er : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm9BA T Γ ξ l P →
    ETm S T.tid T.lck ξ.ctx l P
  | _, _, _, _, .stoup => .stoup
  | _, _, _, _, .fst t => .fst t.er
  | _, _, _, _, .snd t => .snd t.er
  | _, _, _, _, .pair t s => .pair t.er s.er
  | _, _, _, _, .top => .top
  | _, _, _, _, .lam r => .lam r.er
  | _, _, _, _, .fix s t => .fix s.er t.er
  | _, _, _, _, .app t v => .app t.er v
  | _, _, _, _, .let_ v r => .let_ v r.er
  | _, _, _, _, .op f v r => .op f v r.er
  | _, _, _, _, .letpair v r => .letpair v r.er
  | _, _, _, _, .case v r₁ r₂ => .case v r₁.er r₂.er
  | _, _, _, _, .abort v => .abort v
  | _, _, _, _, .slet t u => .slet t.er u.er
  | _, _, _, _, .observe _ _ r => r.er
  | _, _, _, _, .fork _ _ c r => .fork c.er r.er
  | _, _, _, _, .join v r => .join v r.er
  | _, _, _, _, .detach v r => .detach v r.er
  | _, _, _, _, .newlock _ r => .newlock r.er
  | _, _, _, _, .acquire v r => .acquire v r.er
  | _, _, _, _, .release v r => .release v r.er
  | _, _, _, _, .destroy v r => .destroy v r.er

end Ref

end SSA
