module

public import Silmaril.SSA.Krishnaswami9BA.Sig.EEqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Conserv.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

/-!
# The equality of erased terms is conservative over the equality of λ_lab
(notes/concurrent/equations.md 4.15; plan decision 53)

A derivation of an equation between two terms of λ_lab, in the equality of erased terms, may go
through terms with thread formers: `fst (t, s) = t` for an `s` that forks.  So the converse of
`LEqv.toE` is not an induction on the derivation as it stands.  It is one after each thread
former is replaced by a region of λ_lab that the substitutions do not change.

* `LTm.omega`: the region `(fix ⊤ (k'. snd k'))(())`, at every context and label type.  The
  renaming, the substitution of values and the substitution for the stoup leave it as it is.
* `ETm.collapse`: an erased term as a term of λ_lab, with `LTm.omega` in the place of each thread
  former, its subterms dropped.  It commutes with the three operations (`collapse_ren`,
  `collapse_subst`, `collapse_ssubst`), keeps purity (`ETm.Pure.collapse`), and is the identity
  on a term of λ_lab (`ETm.collapse_toE`).
* `EEqv.collapse`: **if the collapse of each axiom is an equation of λ_lab, then the collapse of
  each erased equation is.**  The congruence of a thread former goes to reflexivity.
* `LEqv.of_toE`, `LEqv.toE_iff`: **with no axiom, two terms of λ_lab are equal as erased terms
  exactly if they are equal in `LEqv`.**

With the laws of `flip` as axioms the equality of erased terms is not conservative over `LEqv`,
which has no law of `flip`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-- A region of λ_lab at every context and label type, with no variable and no use of the stoup:
`(fix ⊤ (k'. snd k'))(())`. -/
def LTm.omega {Γ : Ctx S} {L : S.LTy} : LTm S Γ L .reg :=
  .app (.fix (L' := .top) .top (.snd .stoup)) .unit

namespace ETm

variable {tid lck : S.Base} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

/-- An erased term as a term of λ_lab: each thread former is `LTm.omega`. -/
def collapse : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → ETm S tid lck Γ L P → LTm S Γ L P
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst t.collapse
  | _, _, _, .snd t => .snd t.collapse
  | _, _, _, .pair t s => .pair t.collapse s.collapse
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam r.collapse
  | _, _, _, .fix s t => .fix s.collapse t.collapse
  | _, _, _, .app t v => .app t.collapse v
  | _, _, _, .let_ v r => .let_ v r.collapse
  | _, _, _, .op f v r => .op f v r.collapse
  | _, _, _, .letpair v r => .letpair v r.collapse
  | _, _, _, .case v r₁ r₂ => .case v r₁.collapse r₂.collapse
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet t.collapse u.collapse
  | _, _, _, .fork _ _ => LTm.omega
  | _, _, _, .join _ _ => LTm.omega
  | _, _, _, .detach _ _ => LTm.omega
  | _, _, _, .newlock _ => LTm.omega
  | _, _, _, .acquire _ _ => LTm.omega
  | _, _, _, .release _ _ => LTm.omega
  | _, _, _, .destroy _ _ => LTm.omega

theorem collapse_ren (u : ETm S tid lck Γ L P) (ρ : Ren Γ Δ) :
    (u.ren ρ).collapse = u.collapse.ren ρ := by
  induction u generalizing Δ <;> simp_all [collapse, LTm.ren, ETm.ren, LTm.omega, Tm.ren]

theorem collapse_subst (u : ETm S tid lck Γ L P) (σ : Subst Γ Δ) :
    (u.subst σ).collapse = u.collapse.subst σ := by
  induction u generalizing Δ <;> simp_all [collapse, LTm.subst, ETm.subst, LTm.omega, Tm.subst]

theorem collapse_ssubst (u : ETm S tid lck Γ L P) (θ : ETm S tid lck Γ L₀ (.lab L)) :
    (u.ssubst θ).collapse = u.collapse.ssubst θ.collapse := by
  induction u generalizing L₀ <;>
    simp_all [collapse, LTm.ssubst, ETm.ssubst, LTm.omega, collapse_ren]

/-- The collapse of a term of λ_lab is the term. -/
@[simp]
theorem collapse_toE (u : LTm S Γ L P) : (u.toE tid lck).collapse = u := by
  induction u <;> simp_all [collapse, LTm.toE]

end ETm

end SSA
