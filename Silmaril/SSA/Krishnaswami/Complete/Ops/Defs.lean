module

public import Silmaril.SSA.Krishnaswami.Complete.Inst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Ops.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_iter: the operations of the term model, on terms (completeness of λ_iter, stage 2)

The term model of λ_iter is an indexed Elgot Freyd category whose computations of type `A` in
context `Δ` are the terms `Δ ⊢ a : A` in one variable, up to provable equality.  This file
defines its operations on terms and derives each of its laws, as a provable equality between
terms, from the rules of λ_iter (`SSA/Iter/Eqv.lean`).  `SSA/Complete/TermModel.lean` passes to
the quotient.

Write `p` for the variable of a term in one variable, `π₁`, `π₂` for the projections
(`Tm.pr₁`, `Tm.pr₂`) and `g⟨v⟩` for `g.inst v`.

* `Tm.bindT f g` is `let x = f; g⟨(p, x)⟩`.
* `Tm.caseT g₁ g₂` is `case π₂ p {ιl a. g₁⟨(π₁ p, a)⟩; ιr b. g₂⟨(π₁ p, b)⟩}`.
* `Tm.abortT` is `abort (π₂ p)`.
* `Tm.iterT g` is `iter (π₂ p) {x. g⟨(π₁ p, x)⟩}`.

Reindexing along a pure term `u` is `Tm.inst · u` and the pure computation of `v` is `v.up`.

The laws are named after the fields of `IndexedFreyd` and `IndexedElgotFreyd`
(`SSA/Cat/IndexedFreyd.lean`); the docstring of each says which rules of λ_iter it uses.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open Tm

namespace Tm

variable {ε : Eff} {Δ A B C : S.Ty}

/-- Sequencing: `let x = f; g⟨(p, x)⟩`. -/
def bindT (f : Tm S ε [Δ] A) (g : Tm S ε [.prod Δ A] B) : Tm S ε [Δ] B :=
  .let_ f (g.inst (.pair (.var (.s .z)) (.var .z)))

/-- Copairing: `case π₂ p {ιl a. g₁⟨(π₁ p, a)⟩; ιr b. g₂⟨(π₁ p, b)⟩}`. -/
def caseT (g₁ : Tm S ε [.prod Δ A] C) (g₂ : Tm S ε [.prod Δ B] C) :
    Tm S ε [.prod Δ (.sum A B)] C :=
  .case (pr₂ (.var .z)) (g₁.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
    (g₂.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))

/-- The term out of `Δ × 0`: `abort (π₂ p)`. -/
def abortT : Tm S ε [.prod Δ .zero] C := .abort (pr₂ (.var .z))

/-- Iteration: `iter (π₂ p) {x. g⟨(π₁ p, x)⟩}`. -/
def iterT (g : Tm S .imp [.prod Δ A] (.sum B A)) : Tm S .imp [.prod Δ A] B :=
  .iter (pr₂ (.var .z)) (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))

@[tmnorm] theorem caseT_up (g₁ : Tm S .pure [.prod Δ A] C) (g₂ : Tm S .pure [.prod Δ B] C) :
    (caseT g₁ g₂).up (ε := ε) = caseT g₁.up g₂.up := by
  simp only [caseT, Tm.up, pr₂_up, up_inst]

@[tmnorm] theorem abortT_up : (abortT : Tm S .pure [.prod Δ .zero] C).up (ε := ε) = abortT := by
  simp only [abortT, Tm.up, pr₂_up]

end Tm

namespace Eqv

variable {Δ Δ' A A' B C : S.Ty}

/-! ## Congruence -/

theorem bindT_congr {f f' : Tm S .imp [Δ] A} {g g' : Tm S .imp [.prod Δ A] B} (hf : Eqv f f')
    (hg : Eqv g g') : Eqv (bindT f g) (bindT f' g') :=
  .let_congr hf (hg.inst _)

theorem caseT_congr {g₁ g₁' : Tm S .imp [.prod Δ A] C} {g₂ g₂' : Tm S .imp [.prod Δ B] C}
    (h₁ : Eqv g₁ g₁') (h₂ : Eqv g₂ g₂') : Eqv (caseT g₁ g₂) (caseT g₁' g₂') :=
  .case_congr (.refl _) (h₁.inst _) (h₂.inst _)

theorem iterT_congr {g g' : Tm S .imp [.prod Δ A] (.sum B A)} (h : Eqv g g') :
    Eqv (iterT g) (iterT g') :=
  .iter_congr (.refl _) (h.inst _)

/-! ## η for the context -/

/-- `g⟨(π₁ p, π₂ p)⟩ ≈ g`.  Uses η for pure pairs (`PEqv.pair_eta`: let-β, pair-β, pair-η and
let-pair-assoc). -/
theorem inst_pair_eta (g : Tm S .imp [.prod Δ A] C) :
    Eqv (g.inst (pair (pr₁ (var .z)) (pr₂ (var .z)))) g := by
  have h := Eqv.inst_congr_right g (PEqv.pair_eta (var .z : Tm S .pure [.prod Δ A] (.prod Δ A)))
  rwa [inst_var] at h

/-! ## (F1): the unit laws -/

/-- (F1), left unit: `let x = v; g⟨(p, x)⟩ ≈ g⟨(p, v)⟩`.  Uses let-β. -/
theorem bindT_pure_left (v : Tm S .pure [Δ] A) (g : Tm S .imp [.prod Δ A] B) :
    Eqv (bindT v.up g) (g.inst (pair (var .z) v)) := by
  have h := Eqv.let_beta v (g.inst (.pair (.var (.s .z)) (.var .z)))
  simpa only [bindT, tmnorm] using h

/-- (F1), right unit: `let x = f; π₂ (p, x) ≈ f`.  Uses pair-β (for a pure pair) and let-η. -/
theorem bindT_pure_right (f : Tm S .imp [Δ] A) : Eqv (bindT f (pr₂ (var .z))) f := by
  simp only [bindT, tmnorm]
  tm_beta
  exact Eqv.let_eta f

end Eqv

end SSA
