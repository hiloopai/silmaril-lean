module

public import Silmaril.SSA.Krishnaswami.Complete.Ops.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Complete.Ops

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Ops.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open Tm

namespace Eqv

variable {Δ Δ' A A' B C : S.Ty}

/-! ## (F2): associativity -/

/-- (F2): `let y = (let x = f; g⟨(p, x)⟩); h⟨(p, y)⟩ ≈ let x = f; let y = g⟨(p, x)⟩; h⟨(p, y)⟩`.
Uses let-assoc (and pair-β to contract the weakening `π₁ ▷ B`). -/
theorem bindT_assoc (f : Tm S .imp [Δ] A) (g : Tm S .imp [.prod Δ A] B)
    (h : Tm S .imp [.prod Δ B] C) :
    Eqv (bindT (bindT f g) h)
      (bindT f (bindT g (h.inst (pair (pr₁ (pr₁ (var .z))) (pr₂ (var .z)))))) :=
  proof_bindT_assoc f g h

/-! ## (F3): reindexing a sequencing -/

/-- (F3): substitution commutes with `let`.  Uses pair-β only (to contract `u ▷ A` at a pair);
the rest is an identity of terms. -/
theorem bindT_inst (u : Tm S .pure [Δ'] Δ) (f : Tm S .imp [Δ] A) (g : Tm S .imp [.prod Δ A] B) :
    Eqv ((bindT f g).inst u)
      (bindT (f.inst u) (g.inst (pair (u.inst (pr₁ (var .z))) (pr₂ (var .z))))) := by
  simp only [bindT, tmnorm]
  tm_beta
  exact .refl _

/-! ## (F4): case analysis -/

/-- (F4), existence, left: `[g₁, g₂]⟨(π₁ p, ιl (π₂ p))⟩ ≈ g₁`.  Uses pair-β, case-β (left) with
let-β, and η for pure pairs. -/
theorem caseT_inl (g₁ : Tm S .imp [.prod Δ A] C) (g₂ : Tm S .imp [.prod Δ B] C) :
    Eqv ((caseT g₁ g₂).inst (pair (pr₁ (var .z)) (inl (pr₂ (var .z))))) g₁ :=
  proof_caseT_inl g₁ g₂

/-- (F4), existence, right: `[g₁, g₂]⟨(π₁ p, ιr (π₂ p))⟩ ≈ g₂`.  Uses pair-β, case-β (right) with
let-β, and η for pure pairs. -/
theorem caseT_inr (g₁ : Tm S .imp [.prod Δ A] C) (g₂ : Tm S .imp [.prod Δ B] C) :
    Eqv ((caseT g₁ g₂).inst (pair (pr₁ (var .z)) (inr (pr₂ (var .z))))) g₂ :=
  proof_caseT_inr g₁ g₂

/-- η for copairing: `[g⟨(π₁ p, ιl (π₂ p))⟩, g⟨(π₁ p, ιr (π₂ p))⟩] ≈ g`.  Uses the strong η-rule
for sums at a pure scrutinee (`Eqv.case_eta_pure`: let-β, case-η and let-case), pair-β and η for
pure pairs. -/
theorem caseT_eta (g : Tm S .imp [.prod Δ (.sum A B)] C) :
    Eqv (caseT (g.inst (pair (pr₁ (var .z)) (inl (pr₂ (var .z)))))
      (g.inst (pair (pr₁ (var .z)) (inr (pr₂ (var .z)))))) g :=
  proof_caseT_eta g

/-- (F4), uniqueness: two terms out of `Δ × (A + B)` that agree on both injections are
provably equal.  Uses `caseT_eta` and congruence. -/
theorem caseT_ext {g g' : Tm S .imp [.prod Δ (.sum A B)] C}
    (hl : Eqv (g.inst (pair (pr₁ (var .z)) (inl (pr₂ (var .z)))) : Tm S .imp [.prod Δ A] C)
      (g'.inst (pair (pr₁ (var .z)) (inl (pr₂ (var .z))))))
    (hr : Eqv (g.inst (pair (pr₁ (var .z)) (inr (pr₂ (var .z)))) : Tm S .imp [.prod Δ B] C)
      (g'.inst (pair (pr₁ (var .z)) (inr (pr₂ (var .z)))))) : Eqv g g' :=
  (caseT_eta g).symm.trans ((caseT_congr hl hr).trans (caseT_eta g'))

/-- η for the empty type: every term out of `Δ × 0` is `abort (π₂ p)`.  Uses the strong η-rule
for the empty type at a pure scrutinee (`Eqv.zero_eta_pure`: let-β, let-η and init) and η for
pure pairs. -/
theorem abortT_eta (g : Tm S .imp [.prod Δ .zero] C) : Eqv g abortT :=
  proof_abortT_eta g

/-- (F4), `Δ × 0` is initial. -/
theorem abortT_ext (g g' : Tm S .imp [.prod Δ .zero] C) : Eqv g g' :=
  (abortT_eta g).trans (abortT_eta g').symm

/-! ## (F5): reindexing a loop -/

/-- (F5): substitution commutes with `iter`.  Uses pair-β only (to contract `u ▷ A` at a pair);
the rest is an identity of terms. -/
theorem iterT_inst (u : Tm S .pure [Δ'] Δ) (g : Tm S .imp [.prod Δ A] (.sum B A)) :
    Eqv ((iterT g).inst (pair (u.inst (pr₁ (var .z))) (pr₂ (var .z))))
      (iterT (g.inst (pair (u.inst (pr₁ (var .z))) (pr₂ (var .z))))) := by
  simp only [iterT, tmnorm]
  tm_beta
  exact .refl _

/-! ## (E1)–(E4): the laws of iteration -/

/-- (E1), fixpoint.  Uses iter-β, let-β (the loop starts at the pure term `π₂ p`), η for pure
pairs, the binding rule for `case`, and pair-β. -/
theorem iterT_fix (g : Tm S .imp [.prod Δ A] (.sum B A)) :
    Eqv (iterT g)
      (bindT g (caseT (pr₂ (var .z))
        ((iterT g).inst (pair (pr₁ (pr₁ (var .z))) (pr₂ (var .z)))))) :=
  proof_iterT_fix g

/-- (E2), naturality.  Uses let-iter, the binding rules for `case` and `ιl`, and pair-β. -/
theorem iterT_bind (g : Tm S .imp [.prod Δ A] (.sum B A)) (h : Tm S .imp [.prod Δ B] C) :
    Eqv (bindT (iterT g) (h.inst (pair (pr₁ (pr₁ (var .z))) (pr₂ (var .z)))))
      (iterT (bindT g (caseT
        (bindT (h.inst (pair (pr₁ (pr₁ (var .z))) (pr₂ (var .z)))) (inl (pr₂ (var .z))))
        (inr (pr₂ (var .z)))))) :=
  proof_iterT_bind g h

/-- (E3), codiagonal.  Uses codiag, the binding rule for `case`, and pair-β. -/
theorem iterT_codiag (g : Tm S .imp [.prod Δ A] (.sum (.sum B A) A)) :
    Eqv (iterT (iterT g))
      (iterT (bindT g (caseT (pr₂ (var .z)) (inr (pr₂ (var .z)))))) :=
  proof_iterT_codiag g

/-- (E4), uniformity.  Uses unif, let-β (the loop starts at the pure term `π₂ p`), closure of
the theory under substitution, the binding rule for `case`, η for pure pairs, and pair-β. -/
theorem iterT_unif (h : Tm S .pure [.prod Δ A] A') (g : Tm S .imp [.prod Δ A] (.sum B A))
    (g' : Tm S .imp [.prod Δ A'] (.sum B A'))
    (hyp : Eqv
      (bindT g (caseT (inl (pr₂ (var .z)))
        (inr (h.inst (pair (pr₁ (pr₁ (var .z))) (pr₂ (var .z)))).up)))
      (g'.inst (pair (pr₁ (var .z)) h))) :
    Eqv (iterT g) ((iterT g').inst (pair (pr₁ (var .z)) h)) :=
  proof_iterT_unif h g g' hyp

end Eqv

end SSA
