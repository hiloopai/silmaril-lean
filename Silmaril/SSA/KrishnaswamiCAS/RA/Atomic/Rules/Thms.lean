module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Triple.Thms
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.Atomic.Rules

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Rules.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# The rules of the four atomic operations (notes/concurrent/ra/cas.md 3.2, 3.5)

Each rule of 3.2 is a triple of the model (`RA/Atomic/Triple.lean`) of the tree with the one
action, proved from the clause of the operation (`RA/Atomic/Clauses.lean`).  The meaning of the
formulas, `semR`, grows with the view (`RSem.Mono`); so do the assertions `P` and `R` of a rule.

* `ATriple.allocAt`: `{ Q(w) } alloc_at(w) { l. at₁(l, Q) }`, when the names of `Q` are known and
  each `Q(u)` is precise.
* `ATriple.cas`: `{ at_q(l, Q) ∗ P } cas(l, w, w') { b. at_q(l, Q) ∗ ((∃x. b = ιl x ∧ x ≠ w ∧ φ(x)
  ∧ P) ∨ (b = ιr () ∧ R)) }`, when `P ∗ Q(w) ⊢ Q(w') ∗ R` and `φ` holds of each value at which `Q`
  is satisfiable: the exchange premise and the pure premise.
* `ATriple.xchg`: `{ at_q(l, Q) ∗ P } xchg(l, w') { x. at_q(l, Q) ∗ R(x) }`, when
  `P ∗ Q(x) ⊢ Q(w') ∗ R(x)` for each `x`.
* `ATriple.unshare`: `{ at₁(l, Q) } unshare(l) { x. l ↦ x ∗ Q(x) }`.
* `ATriple.readAt`: the derived read of 3.3, `cas(l, w, w)`:
  `{ at_q(l, Q) } cas(l, w, w) { b. at_q(l, Q) ∧ (b = ιr () ∨ ∃x. b = ιl x ∧ x ≠ w ∧ φ(x)) }`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {s : Finset 𝔸}

/-- **The rule of `alloc_at`.** -/
theorem ATriple.allocAt (hmono : semR.Mono) {Q : Fam} {w : Val 𝔸} (hQ : supp (𝔸 := 𝔸) Q ⊆ s)
    (hprec : ∀ u, RPrecise semR (app Q u)) (hw : supp (𝔸 := 𝔸) w ⊆ s) :
    ATriple semR app s (semR (app Q w))
      (opA Fml (.inr .allocAt) w)
      fun l => atTok Fml 1 l Q :=
  ATriple.proof_allocAt hmono hQ hprec hw

/-- **The rule of `cas`.**  The exchange premise is `hex`; the pure premise is `hφ`: `φ` holds of
each value at which the family is satisfiable. -/
theorem ATriple.cas (hmono : semR.Mono) {q : ℚ} {l : 𝔸} {Q : Fam} {w w' : Val 𝔸}
    {P R : VAssn 𝔸 Fam Fml} (hP : P.Mono) (hR : R.Mono) {φ : Val 𝔸 → Prop}
    (hex : ∀ V, vstar P (semR (app Q w)) V ⊆ vstar (semR (app Q w')) R V)
    (hφ : ∀ x, Sat semR (app Q x) → φ x) (hl : l ∈ s) (hw : supp (𝔸 := 𝔸) w ⊆ s)
    (hw' : supp (𝔸 := 𝔸) w' ⊆ s) :
    ATriple semR app s (vstar (atTok Fml q l Q) P)
      (opA Fml (.inr .cas) (l, w, w'))
      fun b => vstar (atTok Fml q l Q) fun V =>
        {p | (∃ x, b = Sum.inl x ∧ x ≠ w ∧ φ x ∧ p ∈ P V) ∨ (b = Sum.inr PUnit.unit ∧ p ∈ R V)} :=
  ATriple.proof_cas hmono hP hR hex hφ hl hw hw'

/-- **The rule of `xchg`.**  The exchange premise is at every value. -/
theorem ATriple.xchg (hmono : semR.Mono) {q : ℚ} {l : 𝔸} {Q : Fam} {w' : Val 𝔸}
    {P : VAssn 𝔸 Fam Fml} {R : Val 𝔸 → VAssn 𝔸 Fam Fml} (hP : P.Mono) (hR : ∀ x, (R x).Mono)
    (hex : ∀ x V, vstar P (semR (app Q x)) V ⊆ vstar (semR (app Q w')) (R x) V) (hl : l ∈ s)
    (hw' : supp (𝔸 := 𝔸) w' ⊆ s) :
    ATriple semR app s (vstar (atTok Fml q l Q) P)
      (opA Fml (.inr .xchg) (l, w'))
      fun x => vstar (atTok Fml q l Q) (R x) :=
  ATriple.proof_xchg hmono hP hR hex hl hw'

/-- **The rule of `unshare`.**  The whole token gives the location back, with `Q` of its value. -/
theorem ATriple.unshare (hmono : semR.Mono) {l : 𝔸} {Q : Fam} (hl : l ∈ s) :
    ATriple semR app s (atTok Fml 1 l Q)
      (opA Fml (.inr .unshare) l)
      fun x => vstar (ptsTo Fam Fml l x) (semR (app Q x)) :=
  ATriple.proof_unshare hmono hl

/-- **The read of 3.3**: `cas(l, w, w)`.  It returns `ιr ()` if it saw `w`, and wrote `w` again; or
a value `x` other than `w`, of which the pure fact of the family holds.  The token is kept. -/
theorem ATriple.readAt (hmono : semR.Mono) {q : ℚ} {l : 𝔸} {Q : Fam} {w : Val 𝔸}
    {φ : Val 𝔸 → Prop} (hφ : ∀ x, Sat semR (app Q x) → φ x) (hl : l ∈ s)
    (hw : supp (𝔸 := 𝔸) w ⊆ s) :
    ATriple semR app s (atTok Fml q l Q)
      (opA Fml (.inr .cas) (l, w, w))
      fun b => vstar (atTok Fml q l Q)
        (vpure 𝔸 Fam Fml (b = Sum.inr PUnit.unit ∨ ∃ x, b = Sum.inl x ∧ x ≠ w ∧ φ x)) :=
  ATriple.proof_readAt hmono hφ hl hw

end Atomic

end RAV

end SSA
