module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Rules.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Triple.Thms
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.Atomic.Rules

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Rules.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {s : Finset 𝔸}

/-- **The rule of `alloc_at`.** -/
theorem Protocols.ATriple.allocAt (hmono : semR.Mono) {Q : Fam} {w : Val 𝔸}
    (hprec : ∀ u, RPrecise semR (app Q u)) (hw : supp (𝔸 := 𝔸) w ⊆ s) :
    Protocols.ATriple semR app s (semR (app Q w))
      (opA Fml (.inr .allocAt) w)
      fun l => atTok Fml 1 l Q :=
  Protocols.ATriple.proof_allocAt hmono hprec hw

/-- **The rule of `cas`.**  The exchange premise is `hex`; the pure premise is `hφ`: `φ` holds of
each value at which the family is satisfiable. -/
theorem Protocols.ATriple.cas (hmono : semR.Mono) {q : ℚ} {l : 𝔸} {Q : Fam} {w w' : Val 𝔸}
    {P R : VAssn 𝔸 Fam Fml} (hP : P.Mono) (hR : R.Mono) {φ : Val 𝔸 → Prop}
    (hex : ∀ V, vstar P (semR (app Q w)) V ⊆ vstar (semR (app Q w')) R V)
    (hφ : ∀ x, Sat semR (app Q x) → φ x) (hl : l ∈ s) (hw : supp (𝔸 := 𝔸) w ⊆ s)
    (hw' : supp (𝔸 := 𝔸) w' ⊆ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml q l Q) P)
      (opA Fml (.inr .cas) (l, w, w'))
      fun b => vstar (atTok Fml q l Q) fun V =>
        {p | (∃ x, b = Sum.inl x ∧ x ≠ w ∧ φ x ∧ p ∈ P V) ∨ (b = Sum.inr PUnit.unit ∧ p ∈ R V)} :=
  Protocols.ATriple.proof_cas hmono hP hR hex hφ hl hw hw'

/-- **The rule of `xchg`.**  The exchange premise is at every value. -/
theorem Protocols.ATriple.xchg (hmono : semR.Mono) {q : ℚ} {l : 𝔸} {Q : Fam} {w' : Val 𝔸}
    {P : VAssn 𝔸 Fam Fml} {R : Val 𝔸 → VAssn 𝔸 Fam Fml} (hP : P.Mono) (hR : ∀ x, (R x).Mono)
    (hex : ∀ x V, vstar P (semR (app Q x)) V ⊆ vstar (semR (app Q w')) (R x) V) (hl : l ∈ s)
    (hw' : supp (𝔸 := 𝔸) w' ⊆ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml q l Q) P)
      (opA Fml (.inr .xchg) (l, w'))
      fun x => vstar (atTok Fml q l Q) (R x) :=
  Protocols.ATriple.proof_xchg hmono hP hR hex hl hw'

/-- **The rule of `unshare`.**  The whole token gives the location back, with `Q` of its value. -/
theorem Protocols.ATriple.unshare (hmono : semR.Mono) {l : 𝔸} {Q : Fam} (hl : l ∈ s) :
    Protocols.ATriple semR app s (atTok Fml 1 l Q)
      (opA Fml (.inr .unshare) l)
      fun x => vstar (ptsTo Fam Fml l x) (semR (app Q x)) :=
  Protocols.ATriple.proof_unshare hmono hl

/-- **The read of 3.3**: `cas(l, w, w)`.  It returns `ιr ()` if it saw `w`, and wrote `w` again; or
a value `x` other than `w`, of which the pure fact of the family holds.  The token is kept. -/
theorem Protocols.ATriple.readAt (hmono : semR.Mono) {q : ℚ} {l : 𝔸} {Q : Fam} {w : Val 𝔸}
    {φ : Val 𝔸 → Prop} (hφ : ∀ x, Sat semR (app Q x) → φ x) (hl : l ∈ s)
    (hw : supp (𝔸 := 𝔸) w ⊆ s) :
    Protocols.ATriple semR app s (atTok Fml q l Q)
      (opA Fml (.inr .cas) (l, w, w))
      fun b => vstar (atTok Fml q l Q)
        (vpure 𝔸 Fam Fml (b = Sum.inr PUnit.unit ∨ ∃ x, b = Sum.inl x ∧ x ≠ w ∧ φ x)) :=
  Protocols.ATriple.proof_readAt hmono hφ hl hw

end Atomic

end RAV

end SSA
