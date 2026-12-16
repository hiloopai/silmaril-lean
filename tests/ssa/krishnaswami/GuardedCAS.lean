module

import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostStage.Thms
import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Rules.Thms

/-! Transfer Neel Krishnaswami's compare-and-swap triple to the machine with ghost steps. -/

namespace SSA.RAV.Atomic

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}

example (hm : semR.Mono) {q : ℚ} {l : 𝔸} {Q : Fam} {w w' : Val 𝔸}
    {P R : VAssn 𝔸 Fam Fml} (hP : P.Mono) (hR : R.Mono) {φ : Val 𝔸 → Prop}
    (hex : ∀ V, vstar P (semR (app Q w)) V ⊆ vstar (semR (app Q w')) R V)
    (hφ : ∀ x, Sat semR (app Q x) → φ x)
    {D : Finset 𝔸} (hl : l ∈ D) (hw : supp (𝔸 := 𝔸) w ⊆ D) (hw' : supp (𝔸 := 𝔸) w' ⊆ D)
    {V : RA.View 𝔸} (hV : supp (𝔸 := 𝔸) V ⊆ D) {p : APart 𝔸 Fam Fml}
    (hp : p ∈ vstar (atTok Fml q l Q) P V) :
    ASafeW semR app
      (retPost (fun b => vstar (atTok Fml q l Q) fun V' =>
        {p' | (∃ x, b = Sum.inl x ∧ x ≠ w ∧ φ x ∧ p' ∈ P V') ∨
          (b = Sum.inr PUnit.unit ∧ p' ∈ R V')}))
      (fun _ => ∅) D V (inW Fam (opA Fml (.inr .cas) (l, w, w'))) p :=
  (Protocols.ATriple.cas hm hP hR hex hφ hl hw hw').inW (Finset.Subset.refl _) hV hp

end SSA.RAV.Atomic
