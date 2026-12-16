module

public import Silmaril.SSA.MixedDerivations.Parts.Defs
import Silmaril.Proofs.SSA.MixedDerivations.Parts

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F L : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 L]
  {a b p : Atomic.APart 𝔸 F L} {V U : RA.View 𝔸} {D : Finset 𝔸}
  {sem : L → Set (Part 𝔸 (State 𝔸 F) L)} {φ : L}

/-- Lift a split of the assertion state inside one fixed whole. -/
theorem split {x y : Part 𝔸 (State 𝔸 F) L} (hk : Known D V p) (hj : Join x y (project p)) :
    ∃ a b, Join a b p ∧ project a = x ∧ project b = y ∧ Known D V a ∧ Known D V b :=
  Proofs.SSA.MixedDerivations.split hk hj

/-- Erasure is injective on the subparts of any *one* whole. -/
theorem sub_unique (ha : Sub a p) (hb : Sub b p) (e : project a = project b) : a = b :=
  Proofs.SSA.MixedDerivations.sub_unique ha hb e

theorem precise (hp : Precise sem φ) : RPrecise (meaning sem) φ :=
  Proofs.SSA.MixedDerivations.precise hp

/-- When a part arrives from a lock or a child, merge the two views
and add the names of the transferred part and the publishing view. -/
theorem arrive (hk : Known D V a) (hb : Current U b.1) (hj : Join a b p) :
    Known (D ∪ supp b ∪ supp U) (V ⊔ U) p :=
  Proofs.SSA.MixedDerivations.arrive hk hb hj

/-- A purely token resource has no hidden history. -/
theorem of_tokens {t : Tok 𝔸 L} (he : project p = (emp, t)) : p = (emp, t) := by
  obtain ⟨h, ht⟩ := Prod.mk.inj he
  obtain ⟨hm, hc⟩ := Prod.mk.inj h
  exact Prod.ext (Prod.ext ((over 𝔸).eq_emp_of_erase hm) hc) ht

theorem meaning_mono : (meaning sem).Mono := fun _ _ _ h _ hp => ⟨hp.1, hp.2.mono h⟩

theorem meaning_perm (he : ∀ (π : FinPerm 𝔸) φ a, a ∈ sem φ → π • a ∈ sem (π • φ))
    (π : FinPerm 𝔸) (φ : L) (V : RA.View 𝔸) (p : Atomic.APart 𝔸 F L) (h : p ∈ meaning sem φ V) :
    π • p ∈ meaning sem (π • φ) (π • V) :=
  ⟨by rw [project_perm]; exact he π φ _ h.1, h.2.smul π⟩

end Silmaril.SSA.MixedDerivations
