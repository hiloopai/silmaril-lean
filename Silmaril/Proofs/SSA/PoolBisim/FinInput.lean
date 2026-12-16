module

public import Silmaril.Proofs.SSA.PoolBisim.Input

/-!
# Transferring finite observations through runs with edits

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.

Finite observations for Neel Krishnaswami's pools. A finite run can ignore
all marks. An orbit records its last environment state and, when all threads
have terminated, the entire last pool.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs

open Nom SepAlg Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {D : Finset 𝔸}

/-- A finite-run normalization theorem for equivariant goals suffices to
recover both finite observations, including the exact terminal pool. -/
theorem transfer_fin (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hK' : Known E D τ q)
    (hG : Good M sem D σ (E.part q) ∨ LocalEnabled M)
    (out : ∀ (E' : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E'.Q]
      (Z : Cfg 𝔸 S W Fml X → E'.Q → Prop) (r : E'.Q), Laws M sem E' (fun _ => False) D →
      (∀ q B N l q', ¬ E'.move q B N l true q') →
      (∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ σ q, Z σ q → Z (π • σ) (π • q)) →
      (∀ σ τ q, σ.pool.dom ≠ ∅ → Z σ q → Z τ q) →
      E'.part r = E.part q → Known E' D σ r → Known E' D τ r →
      (∃ n, Finish M sem E' D Z (σ, r, n)) →
      ∃ y, (sys M sem E').Reach (D, τ, r) y ∧ Z y.2.1 y.2.2) :
    (∀ σ' q', Ends M sem E D σ q σ' q' → Ends M sem E D τ q σ' q') ∧
      (∀ q', Covers M sem E D σ q q' → Covers M sem E D τ q q') := by
  have matchRun (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) (q' : E.Q)
      (hr : (sys M sem E).Reach (D, σ, q) (D', σ', q')) :
      Covers M sem E D τ q q' ∧ (σ'.pool.dom = ∅ → Ends M sem E D τ q σ' q') := by
    let H : E.Q → Prop := fun _ => True
    obtain ⟨b, -, hr₀⟩ := halt_reach (H := H) hr trivial
    have law : Laws M sem (E.halt H) (fun _ => False) D :=
      ⟨hW, hM, hE, hI, hsem, hK.env.halt (fun _ _ _ _ => trivial),
        fun _ _ _ h => h, fun _ _ _ _ _ _ h => h.elim⟩
    have hqb : Supports (X := (E.halt H).Q) (↑D : Set 𝔸) (q, b) :=
      fun π hπ => Prod.ext (hK.state π hπ) rfl
    have kσ : Known (E.halt H) D σ (q, b) := ⟨law.env, hK.pool, hqb⟩
    have kτ : Known (E.halt H) D τ (q, b) := ⟨law.env, hK'.pool, hqb⟩
    let Z : Cfg 𝔸 S W Fml X → (E.halt H).Q → Prop := fun ρ x =>
      ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ x.1 = π • q' ∧ (σ'.pool.dom = ∅ → ρ = π • σ')
    have equiv : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ ρ x, Z ρ x → Z (π • ρ) (π • x) := by
      rintro π hπ ρ x ⟨γ, hγ, hx, he⟩
      refine ⟨π * γ, fun a ha => ?_, ?_, fun hempty => ?_⟩
      · rw [FinPerm.mul_apply, hγ a ha, hπ a ha]
      · change π • x.1 = (π * γ) • q'
        rw [hx, mul_smul]
      · rw [he hempty, mul_smul]
    have keep : ∀ ρ ρ' x, ρ.pool.dom ≠ ∅ → Z ρ x → Z ρ' x := by
      rintro ρ ρ' x hne ⟨π, hπ, hx, he⟩
      refine ⟨π, hπ, hx, fun hempty => ?_⟩
      apply False.elim
      apply hne
      rw [he hempty, Cfg.smul_pool, FMap.smul_dom, hempty, Finset.map_empty]
    have hZ : Z σ' (q', true) :=
      ⟨1, fun _ _ => rfl, (one_smul _ q').symm, fun _ => (one_smul _ σ').symm⟩
    have fin := finish_of_reach hW subset_rfl kσ hG hr₀ hZ
    obtain ⟨⟨D'', τ', r⟩, hr', π, hπ, hq', hτ'⟩ :=
      out (E.halt H) Z (q, b) law (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1)
        equiv keep rfl kσ kτ fin
    obtain ⟨_, hr'', rfl⟩ := (halt_sim H).reach
      (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hr'
    change (sys M sem E).Reach (D, τ, q) (D'', τ', r.1) at hr''
    change r.1 = π • q' at hq'
    rw [hq'] at hr''
    refine ⟨Covers.rename hE hsem hK' hπ ⟨D'', τ', hr''⟩, fun hempty => ?_⟩
    have e : τ' = π • σ' := hτ' hempty
    rw [e] at hr''
    exact Ends.rename hE hsem hK' hπ
      ⟨by rw [Cfg.smul_pool, FMap.smul_dom, hempty, Finset.map_empty], D'', hr''⟩
  exact ⟨fun σ' q' ⟨he, D', hr⟩ => (matchRun D' σ' q' hr).2 he,
    fun q' ⟨D', σ', hr⟩ => (matchRun D' σ' q' hr).1⟩

end SSA.PoolBisim.Proofs
