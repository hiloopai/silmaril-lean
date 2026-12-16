module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Triple.Thms

/-!
# Reusing a proof with the earlier allocation rule

Silmaril compatibility proofs for Neel Krishnaswami’s `ssa-v2` at `bed92cca`
and `1e57f9a6`, `lean/SSA/RA/Atomic/{Clauses,Triple}.lean`.
-/

public section

namespace SSA.RAV.Atomic

open Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}
  {D : Finset 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

theorem Protocols.allocAtHolds.proof_of_fixed {v : Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸}
    (h : allocAtHolds599 semR app v D V p K) : Protocols.allocAtHolds semR app v D V p K := by
  obtain ⟨F, hF, hp, pF, p₀, hj, hnext⟩ := h
  intro l hl t ht
  refine ⟨F, hp, pF, p₀, hj, ?_⟩
  rw [Finset.union_eq_left.mpr hF]
  exact hnext l hl t ht

theorem Protocols.ASafe.proof_of_fixed {X : Type} [Nominal 𝔸 X] {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X}
    {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    (h : ASafe599 semR app Q Sp D V c p) : Protocols.ASafe semR app Q Sp D V c p := by
  refine RSafeX.coind (MR := machC 𝔸 Fam) (R := ASafe599 (X := X) semR app) ?_ h
  intro Q Sp D V c p hs
  have step := hs.unfold
  refine ⟨step.sup, step.view, ?_, ?_⟩
  · intro ho
    apply step.old
    intro k v κ e
    have hn := ho k v κ e
    rcases k with k | (_ | _ | _ | _)
    · rfl
    all_goals cases hn
  · intro k v κ C e hC
    rcases k with k | (_ | _ | _ | _)
    · cases hC
    · obtain rfl := Option.some.inj hC
      change Protocols.allocAtHolds semR app v D V p
        (fun D₁ V₁ b p₁ => ASafe599 semR app Q Sp D₁ V₁ (κ b) p₁)
      refine Protocols.allocAtHolds.proof_of_fixed ?_
      exact step.extra _ v κ (allocAtCl599 semR app) e rfl
    all_goals exact step.extra _ v κ C e hC

end SSA.RAV.Atomic
