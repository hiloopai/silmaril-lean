module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldAt.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/WorldAt.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

variable {semR app}

variable {D : Finset 𝔸} {V : RA.View 𝔸} {p x G Gx z : APart 𝔸 Fam Fml}

variable {X : Type} [Nominal 𝔸 X]

variable {Qm : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Spm : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
  {g : APart 𝔸 Fam Fml} {σ : St 𝔸 (asig 𝔸) X} {𝒱 : Views 𝔸} {m m' : Mem 𝔸}
  {d : WData 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml X}

theorem Protocols.proof_aSafe_not_faults [Nonempty Fml] (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (hs : Protocols.ASafe semR app Qm Spm D V c p)
    (hj : Join p g z) (hcell : z.1.2 = FMap.empty) (hh : z.2.1 = FMap.empty)
    (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) :
    ¬ RPoolFaults (mach 𝔸) (St.init (Tree.forget c), Views.init V) z.1.1 := by
  obtain ⟨F₀⟩ := ‹Nonempty Fml›
  exact Protocols.AGood.not_faults hQm hSpm
    (Good.init (MB := besideC 𝔸 Fam) (W := Protocols.atExt semR app) (fun _ => F₀) (fun _ => F₀) hs
      (atInv_emp hcell) (join_comm (join_emp g)) hj hh hl hz)

theorem proof_aSafe_exits [Nonempty Fml] (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (hs : Protocols.ASafe semR app Qm Spm D V c p)
    (hj : Join p g z) (hcell : z.1.2 = FMap.empty) (hh : z.2.1 = FMap.empty)
    (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) {B : Finset 𝔸} {x : X}
    {V' : RA.View 𝔸}
    (hx : RPoolExitsV (mach 𝔸) (St.init (Tree.forget c), Views.init V) z.1.1 B x V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸) (D₁ : Finset 𝔸)
      (p₁ : APart 𝔸 Fam Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ D ⊆ D₁ ∧ (x₁, V₁, p₁) ∈ Qm D₁ := by
  obtain ⟨F₀⟩ := ‹Nonempty Fml›
  exact Protocols.AGood.exits hQm hSpm
    (Good.init (MB := besideC 𝔸 Fam) (W := Protocols.atExt semR app) (fun _ => F₀) (fun _ => F₀) hs
      (atInv_emp hcell) (join_comm (join_emp g)) hj hh hl hz) hx

end Atomic

end RAV

end SSA
