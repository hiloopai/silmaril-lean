module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.WorldAt.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldStep.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Clauses.Thms
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.Atomic.WorldAt.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/WorldAt.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## The invariant -/

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

variable {semR app}

/-! ## The four cases of (RA-K) -/

variable {D : Finset 𝔸} {V : RA.View 𝔸} {p x G Gx z : APart 𝔸 Fam Fml}

/-- **(RA-K), `alloc_at`.** -/
theorem Protocols.extra_allocAt {v : Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸}
    (hI : AtInv semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hv : supp (𝔸 := 𝔸) v ⊆ D)
    (hc : Protocols.allocAtHolds semR app v D V p K) :
    (mach 𝔸).step (⟨.inr .allocAt, (v, V)⟩ : (asigV 𝔸).Act) z.1.1 ≠ none ∧
      ∀ (B : Finset 𝔸) (b : 𝔸) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (mach 𝔸).ActStep (⟨.inr .allocAt, (v, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Goes G z semR app D K b V' m' :=
  Protocols.proof_extra_allocAt hI hxG hj hz hV hv hc

/-! ## The extension, and the world of the stage -/

variable (semR app) in
/-- **The extension of the world for the atomic locations.** -/
def Protocols.atExt : WExt (besideC 𝔸 Fam) (Protocols.atFam semR app) where
  Inv := AtInv semR app
  base _ hI hstep := hI.congr (ActStep.ofC hstep).1
  extra := by exact (Protocols.proof_atExt semR app).extra

variable {X : Type} [Nominal 𝔸 X]

variable (semR app) in
/-- **The world of the stage**: the world of the RA pool on the machine with atomic locations,
with the invariant of the atomic locations. -/
abbrev Protocols.AGood (Qm : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X) (Spm : RPostS 𝔸 (CMem 𝔸 Fam) Fml) :=
  Good (X := X) (besideC 𝔸 Fam) semR (Protocols.atExt semR app) Qm Spm

variable {Qm : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Spm : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
  {g : APart 𝔸 Fam Fml} {σ : St 𝔸 (asig 𝔸) X} {𝒱 : Views 𝔸} {m m' : Mem 𝔸}
  {d : WData 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml X}

/-- **(RA-K), no fault.**  A good configuration of the RA pool on the machine with atomic
locations does not fault.  A race is a fault of this machine: there is none. -/
theorem Protocols.AGood.not_fault (h : Protocols.AGood semR app Qm Spm g D σ 𝒱 m d z) :
    ¬ RPoolFault (mach 𝔸) (σ, 𝒱) m :=
  Good.not_fault h

/-- **(RA-K), a step.**  Each step of the RA pool on the machine with atomic locations, with new
names that avoid the names known, keeps the world. -/
theorem Protocols.AGood.step (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) {c c' : St 𝔸 (asig 𝔸) X × Views 𝔸}
    {B : Finset 𝔸} (h : Protocols.AGood semR app Qm Spm g D c.1 c.2 m d z)
    (hstep : RPoolStep (mach 𝔸) c m B c' m') (hB : Disjoint B D) :
    ∃ D' d' z', D ⊆ D' ∧ Protocols.AGood semR app Qm Spm g D' c'.1 c'.2 m' d' z' :=
  Good.step cmem_w1 hQm hSpm h hstep hB

/-- **(RA-K) for the RA pool with atomic locations.**  From a good configuration no run faults:
no run has a race, and no run fails the check of a thread node. -/
theorem Protocols.AGood.not_faults (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) (h : Protocols.AGood semR app Qm Spm g D σ 𝒱 m d z) :
    ¬ RPoolFaults (mach 𝔸) (σ, 𝒱) m :=
  Good.not_faults equivariant cmem_w1 hQm hSpm h

/-- **A run that exits, up to its names**, for the RA pool with atomic locations: from a good
configuration it has the outcome of a run at whose end the main thread has its postcondition. -/
theorem Protocols.AGood.exits (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) {B : Finset 𝔸} {x : X} {V' : RA.View 𝔸}
    (h : Protocols.AGood semR app Qm Spm g D σ 𝒱 m d z)
    (hx : RPoolExitsV (mach 𝔸) (σ, 𝒱) m B x V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸) (D₁ : Finset 𝔸)
      (p₁ : APart 𝔸 Fam Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ D ⊆ D₁ ∧ (x₁, V₁, p₁) ∈ Qm D₁ :=
  Good.exits equivariant cmem_w1 hQm hSpm h hx

end Atomic

end RAV

end SSA
