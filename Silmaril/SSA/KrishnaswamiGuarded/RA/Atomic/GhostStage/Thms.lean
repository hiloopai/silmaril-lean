module

public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostStage.Defs
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.RA.Atomic.GhostStage

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostStage.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

variable {semR app} {X : Type} [Nominal 𝔸 X]

/-- **The node `observe` of the stage.**  The family is functional and has `NoCell`.  The part of
the thread, read by erasing its memory and keeping its cells, has a part in the family at `x₀`.
What follows at `x₀` is safe with the same part at the same view.  Then the node is safe: the
ghost step reads the erased memory with no cell, where the family still holds at `x₀`. -/
theorem aSafeW_observe {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml} {s : Std.sigD16.Ty}
    {𝓟 : SSA.Fam 𝔸 (TyDen (Std.base 𝔸) s) (StW 𝔸 Fam)} {x₀ : TyDen (Std.base 𝔸) s}
    {κ : (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R ⟨.inl (.inr (.observe s)), 𝓟⟩ →
      Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X}
    (hf : 𝓟.Functional) (hnc : NoCell 𝓟)
    (hsup : Supports (↑D : Set 𝔸)
      (Tree.node (⟨.inl (.inr (.observe s)), 𝓟⟩ : (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hp : ∃ w₀ q : StW 𝔸 Fam, Join w₀ q ((over 𝔸).erase p.1.1, p.1.2) ∧ q ∈ 𝓟.sat x₀)
    (hκ : ∀ D', D ⊆ D' → ASafeW semR app Q Sp D' V (κ x₀) p) :
    ASafeW semR app Q Sp D V
      (Tree.node (⟨.inl (.inr (.observe s)), 𝓟⟩ : (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).Act) κ) p :=
  proof_aSafeW_observe hf hnc hsup hV hp hκ

section Names

variable
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)

include hsem happ in
/-- **RA-safety with the ghost step is equivariant.** -/
theorem ASafeW.smul {Q Q' : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp Sp' : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X}
    {p : APart 𝔸 Fam Fml} (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : ASafeW semR app Q Sp D V c p) :
    ASafeW semR app Q' Sp' (D.map π.toEmbedding) (π • V) (π • c) (π • p) :=
  RSafeX.smul machWC_equivariant (atFam_equiv hsem happ).ghost hsem π hQ hSp hs

/-- **The law of known names**, with the ghost step. -/
theorem ASafeW.names {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X}
    {p : APart 𝔸 Fam Fml} (hs : ASafeW semR app Q Sp D V c p) (hp : supp p ⊆ D) :
    ASafeW semR app (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D})
      (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) D V c p :=
  RSafeX.names cmem_w1 atFam_names.ghost hs hp

include hsem happ in
/-- **Names can be forgotten**, with the ghost step. -/
theorem ASafeW.forget_names
    {Q₀ : Set (X × RA.View 𝔸 × APart 𝔸 Fam Fml)} {S₀ : Set (RA.View 𝔸 × APart 𝔸 Fam Fml)}
    {D s : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X}
    {p : APart 𝔸 Fam Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp p ⊆ D)
    (hs : ASafeW semR app (fun _ => Q₀) (fun _ => S₀) (D ∪ s) V c p) :
    ASafeW semR app (namesPostR Q₀) (namesStopR S₀) D V c p :=
  RSafeX.forget_names machWC_equivariant cmem_w1 (atFam_equiv hsem happ).ghost
    (atFam_forget hsem happ).ghost hsem hQ hS hc hV hp hs

end Names

variable {Qm : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Spm : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
  {g z p : APart 𝔸 Fam Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {σ : St 𝔸 (gsigW 𝔸 Fam) X}
  {𝒱 : Views 𝔸} {m m' : Mem 𝔸} {d : WData 𝔸 (gsigW 𝔸 Fam) (CMem 𝔸 Fam) Fml X}

/-- **(RA-K), a step**, with the ghost step: each step of the RA pool on `machW`, with new names
that avoid the names known, keeps the world. -/
theorem AGoodW.step (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) {c c' : St 𝔸 (gsigW 𝔸 Fam) X × Views 𝔸}
    {B : Finset 𝔸} (h : AGoodW semR app Qm Spm g D c.1 c.2 m d z)
    (hstep : RPoolStep (machW 𝔸 Fam) c m B c' m') (hB : Disjoint B D) :
    ∃ D' d' z', D ⊆ D' ∧ AGoodW semR app Qm Spm g D' c'.1 c'.2 m' d' z' :=
  Good.step cmem_w1 hQm hSpm h hstep hB

/-- **(RA-K) with the ghost step.**  From a good configuration no run of the pool on `machW`
faults: no run has a race, none fails the check of a thread node, and no `observe` faults. -/
theorem AGoodW.not_faults (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) (h : AGoodW semR app Qm Spm g D σ 𝒱 m d z) :
    ¬ RPoolFaults (machW 𝔸 Fam) (σ, 𝒱) m :=
  AGoodW.proof_not_faults hQm hSpm h

/-- A run that exits, up to its names, with the ghost step. -/
theorem AGoodW.exits (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) {B : Finset 𝔸} {x : X} {V' : RA.View 𝔸}
    (h : AGoodW semR app Qm Spm g D σ 𝒱 m d z)
    (hx : RPoolExitsV (machW 𝔸 Fam) (σ, 𝒱) m B x V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸) (D₁ : Finset 𝔸)
      (p₁ : APart 𝔸 Fam Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ D ⊆ D₁ ∧ (x₁, V₁, p₁) ∈ Qm D₁ :=
  AGoodW.proof_exits hQm hSpm h hx

/-- **A closed program with ghost nodes that is RA-safe has no run that faults**, on the machine
of the stage with the ghost step.  The whole has no cell of an atomic location, no handle and no
lock. -/
theorem aSafeW_not_faults [Nonempty Fml] (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    {c : Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X} (hs : ASafeW semR app Qm Spm D V c p)
    (hj : Join p g z) (hcell : z.1.2 = FMap.empty) (hh : z.2.1 = FMap.empty)
    (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) :
    ¬ RPoolFaults (machW 𝔸 Fam) (St.init (Tree.forget c), Views.init V) z.1.1 :=
  proof_aSafeW_not_faults hQm hSpm hs hj hcell hh hl hz

/-- **A closed program with ghost nodes that is RA-safe returns what its postcondition says**, up
to the new names of the run. -/
theorem aSafeW_exits [Nonempty Fml] (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    {c : Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X} (hs : ASafeW semR app Qm Spm D V c p)
    (hj : Join p g z) (hcell : z.1.2 = FMap.empty) (hh : z.2.1 = FMap.empty)
    (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) {B : Finset 𝔸} {x : X}
    {V' : RA.View 𝔸}
    (hx : RPoolExitsV (machW 𝔸 Fam) (St.init (Tree.forget c), Views.init V) z.1.1 B x V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸) (D₁ : Finset 𝔸)
      (p₁ : APart 𝔸 Fam Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ D ⊆ D₁ ∧ (x₁, V₁, p₁) ∈ Qm D₁ :=
  proof_aSafeW_exits hQm hSpm hs hj hcell hh hl hz hx

end Atomic

end RAV

end SSA
