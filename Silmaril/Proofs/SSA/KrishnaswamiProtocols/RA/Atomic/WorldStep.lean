module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.WorldStep.Thms
public import Silmaril.SSA.Krishnaswami599.RA.Atomic.World.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolParts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/WorldStep.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {MR₀ : Machine 𝔸 (S.withView 𝔸) Mem₀} {MR : Machine 𝔸 (S.withView 𝔸) Mem}
  {MB : Beside MR₀ MR} {semR : RSem 𝔸 Mem Fml} {E : XFam 𝔸 S Mem Fml} {W : WExt MB E}
  {Qm : RPostQ 𝔸 Mem Fml X} {Spm : RPostS 𝔸 Mem Fml} {g : Part 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {m m' : Mem₀} {d : WData 𝔸 S Mem Fml X} {z : Part 𝔸 Mem Fml}

theorem Good.proof_exits (hE : MR₀.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    {B : Finset 𝔸} {x : X} {V : RA.View 𝔸} (h : Good MB semR W Qm Spm g D σ 𝒱 m d z)
    (hx : RPoolExitsV MR₀ (σ, 𝒱) m B x V m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem₀) (D₁ : Finset 𝔸)
      (p₁ : Part 𝔸 Mem Fml),
      Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧ D ⊆ D₁ ∧ (x₁, V₁, p₁) ∈ Qm D₁ := by
  obtain ⟨B₁, x₁, m₁, c₁, a₁, hch, hR, hd, heq⟩ :=
    RPoolExitsV.chain hE
      (fun c m (a : Finset 𝔸 × WData 𝔸 S Mem Fml X × Part 𝔸 Mem Fml) =>
        Good MB semR W Qm Spm g a.1 c.1 c.2 m a.2.1 a.2.2)
      (fun a => a.1) (fun a _ a' => a.1 ⊆ a'.1)
      (fun c m a B c' m' hG hs hB => by
        obtain ⟨D', d', z', hDD, h'⟩ := Good.step hW1 hQm hSpm hG hs hB
        exact ⟨(D', d', z'), hDD, h'⟩)
      hx (a := (D, d, z)) h
  have hsub : ∀ {a a' : Finset 𝔸 × WData 𝔸 S Mem Fml X × Part 𝔸 Mem Fml} {B' : Finset 𝔸},
      Machine.Chain (fun a _ a' => a.1 ⊆ a'.1) a B' a' → a.1 ⊆ a'.1 := by
    intro a a' B' hc
    induction hc with
    | refl => exact Finset.Subset.refl _
    | step h1 _ ih => exact Finset.Subset.trans h1 ih
  exact ⟨B₁, x₁, _, m₁, a₁.1, _, heq, hsub hch, (hR.done hd).1⟩

end RAV

end SSA
