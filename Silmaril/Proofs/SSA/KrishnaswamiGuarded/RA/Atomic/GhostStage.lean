module

public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostStage.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostStage.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

variable {semR app} {X : Type} [Nominal 𝔸 X]

theorem proof_aSafeW_observe {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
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
      (Tree.node (⟨.inl (.inr (.observe s)), 𝓟⟩ : (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).Act) κ) p := by
  refine rSafeX_ghost_observe stW_w1 hf hsup hV (fun g m hj => ?_) hκ
  obtain ⟨w₀, q, hjq, hq⟩ := hp
  obtain ⟨u, -, hu⟩ := join_assoc (join_comm hjq.1) ((over 𝔸).erase_join hj.1)
  exact ⟨(u, emp), (q.1, emp), ⟨join_comm hu, join_emp emp⟩, hnc x₀ q hq⟩

variable {Qm : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Spm : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
  {g z p : APart 𝔸 Fam Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {σ : St 𝔸 (gsigW 𝔸 Fam) X}
  {𝒱 : Views 𝔸} {m m' : Mem 𝔸} {d : WData 𝔸 (gsigW 𝔸 Fam) (CMem 𝔸 Fam) Fml X}

theorem AGoodW.proof_not_faults (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) (h : AGoodW semR app Qm Spm g D σ 𝒱 m d z) :
    ¬ RPoolFaults (machW 𝔸 Fam) (σ, 𝒱) m :=
  Good.not_faults machW_equivariant cmem_w1 hQm hSpm h

theorem AGoodW.proof_exits (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) {B : Finset 𝔸} {x : X} {V' : RA.View 𝔸}
    (h : AGoodW semR app Qm Spm g D σ 𝒱 m d z)
    (hx : RPoolExitsV (machW 𝔸 Fam) (σ, 𝒱) m B x V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸) (D₁ : Finset 𝔸)
      (p₁ : APart 𝔸 Fam Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ D ⊆ D₁ ∧ (x₁, V₁, p₁) ∈ Qm D₁ :=
  Good.exits machW_equivariant cmem_w1 hQm hSpm h hx

theorem proof_aSafeW_not_faults [Nonempty Fml] (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    {c : Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X} (hs : ASafeW semR app Qm Spm D V c p)
    (hj : Join p g z) (hcell : z.1.2 = FMap.empty) (hh : z.2.1 = FMap.empty)
    (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) :
    ¬ RPoolFaults (machW 𝔸 Fam) (St.init (Tree.forget c), Views.init V) z.1.1 := by
  obtain ⟨F₀⟩ := ‹Nonempty Fml›
  exact AGoodW.proof_not_faults hQm hSpm
    (Good.init (MB := besideW 𝔸 Fam) (W := atExtW semR app) (fun _ => F₀) (fun _ => F₀) hs
      (atInv_emp hcell) (join_comm (join_emp g)) hj hh hl hz)

theorem proof_aSafeW_exits [Nonempty Fml] (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    {c : Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X} (hs : ASafeW semR app Qm Spm D V c p)
    (hj : Join p g z) (hcell : z.1.2 = FMap.empty) (hh : z.2.1 = FMap.empty)
    (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) {B : Finset 𝔸} {x : X}
    {V' : RA.View 𝔸}
    (hx : RPoolExitsV (machW 𝔸 Fam) (St.init (Tree.forget c), Views.init V) z.1.1 B x V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸) (D₁ : Finset 𝔸)
      (p₁ : APart 𝔸 Fam Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ D ⊆ D₁ ∧ (x₁, V₁, p₁) ∈ Qm D₁ := by
  obtain ⟨F₀⟩ := ‹Nonempty Fml›
  exact AGoodW.proof_exits hQm hSpm
    (Good.init (MB := besideW 𝔸 Fam) (W := atExtW semR app) (fun _ => F₀) (fun _ => F₀) hs
      (atInv_emp hcell) (join_comm (join_emp g)) hj hh hl hz) hx

end Atomic

end RAV

end SSA
