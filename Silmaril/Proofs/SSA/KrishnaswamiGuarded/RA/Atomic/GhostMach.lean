module

public import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.GhostMach.Thms
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.RelabelSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLocalFirst.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolUnif2.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostMach.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

section GhostMach

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ S₁ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Ret k)] [∀ k, Nominal 𝔸 (S₁.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]

section Map

variable {S₂ : ActSig.{0}} [∀ k, Nominal 𝔸 (S₁.Arg k)] [∀ k, Nominal 𝔸 (S₂.Arg k)]
  [∀ k, Nominal 𝔸 (S₂.Ret k)]

/-- A set of outcomes read through a map that is the identity. -/
private theorem map_image_eq {α : Type} {F : α → α} {T T' : Option (Set α)} (hT : T = T')
    (hF : ∀ o, F o = o) : T.map (fun O => F '' O) = T' := by
  subst hT
  cases T with
  | none => rfl
  | some O =>
    refine congrArg some (Set.ext fun o => ⟨?_, fun ho => ⟨o, ho, hF o⟩⟩)
    rintro ⟨o', ho', rfl⟩
    rw [hF]
    exact ho'

end Map

section AnyErase

theorem proof_mem_ghostOut_erase_iff (hW1 : NomSepAlg.W1 𝔸 W) (erase : Mem → W)
    (M₀ : Machine 𝔸 S₀ W) {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ} {m : Mem}
    {O : Set (Res 𝔸 (GKind.Ret 𝔸 El γ × W))} (V : RA.View 𝔸)
    (hO : (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (erase m) = some O)
    {o : Res 𝔸 ((GKind.Ret 𝔸 El γ × RA.View 𝔸) × Mem)} :
    o ∈ ghostOut V m O ↔ ∃ b, Res.mk ∅ (b, erase m) ∈ O ∧ o = Res.mk ∅ ((b, V), m) := by
  constructor
  · rintro ⟨B, b, w', hmem, hV, hm, rfl⟩
    obtain ⟨b₀, e⟩ := Machine.withGhostT_ghost_mem hW1 hO hmem
    obtain ⟨e', hd⟩ := Res.eq_of_mk_eq_mk_empty e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    refine ⟨b, e ▸ hmem, Res.mk_eq_mk_empty ?_⟩
    rw [supp_prod, supp_prod, Finset.disjoint_union_right, Finset.disjoint_union_right]
    rw [supp_prod, Finset.disjoint_union_right] at hd
    exact ⟨⟨hd.1, hV⟩, hm⟩
  · rintro ⟨b, hmem, rfl⟩
    exact ⟨∅, b, erase m, hmem, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩

theorem proof_ghostMach_actStep_ghost (hW1 : NomSepAlg.W1 𝔸 W)
    (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) (erase : Mem → W) (M₀ : Machine 𝔸 S₀ W) {γ : GKind Srt}
    {𝓟 : GKind.Arg 𝔸 El W γ} {V V' : RA.View 𝔸} {m m' : Mem} {B : Finset 𝔸}
    {b : GKind.Ret 𝔸 El γ} :
    (ghostMach El MR erase M₀).ActStep
        (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₁ El W).withView 𝔸).Act) m B (b, V') m' ↔
      B = ∅ ∧ V' = V ∧ m' = m ∧
        ∃ O, (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (erase m) =
            some O ∧ Res.mk ∅ (b, erase m) ∈ O := by
  constructor
  · rintro ⟨O', hstep, hmem, hsub, -⟩
    obtain ⟨O, hO, rfl⟩ := Option.map_eq_some_iff.1
      ((ghostMach_step_inr MR erase M₀ γ 𝓟 V m).symm.trans hstep)
    obtain ⟨b₀, hb₀, e⟩ := (proof_mem_ghostOut_erase_iff hW1 erase M₀ V hO).1 hmem
    obtain ⟨e', hB⟩ := res_eq_empty e hsub
    obtain ⟨e'', rfl⟩ := Prod.mk.inj e'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e''
    exact ⟨hB, rfl, rfl, O, hO, hb₀⟩
  · rintro ⟨rfl, rfl, rfl, O, hO, hb⟩
    refine ⟨ghostOut (Y := GKind.Ret 𝔸 El γ) V' m' O, ?_,
      (proof_mem_ghostOut_erase_iff hW1 erase M₀ V' hO).2 ⟨b, hb, rfl⟩, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩
    erw [ghostMach_step_inr, hO]
    rfl

theorem proof_ghostMach_rstutters (hW1 : NomSepAlg.W1 𝔸 W) (MR : Machine 𝔸 (S₁.withView 𝔸) Mem)
    (erase : Mem → W) (M₀ : Machine 𝔸 S₀ W) :
    RStutters (ghostMach El MR erase M₀) (IsGhostKind 𝔸 S₁ El W) where
  same := fun k v V m B b V' m' hk h => by
    rcases k with k | γ
    · exact hk.elim
    · obtain ⟨hB, hV, hm, -⟩ := (proof_ghostMach_actStep_ghost hW1 MR erase M₀).1 h
      exact ⟨hm, hV, hB⟩
  some := fun k v V m hk hne => by
    rcases k with k | γ
    · exact hk.elim
    · obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1
        ((ghostMach_ghost_ne_none MR erase M₀).1 hne)
      obtain ⟨o, ho⟩ := Machine.withGhostT_ghost_nonempty hO
      obtain ⟨b, rfl⟩ := Machine.withGhostT_ghost_mem hW1 hO ho
      exact ⟨b, (proof_ghostMach_actStep_ghost hW1 MR erase M₀).2 ⟨rfl, rfl, rfl, O, hO, ho⟩⟩

theorem proof_ghostMach_equivariant [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₁.Arg k)]
    {MR : Machine 𝔸 (S₁.withView 𝔸) Mem} {erase : Mem → W} {M₀ : Machine 𝔸 S₀ W}
    (hMR : MR.Equivariant) (he : ∀ (π : FinPerm 𝔸) (m : Mem), erase (π • m) = π • erase m)
    (hM₀ : M₀.Equivariant) : (ghostMach El MR erase M₀).Equivariant := by
  rintro π ⟨k, x⟩ m
  cases k with
  | inl k => exact hMR π (⟨k, x⟩ : (S₁.withView 𝔸).Act) m
  | inr γ =>
    obtain ⟨𝓟, V⟩ : GKind.Arg 𝔸 El W γ × RA.View 𝔸 := x
    have hE := Machine.withGhostT_equivariantD16 (El := El) hM₀ π
      (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (erase m)
    show (ghostMach El MR erase M₀).step (⟨.inr γ, (π • 𝓟, π • V)⟩ :
        ((ghostSig 𝔸 S₁ El W).withView 𝔸).Act) (π • m) =
      ((ghostMach El MR erase M₀).step
        (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₁ El W).withView 𝔸).Act) m).map
        fun O => (π • ·) '' O
    rw [ghostMach_step_inr, ghostMach_step_inr, he]
    show ((M₀.withGhostTD16 El).step (π • (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act))
      (π • erase m)).map _ = _
    erw [hE]
    cases (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (erase m) with
    | none => rfl
    | some O => exact congrArg some (ghostOut_smul π V m O).symm

end AnyErase

end GhostMach

end RAV

end SSA
