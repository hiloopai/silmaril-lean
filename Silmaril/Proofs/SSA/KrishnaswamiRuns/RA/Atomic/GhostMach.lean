module

public import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.GhostMach.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostMach.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

section GhostMach

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ S₁ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Ret k)] [∀ k, Nominal 𝔸 (S₁.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]

theorem proof_ghostMach_ghost_ne_none (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) (erase : Mem → W)
    (M₀ : Machine 𝔸 S₀ W) {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ} {V : RA.View 𝔸} {m : Mem} :
    (ghostMach El MR erase M₀).step
        (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₁ El W).withView 𝔸).Act) m ≠ none ↔
      (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (erase m) ≠ none := by
  refine ⟨fun h hn => h ((ghostMach_step_inr MR erase M₀ γ 𝓟 V m).trans
      (congrArg (Option.map _) hn)),
    fun h hn => h (Option.map_eq_none_iff.1
      ((ghostMach_step_inr MR erase M₀ γ 𝓟 V m).symm.trans hn))⟩

section Map

variable {S₂ : ActSig.{0}} [∀ k, Nominal 𝔸 (S₁.Arg k)] [∀ k, Nominal 𝔸 (S₂.Arg k)]
  [∀ k, Nominal 𝔸 (S₂.Ret k)]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_ghostMap_retBij {f : ActSig.Hom 𝔸 S₁ S₂} (hf : f.RetBij) :
    (ghostMap El W f).RetBij := by
  intro k
  rcases k with k | γ
  · exact hf k
  · exact Function.bijective_id

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_ghostMap_inj {f : ActSig.Hom 𝔸 S₁ S₂} (hi : f.Inj) : (ghostMap El W f).Inj := by
  refine ⟨?_, fun k => ?_⟩
  · rintro (k | γ) (k' | γ') h
    · have h' : (Sum.inl (f.kind k) : S₂.Kind ⊕ GKind Srt) = Sum.inl (f.kind k') := h
      exact congrArg Sum.inl (hi.1 (Sum.inl.inj h'))
    · have h' : (Sum.inl (f.kind k) : S₂.Kind ⊕ GKind Srt) = Sum.inr γ' := h
      exact (Sum.inl_ne_inr h').elim
    · have h' : (Sum.inr γ : S₂.Kind ⊕ GKind Srt) = Sum.inl (f.kind k') := h
      exact (Sum.inr_ne_inl h').elim
    · have h' : (Sum.inr γ : S₂.Kind ⊕ GKind Srt) = Sum.inr γ' := h
      exact congrArg Sum.inr (Sum.inr.inj h')
  · rcases k with k | γ
    · exact hi.2 k
    · exact Function.injective_id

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

theorem proof_ghostMach_restrict (f : ActSig.Hom 𝔸 S₁ S₂) (MR : Machine 𝔸 (S₂.withView 𝔸) Mem)
    (erase : Mem → W) (M₀ : Machine 𝔸 S₀ W) :
    (ghostMach El MR erase M₀).restrict (ghostMap El W f).withView =
      ghostMach El (MR.restrict f.withView) erase M₀ := by
  have hext : ∀ {M₁ M₂ : Machine 𝔸 ((ghostSig 𝔸 S₁ El W).withView 𝔸) Mem},
      M₁.step = M₂.step → M₁ = M₂ := by
    rintro ⟨s₁⟩ ⟨s₂⟩ h
    exact congrArg _ h
  refine hext (funext fun a => funext fun m => ?_)
  obtain ⟨k, x⟩ := a
  rcases k with k | γ
  · rfl
  · refine map_image_eq rfl fun o => ?_
    induction o using Res.ind with
    | h B y => rfl

theorem proof_ghostMach_restrict_ghostIncl (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) (erase : Mem → W)
    (M₀ : Machine 𝔸 S₀ W) :
    (ghostMach El MR erase M₀).restrict (ghostIncl 𝔸 S₁ El W).withView = MR := by
  have hext : ∀ {M₁ M₂ : Machine 𝔸 (S₁.withView 𝔸) Mem}, M₁.step = M₂.step → M₁ = M₂ := by
    rintro ⟨s₁⟩ ⟨s₂⟩ h
    exact congrArg _ h
  refine hext (funext fun a => funext fun m => ?_)
  obtain ⟨k, x⟩ := a
  have hid : ∀ o, Res.map (Machine.backOut (W := Mem) (ghostIncl 𝔸 S₁ El W).withView k)
      (Machine.backOut_smul (ghostIncl 𝔸 S₁ El W).withView k) o = o := fun o => by
    induction o using Res.ind with
    | h B x => rfl
  show Option.map (fun O => Res.map
      (Machine.backOut (W := Mem) (ghostIncl 𝔸 S₁ El W).withView k)
      (Machine.backOut_smul (ghostIncl 𝔸 S₁ El W).withView k) '' O)
      (MR.step (⟨k, x⟩ : (S₁.withView 𝔸).Act) m) = MR.step (⟨k, x⟩ : (S₁.withView 𝔸).Act) m
  exact map_image_eq rfl hid

end Map

section Over

variable [∀ k, Nominal 𝔸 (S₀.Arg k)] {M₀ : Machine 𝔸 S₀ W} (R : Over M₀ Mem)

theorem Over.proof_machT_eq_ghostMach : R.machT El = ghostMach El R.MR R.erase M₀ := by
  have hext : ∀ {M₁ M₂ : Machine 𝔸 ((ghostSig 𝔸 S₀ El W).withView 𝔸) Mem},
      M₁.step = M₂.step → M₁ = M₂ := by
    rintro ⟨s₁⟩ ⟨s₂⟩ h
    exact congrArg _ h
  refine hext (funext fun a => funext fun m => ?_)
  obtain ⟨k, x⟩ := a
  rcases k with k | γ
  · rfl
  · rfl

theorem Over.proof_ghostMach_actStep_ghost (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) {γ : GKind Srt}
    {𝓟 : GKind.Arg 𝔸 El W γ} {V V' : RA.View 𝔸} {m m' : Mem} {B : Finset 𝔸}
    {b : GKind.Ret 𝔸 El γ} :
    (ghostMach El MR R.erase M₀).ActStep
        (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₁ El W).withView 𝔸).Act) m B (b, V') m' ↔
      B = ∅ ∧ V' = V ∧ m' = m ∧
        ∃ O, (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m) =
            some O ∧ Res.mk ∅ (b, R.erase m) ∈ O := by
  constructor
  · rintro ⟨O', hstep, hmem, hsub, -⟩
    obtain ⟨O, hO, rfl⟩ := Option.map_eq_some_iff.1
      ((ghostMach_step_inr MR R.erase M₀ γ 𝓟 V m).symm.trans hstep)
    obtain ⟨b₀, hb₀, e⟩ := (R.mem_ghostOut_iff V hO).1 hmem
    obtain ⟨e', hB⟩ := res_eq_empty e hsub
    obtain ⟨e'', rfl⟩ := Prod.mk.inj e'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e''
    exact ⟨hB, rfl, rfl, O, hO, hb₀⟩
  · rintro ⟨rfl, rfl, rfl, O, hO, hb⟩
    refine ⟨ghostOut (Y := GKind.Ret 𝔸 El γ) V' m' O, ?_,
      (R.mem_ghostOut_iff V' hO).2 ⟨b, hb, rfl⟩, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩
    rw [ghostMach_step_inr, hO]
    rfl

theorem Over.proof_ghostMach_rstutters (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) :
    RStutters (ghostMach El MR R.erase M₀) (IsGhostKind 𝔸 S₁ El W) where
  same := fun k v V m B b V' m' hk h => by
    rcases k with k | γ
    · exact hk.elim
    · obtain ⟨hB, hV, hm, -⟩ := (R.proof_ghostMach_actStep_ghost MR).1 h
      exact ⟨hm, hV, hB⟩
  some := fun k v V m hk hne => by
    rcases k with k | γ
    · exact hk.elim
    · obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1
        ((proof_ghostMach_ghost_ne_none MR R.erase M₀).1 hne)
      obtain ⟨o, ho⟩ := Machine.withGhostT_ghost_nonempty hO
      obtain ⟨b, rfl⟩ := Machine.withGhostT_ghost_mem R.sc_w1 hO ho
      exact ⟨b, (R.proof_ghostMach_actStep_ghost MR).2 ⟨rfl, rfl, rfl, O, hO, ho⟩⟩

end Over

end GhostMach

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_machG_restrict_inclG : (machG 𝔸).restrict (inclG 𝔸).withView = (overT 𝔸).MR := by
  have h1 : (machG 𝔸).restrict (inclG 𝔸).withView =
      ghostMach (TyDen (Std.base 𝔸)) ((mach 𝔸).restrict (incl 𝔸)) (over 𝔸).erase
        (Std.machD16 𝔸) :=
    proof_ghostMach_restrict (inclA 𝔸) (mach 𝔸) (over 𝔸).erase (Std.machD16 𝔸)
  rw [restrict_incl] at h1
  exact h1.trans ((over 𝔸).proof_machT_eq_ghostMach (El := TyDen (Std.base 𝔸))).symm

end Atomic

end RAV

end SSA
