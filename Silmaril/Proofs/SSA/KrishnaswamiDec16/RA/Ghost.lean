module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Ghost.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem proof_withGhostT_ghost_mem (hW1 : NomSepAlg.W1 𝔸 W) {γ : GKind Srt}
    {𝓟 : GKind.Arg 𝔸 El W γ} {w : W}
    {O : Set (Res 𝔸 (GKind.Ret 𝔸 El γ × W))}
    (h : (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) w = some O)
    {o : Res 𝔸 (GKind.Ret 𝔸 El γ × W)} (ho : o ∈ O) :
    ∃ b : GKind.Ret 𝔸 El γ, o = Res.mk ∅ (b, w) := by
  have hT : TStepD16 𝔸 S₀ El W ⟨.inr γ, 𝓟⟩ :=
    only_mem (M := M₀.withGhost El) (w := w) (by
      show (M₀.withGhostTD16 El).step _ w ≠ none
      rw [h]
      exact Option.some_ne_none O)
  have h' : (M₀.withGhost El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) w = some O :=
    (only_step_of (M := M₀.withGhost El) hT w).symm.trans h
  cases γ with
  | inhale s => exact hT.elim
  | exhale s => exact hT.elim
  | new => exact hT.elim
  | observe s =>
    have hO : observeSet (A := El s) 𝓟 w = O := orFault_eq_some h'
    subst hO
    obtain ⟨a, w', p, hj, hp, -⟩ := id ho
    rw [observeSet_eq (A := El s) hT hj hp hW1] at ho
    exact ⟨a, Set.mem_singleton_iff.1 ho⟩

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem proof_withGhostT_actStep_ghost (hW1 : NomSepAlg.W1 𝔸 W) {γ : GKind Srt}
    {𝓟 : GKind.Arg 𝔸 El W γ} {w w' : W} {B : Finset 𝔸}
    {b : GKind.Ret 𝔸 El γ}
    (h : (M₀.withGhostTD16 El).ActStep (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) w B b w') :
    w' = w ∧ B = ∅ := by
  obtain ⟨O, hO, hmem, hsub, -⟩ := h
  obtain ⟨b₀, e⟩ := proof_withGhostT_ghost_mem hW1 hO hmem
  obtain ⟨e', hB⟩ := res_eq_empty e hsub
  exact ⟨(Prod.mk.inj e').2, hB⟩

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem proof_withGhostT_observe_mem (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W} {w : W}
    {b : El s} :
    (∃ O, (M₀.withGhostTD16 El).step (⟨.inr (.observe s), 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) w = some O ∧
        Res.mk ∅ (b, w) ∈ O) ↔
      𝓟.Functional ∧ ∃ w₀ p, Join w₀ p w ∧ p ∈ 𝓟.sat b := by
  constructor
  · rintro ⟨O, hO, hmem⟩
    have hT : TStepD16 𝔸 S₀ El W ⟨.inr (.observe s), 𝓟⟩ :=
      only_mem (M := M₀.withGhost El) (w := w) (by
        show (M₀.withGhostTD16 El).step _ w ≠ none
        rw [hO]
        exact Option.some_ne_none O)
    have hO' : orFault (observeSet (A := El s) 𝓟 w) = some O :=
      (only_step_of (M := M₀.withGhost El) hT w).symm.trans hO
    obtain rfl := orFault_eq_some hO'
    obtain ⟨a, w₀, p, hj, hp, e⟩ := hmem
    obtain ⟨e', -⟩ := Res.eq_of_mk_eq_mk_empty e.symm
    obtain ⟨rfl, -⟩ := Prod.mk.inj e'
    exact ⟨hT, w₀, p, hj, hp⟩
  · rintro ⟨hf, w₀, p, hj, hp⟩
    have hT : TStepD16 𝔸 S₀ El W ⟨.inr (.observe s), 𝓟⟩ := hf
    refine ⟨{Res.mk ∅ (b, w)}, (only_step_of (M := M₀.withGhost El) hT w).trans ?_, rfl⟩
    show orFault (observeSet (A := El s) 𝓟 w) = _
    rw [observeSet_eq hf hj hp hW1, orFault_singleton]
    rfl

end Machine

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section GhostOut

variable {W Mem Y : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Y]

theorem proof_ghostOut_smul_mem (π : FinPerm 𝔸) {V : RA.View 𝔸} {m : Mem} {O : Set (Res 𝔸 (Y × W))}
    {o : Res 𝔸 ((Y × RA.View 𝔸) × Mem)} (h : o ∈ ghostOut V m O) :
    π • o ∈ ghostOut (π • V) (π • m) ((π • ·) '' O) := by
  obtain ⟨B, b, w', hmem, hV, hm, rfl⟩ := h
  refine ⟨B.map π.toEmbedding, π • b, π • w', ⟨_, hmem, Res.smul_mk π B (b, w')⟩, ?_, ?_,
    Res.smul_mk π B ((b, V), m)⟩
  · rw [supp_smul]
    exact (Finset.disjoint_map _).2 hV
  · rw [supp_smul]
    exact (Finset.disjoint_map _).2 hm

theorem proof_ghostOut_smul (π : FinPerm 𝔸) (V : RA.View 𝔸) (m : Mem) (O : Set (Res 𝔸 (Y × W))) :
    (π • ·) '' ghostOut V m O = ghostOut (π • V) (π • m) ((π • ·) '' O) := by
  refine Set.Subset.antisymm ?_ fun o ho => ?_
  · rintro _ ⟨o, ho, rfl⟩
    exact proof_ghostOut_smul_mem π ho
  · have h := proof_ghostOut_smul_mem π⁻¹ ho
    rw [inv_smul_smul, inv_smul_smul, Set.image_image] at h
    simp only [inv_smul_smul, Set.image_id'] at h
    exact ⟨π⁻¹ • o, h, smul_inv_smul π o⟩

end GhostOut

namespace Over

variable {S₀ : ActSig.{0}} {Srt : Type} {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)]
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M₀ Mem)

theorem proof_machT_step_inr (γ : GKind Srt) (𝓟 : GKind.Arg 𝔸 El W γ) (V : RA.View 𝔸)
    (m : Mem) :
    (R.machT El).step (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m =
      ((M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m)).map
        (ghostOut V m) :=
  rfl

theorem proof_machT_ghost_ne_none {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ}
    {V : RA.View 𝔸} {m : Mem} :
    (R.machT El).step (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m ≠ none ↔
      (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m) ≠ none := by
  refine ⟨fun h hn => h ((R.proof_machT_step_inr γ 𝓟 V m).trans (congrArg (Option.map _) hn)),
    fun h hn => h (Option.map_eq_none_iff.1 ((R.proof_machT_step_inr γ 𝓟 V m).symm.trans hn))⟩

theorem proof_mem_ghostOut_iff {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ} {m : Mem}
    {O : Set (Res 𝔸 (GKind.Ret 𝔸 El γ × W))} (V : RA.View 𝔸)
    (hO : (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m) = some O)
    {o : Res 𝔸 ((GKind.Ret 𝔸 El γ × RA.View 𝔸) × Mem)} :
    o ∈ ghostOut V m O ↔
      ∃ b, Res.mk ∅ (b, R.erase m) ∈ O ∧ o = Res.mk ∅ ((b, V), m) := by
  constructor
  · rintro ⟨B, b, w', hmem, hV, hm, rfl⟩
    obtain ⟨b₀, e⟩ := Machine.proof_withGhostT_ghost_mem R.sc_w1 hO hmem
    obtain ⟨e', hd⟩ := Res.eq_of_mk_eq_mk_empty e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    refine ⟨b, e ▸ hmem, Res.mk_eq_mk_empty ?_⟩
    rw [supp_prod, supp_prod, Finset.disjoint_union_right, Finset.disjoint_union_right]
    rw [supp_prod, Finset.disjoint_union_right] at hd
    exact ⟨⟨hd.1, hV⟩, hm⟩
  · rintro ⟨b, hmem, rfl⟩
    exact ⟨∅, b, R.erase m, hmem, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩

theorem proof_machT_actStep_ghost {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ}
    {V V' : RA.View 𝔸} {m m' : Mem} {B : Finset 𝔸} {b : GKind.Ret 𝔸 El γ} :
    (R.machT El).ActStep (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m B (b, V') m' ↔
      B = ∅ ∧ V' = V ∧ m' = m ∧
        ∃ O, (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m) = some O ∧
          Res.mk ∅ (b, R.erase m) ∈ O := by
  constructor
  · rintro ⟨O', hstep, hmem, hsub, -⟩
    obtain ⟨O, hO, rfl⟩ := Option.map_eq_some_iff.1 ((R.proof_machT_step_inr γ 𝓟 V m).symm.trans hstep)
    obtain ⟨b₀, hb₀, e⟩ := (R.proof_mem_ghostOut_iff V hO).1 hmem
    obtain ⟨e', hB⟩ := res_eq_empty e hsub
    obtain ⟨e'', rfl⟩ := Prod.mk.inj e'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e''
    exact ⟨hB, rfl, rfl, O, hO, hb₀⟩
  · rintro ⟨rfl, rfl, rfl, O, hO, hb⟩
    refine ⟨ghostOut (Y := GKind.Ret 𝔸 El γ) V' m' O, ?_,
      (R.proof_mem_ghostOut_iff V' hO).2 ⟨b, hb, rfl⟩, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩
    rw [proof_machT_step_inr, hO]
    rfl

theorem proof_machT_equivariant : (R.machT El).Equivariant := by
  rintro π ⟨k, x⟩ m
  cases k with
  | inl k => exact R.equivariant π (⟨k, x⟩ : (S₀.withView 𝔸).Act) m
  | inr γ =>
    obtain ⟨𝓟, V⟩ : GKind.Arg 𝔸 El W γ × RA.View 𝔸 := x
    have hE := Machine.withGhostT_equivariantD16 (El := El) R.sc_equivariant π
      (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m)
    show (R.machT El).step (⟨.inr γ, (π • 𝓟, π • V)⟩ :
        ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) (π • m) =
      ((R.machT El).step (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m).map
        fun O => (π • ·) '' O
    rw [proof_machT_step_inr, proof_machT_step_inr, R.erase_smul]
    show ((M₀.withGhostTD16 El).step (π • (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act))
      (π • R.erase m)).map _ = _
    rw [hE]
    cases (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (R.erase m) with
    | none => rfl
    | some O => exact congrArg some (proof_ghostOut_smul π V m O).symm

theorem proof_machT_noInvent : (R.machT El).NoInvent := by
  rintro ⟨k, x⟩ m O' hO' o ho
  cases k with
  | inl k =>
    have h1 := R.noInvent (⟨k, x⟩ : (S₀.withView 𝔸).Act) m O' hO' o ho
    rw [ActSig.supp_act] at h1 ⊢
    exact h1
  | inr γ =>
    obtain ⟨𝓟, V⟩ : GKind.Arg 𝔸 El W γ × RA.View 𝔸 := x
    obtain ⟨O, hO, rfl⟩ := Option.map_eq_some_iff.1 ((R.proof_machT_step_inr γ 𝓟 V m).symm.trans hO')
    obtain ⟨b, hb, rfl⟩ := (R.proof_mem_ghostOut_iff V hO).1 ho
    have h1 : supp (𝔸 := 𝔸) (Res.mk (∅ : Finset 𝔸) ((b, R.erase m) : GKind.Ret 𝔸 El γ × W)) ⊆
        supp (𝔸 := 𝔸) (𝓟 : GKind.Arg 𝔸 El W γ) ∪ supp (R.erase m) := by
      have h := Machine.withGhostT_noInventD16 (El := El) R.sc_noInvent R.sc_w1 _ _ O hO _ hb
      rw [ActSig.supp_act] at h
      exact h
    rw [Res.supp_mk, Finset.sdiff_empty, supp_prod] at h1
    rw [ActSig.supp_act]
    show supp (𝔸 := 𝔸) (Res.mk (∅ : Finset 𝔸)
        (((b, V), m) : (GKind.Ret 𝔸 El γ × RA.View 𝔸) × Mem)) ⊆
      supp (𝔸 := 𝔸) ((𝓟, V) : GKind.Arg 𝔸 El W γ × RA.View 𝔸) ∪ supp m
    rw [Res.supp_mk, Finset.sdiff_empty, supp_prod, supp_prod, supp_prod]
    intro x hx
    have h2 := @h1 x
    simp only [Finset.mem_union] at hx h2 ⊢
    rcases hx with (hx | hx) | hx
    · rcases h2 (Or.inl hx) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (R.supp_erase m h)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx

theorem proof_machT_localAct (a : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) : (R.machT El).LocalAct a := by
  obtain ⟨k, x⟩ := a
  cases k with
  | inl k =>
    have ha := R.localAct (⟨k, x⟩ : (S₀.withView 𝔸).Act)
    exact
      { safe := fun h0 hj => ha.safe h0 hj
        frame := fun h0 hj hstep hmem hsub hda hdw =>
          ha.frame h0 hj hstep hmem hsub (by rw [ActSig.supp_act] at hda ⊢; exact hda) hdw
        move := fun h0 hj hstep hmem hsub hda hdw hj' hj₂ hd =>
          ha.move h0 hj hstep hmem hsub (by rw [ActSig.supp_act] at hda ⊢; exact hda) hdw hj'
            hj₂ hd }
  | inr γ =>
    obtain ⟨𝓟, V⟩ : GKind.Arg 𝔸 El W γ × RA.View 𝔸 := x
    have hL := Machine.withGhostT_localAct (El := El) R.sc_localAct R.sc_w1
      (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act)
    refine { safe := ?_, frame := ?_, move := ?_ }
    · intro h g w h0 hj
      exact R.proof_machT_ghost_ne_none.2 (hL.safe (R.proof_machT_ghost_ne_none.1 h0) (R.erase_join hj))
    · intro h g w O' B b w' h0 hj hstep hmem hsub hda hdw
      obtain ⟨b, V'⟩ : GKind.Ret 𝔸 El γ × RA.View 𝔸 := b
      obtain ⟨-, -, rfl, -⟩ := R.proof_machT_actStep_ghost.1 ⟨O', hstep, hmem, hsub, hdw⟩
      exact ⟨h, hj⟩
    · intro h g w O' B b w' h' g₂ w₂ h0 hj hstep hmem hsub hda hdw hj' hj₂ hd
      obtain ⟨b, V'⟩ : GKind.Ret 𝔸 El γ × RA.View 𝔸 := b
      obtain ⟨rfl, rfl, rfl, O, hO, hb⟩ := R.proof_machT_actStep_ghost.1 ⟨O', hstep, hmem, hsub, hdw⟩
      obtain rfl : h' = h := join_cancel hj' hj
      obtain ⟨w₂', O₂, hj₂', hO₂, hb₂⟩ := hL.move (R.proof_machT_ghost_ne_none.1 h0) (R.erase_join hj) hO
        hb (Finset.empty_subset _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
        (R.erase_join hj) (R.erase_join hj₂) (Finset.disjoint_empty_left _)
      obtain rfl : w₂' = R.erase w₂ := join_func hj₂' (R.erase_join hj₂)
      obtain ⟨O₂', hO₂', hmem₂, -, -⟩ := (R.proof_machT_actStep_ghost (El := El) (𝓟 := 𝓟) (V := V')
        (V' := V') (m := w₂) (m' := w₂) (B := ∅) (b := b)).2 ⟨rfl, rfl, rfl, O₂, hO₂, hb₂⟩
      exact ⟨w₂, O₂', hj₂, hO₂', hmem₂⟩

theorem proof_machT_act_fault (k : (ghostSig 𝔸 S₀ El W).Kind) (a : (ghostSig 𝔸 S₀ El W).Arg k)
    (V : RA.View 𝔸) (m : Mem)
    (h : (M₀.withGhostTD16 El).step ⟨k, a⟩ (R.erase m) = none) :
    (R.machT El).step (⟨k, (a, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m = none := by
  cases k with
  | inl k => exact R.act_fault k a V m ((Machine.withGhostT_step_inl k a _).symm.trans h)
  | inr γ =>
    exact (R.proof_machT_step_inr γ a V m).trans
      (congrArg (Option.map (ghostOut (Y := GKind.Ret 𝔸 El γ) V m)) h)

theorem proof_machT_act_erase (k : (ghostSig 𝔸 S₀ El W).Kind) (a : (ghostSig 𝔸 S₀ El W).Arg k)
    (V : RA.View 𝔸) (m : Mem) (B : Finset 𝔸) (b : (ghostSig 𝔸 S₀ El W).Ret k) (V' : RA.View 𝔸)
    (m' : Mem)
    (h : (R.machT El).ActStep (⟨k, (a, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m B (b, V')
      m') :
    (M₀.withGhostTD16 El).ActStep ⟨k, a⟩ (R.erase m) B b (R.erase m') ∧ V ≤ V' := by
  cases k with
  | inl k =>
    obtain ⟨h1, h2⟩ := R.act_erase k a V m B b V' m' h
    exact ⟨Machine.withGhostT_actStep_inl.2 h1, h2⟩
  | inr γ =>
    obtain ⟨rfl, rfl, rfl, O, hO, hb⟩ := R.proof_machT_actStep_ghost.1 h
    exact ⟨⟨O, hO, hb, Finset.empty_subset _, Finset.disjoint_empty_left _⟩, le_refl _⟩

theorem proof_machT_act_lift (k : (ghostSig 𝔸 S₀ El W).Kind) (a : (ghostSig 𝔸 S₀ El W).Arg k)
    (V : RA.View 𝔸) (m : Mem)
    (hne : (R.machT El).step (⟨k, (a, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m ≠ none)
    (B : Finset 𝔸) (b : (ghostSig 𝔸 S₀ El W).Ret k) (h' : W)
    (hs : (M₀.withGhostTD16 El).ActStep ⟨k, a⟩ (R.erase m) B b h') (hda : Disjoint B (supp a))
    (hdV : Disjoint B (supp V)) (hdm : Disjoint B (supp m)) :
    ∃ V' m', (R.machT El).ActStep (⟨k, (a, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m B
      (b, V') m' ∧ R.erase m' = h' := by
  cases k with
  | inl k =>
    exact R.act_lift k a V m hne B b h' (Machine.withGhostT_actStep_inl.1 hs) hda hdV hdm
  | inr γ =>
    obtain ⟨rfl, rfl⟩ := Machine.proof_withGhostT_actStep_ghost R.sc_w1 hs
    obtain ⟨O, hO, hmem, -, -⟩ := hs
    exact ⟨V, m, R.proof_machT_actStep_ghost.2 ⟨rfl, rfl, rfl, O, hO, hmem⟩, rfl⟩

theorem proof_machT_act_safe (k : (ghostSig 𝔸 S₀ El W).Kind) (a : (ghostSig 𝔸 S₀ El W).Arg k)
    {V : RA.View 𝔸} {p g m : Mem} (hc : R.Cur V p) (hj : Join p g m)
    (h0 : (M₀.withGhostTD16 El).step ⟨k, a⟩ (R.erase p) ≠ none) :
    (R.machT El).step (⟨k, (a, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m ≠ none := by
  cases k with
  | inl k =>
    exact R.act_safe k a hc hj fun hn => h0 ((Machine.withGhostT_step_inl k a _).trans hn)
  | inr γ =>
    exact R.proof_machT_ghost_ne_none.2
      ((Machine.withGhostT_localAct (El := El) R.sc_localAct R.sc_w1 _).safe h0 (R.erase_join hj))

theorem proof_machT_act_cur (k : (ghostSig 𝔸 S₀ El W).Kind) (a : (ghostSig 𝔸 S₀ El W).Arg k)
    {V : RA.View 𝔸} {p g m : Mem} (hc : R.Cur V p) (hj : Join p g m)
    (h0 : (M₀.withGhostTD16 El).step ⟨k, a⟩ (R.erase p) ≠ none) (B : Finset 𝔸)
    (b : (ghostSig 𝔸 S₀ El W).Ret k) (V' : RA.View 𝔸) (m' : Mem)
    (hs : (R.machT El).ActStep (⟨k, (a, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m B (b, V')
      m') :
    ∃ p', Join p' g m' ∧ R.Cur V' p' ∧
      supp (𝔸 := 𝔸) V' ⊆ supp a ∪ supp V ∪ supp b ∧
      supp (𝔸 := 𝔸) p' ⊆ supp a ∪ supp V ∪ supp p ∪ supp b := by
  cases k with
  | inl k =>
    exact R.act_cur k a hc hj (fun hn => h0 ((Machine.withGhostT_step_inl k a _).trans hn))
      B b V' m' hs
  | inr γ =>
    obtain ⟨-, rfl, rfl, -⟩ := R.proof_machT_actStep_ghost.1 hs
    exact ⟨p, hj, hc,
      fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx),
      fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)⟩

end Over

end RAV

end SSA
