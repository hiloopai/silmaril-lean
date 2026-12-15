module

public import Silmaril.SSA.Krishnaswami.Par.Ghost.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Ghost.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_orFault_ne_none {β : Type*} {O : Set β} (h : orFault O ≠ none) : O.Nonempty := by
  unfold orFault at h
  by_cases h0 : O = ∅
  · simp [h0] at h
  · exact Set.nonempty_iff_ne_empty.2 h0

theorem proof_res_eq_empty {B : Finset 𝔸} {y y₀ : A} (h : Res.mk B y = Res.mk ∅ y₀)
    (hB : B ⊆ supp y) : y = y₀ ∧ B = ∅ := by
  obtain ⟨e, hdis⟩ := Res.eq_of_mk_eq_mk_empty h
  exact ⟨e, Finset.eq_empty_of_forall_notMem fun c hc => Finset.disjoint_left.1 hdis hc (hB hc)⟩

theorem proof_inhaleSet_frame (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} {h g w : W} (hj : Join h g w)
    {B : Finset 𝔸} {b : A} {w' : W} (hmem : Res.mk B (b, w') ∈ inhaleSet 𝓟 w)
    (hdP : Disjoint B (supp 𝓟)) (hdw : Disjoint B (supp w)) :
    ∃ p h', p ∈ 𝓟.sat b ∧ Join h p h' ∧ Join h' g w' ∧ supp (𝔸 := 𝔸) (b, p) \ supp 𝓟 ⊆ B := by
  obtain ⟨a₀, p₀, wp, hp, hjp, hd0, heq⟩ := hmem
  obtain ⟨π, hπ, hF, -, hB⟩ := Res.exists_perm_of_mk_eq heq.symm (supp w ∪ supp 𝓟)
    (Finset.disjoint_union_right.2 ⟨hd0, Finset.sdiff_disjoint⟩)
    (Finset.disjoint_union_right.2 ⟨hdw, hdP⟩)
  have hb : π • a₀ = b := congrArg Prod.fst hπ
  have hw' : π • wp = w' := congrArg Prod.snd hπ
  have hw := hW1 _ _ _ hj
  have hπh : π • h = h := smul_eq_of_fixes_supp fun n hn => hF n (by simp [hw, hn])
  have hπg : π • g = g := smul_eq_of_fixes_supp fun n hn => hF n (by simp [hw, hn])
  obtain ⟨hp₀, hj1, hj2⟩ := join_assoc (join_comm hj) hjp
  have hj1' := NomSepAlg.join_smul π hj1
  have hj2' := NomSepAlg.join_smul π hj2
  rw [hπh] at hj1'
  rw [hπg, hw'] at hj2'
  refine ⟨π • p₀, π • hp₀, ?_, hj1', join_comm hj2', ?_⟩
  · rw [← hb]
    exact Fam.smul_mem (fun n hn => hF n (by simp [hn])) hp
  · intro n hn
    rw [Finset.mem_sdiff] at hn
    have h1 : n ∈ supp (𝔸 := 𝔸) (π • (a₀, p₀)) := by
      have h2 := hn.1
      rw [← hb] at h2
      exact h2
    rw [supp_smul] at h1
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 h1
    have hmP : m ∉ supp (𝔸 := 𝔸) 𝓟 := fun hmP => hn.2 (by
      have : π m = m := hF m (by simp [hmP])
      change π m ∈ supp 𝓟
      rw [this]; exact hmP)
    have hm' : m ∈ supp (𝔸 := 𝔸) (a₀, wp) := by
      rw [supp_prod] at hm ⊢
      rw [hW1 _ _ _ hjp]
      simp only [Finset.mem_union] at hm ⊢
      tauto
    exact (hB m hm').1 (Finset.mem_sdiff.2 ⟨hm, hmP⟩)

theorem proof_newSet_frame {w : W} {B : Finset 𝔸} {b : 𝔸} {w' : W}
    (hmem : Res.mk B (b, w') ∈ newSet w) (hdw : Disjoint B (supp w)) : w' = w ∧ b ∈ B := by
  obtain ⟨l, hl, heq⟩ := hmem
  obtain ⟨π, hπ, hF, -, hB⟩ := Res.exists_perm_of_mk_eq heq.symm (supp w)
    (Finset.disjoint_singleton_left.2 hl) hdw
  have hb : π • l = b := congrArg Prod.fst hπ
  have hw' : π • w = w' := congrArg Prod.snd hπ
  rw [smul_eq_of_fixes_supp hF] at hw'
  refine ⟨hw'.symm, ?_⟩
  rw [← hb]
  exact (hB l (by rw [supp_prod, supp_name]; simp)).1 (Finset.mem_singleton_self l)

end Sets

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

theorem proof_persAct_inhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} (𝓟 : Fam 𝔸 (El s) W) :
    (M₀.withGhost El).PersAct
      (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.inhale s)) 𝓟) where
  safe := fun _ _ => by
    show some (inhaleSet (A := El s) 𝓟 _) ≠ none
    exact Option.some_ne_none _
  frame := by
    intro h g w O B b w' _ hj hstep hmem _ hda hdw
    have hO : inhaleSet (A := El s) 𝓟 w = O := Option.some.inj hstep
    subst hO
    rw [ActSig.supp_act] at hda
    obtain ⟨p, h', -, -, hj', -⟩ := proof_inhaleSet_frame hW1 hj hmem hda hdw
    exact ⟨h', hj'⟩
  move := by
    intro h g w O B b w' h' g₂ w₂ w₂' _ hj hstep hmem hsub hda hdw hj' hj₂ hj₂' hd
    have hO : inhaleSet (A := El s) 𝓟 w = O := Option.some.inj hstep
    subst hO
    rw [ActSig.supp_act] at hda
    obtain ⟨p, h'', hp, hjp, hj'', hsubB⟩ := proof_inhaleSet_frame hW1 hj hmem hda hdw
    have e : h'' = h' := join_cancel hj'' hj'
    subst e
    have hw := hW1 _ _ _ hj
    have hw₂ := hW1 _ _ _ hj₂
    have hBw₂ : Disjoint B (supp w₂) := by
      rw [hw₂, Finset.disjoint_union_right]
      exact ⟨hdw.mono_right (by rw [hw]; exact Finset.subset_union_left), hd⟩
    refine ⟨inhaleSet (A := El s) 𝓟 w₂, rfl, b, p, w₂', hp, ?_, hBw₂.mono_left hsubB, ?_⟩
    · obtain ⟨x, hx, hpx⟩ := join_assoc (join_comm hjp) hj₂'
      rw [join_func hx hj₂] at hpx
      exact join_comm hpx
    · refine Res.mk_congr fun n hn => ⟨fun hnB => ?_, fun hn₂ => hsubB hn₂⟩
      rw [supp_prod, hW1 _ _ _ hj₂', hW1 _ _ _ hjp] at hn
      refine Finset.mem_sdiff.2 ⟨(Finset.ext_iff.1 (supp_prod (𝔸 := 𝔸) (b : El s) p) n).2 ?_,
        fun hnP => Finset.disjoint_left.1 hda hnB hnP⟩
      simp only [Finset.mem_union] at hn ⊢
      rcases hn with hn | (hn | hn) | hn
      · exact Or.inl hn
      · exact (Finset.disjoint_left.1 hdw hnB (by rw [hw]; exact Finset.mem_union_left _ hn)).elim
      · exact Or.inr hn
      · exact (Finset.disjoint_left.1 hd hnB hn).elim

theorem proof_localAct_new (hW1 : NomSepAlg.W1 𝔸 W) :
    (M₀.withGhost El).LocalAct
      (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr .new) PUnit.unit) where
  safe := fun _ _ => by
    show some (newSet _) ≠ none
    exact Option.some_ne_none _
  frame := by
    intro h g w O B b w' _ hj hstep hmem _ _ hdw
    have hO : newSet w = O := Option.some.inj hstep
    subst hO
    obtain ⟨rfl, -⟩ := proof_newSet_frame hmem hdw
    exact ⟨h, hj⟩
  move := by
    intro h g w O B b w' h' g₂ w₂ _ hj hstep hmem _ _ hdw hj' hj₂ hd
    have hO : newSet w = O := Option.some.inj hstep
    subst hO
    obtain ⟨rfl, hb⟩ := proof_newSet_frame hmem hdw
    have e : h' = h := join_cancel hj' hj
    subst e
    have hBw₂ : Disjoint B (supp w₂) := by
      rw [hW1 _ _ _ hj₂, Finset.disjoint_union_right]
      exact ⟨hdw.mono_right (by rw [hW1 _ _ _ hj]; exact Finset.subset_union_left), hd⟩
    refine ⟨w₂, newSet w₂, hj₂, rfl, b, fun hbw => Finset.disjoint_left.1 hBw₂ hb hbw, ?_⟩
    refine Res.mk_congr fun n hn => ⟨fun hnB => ?_, fun hn₂ => ?_⟩
    · rw [supp_prod] at hn
      rcases Finset.mem_union.1 hn with hn | hn
      · exact (Finset.ext_iff.1 (supp_name (𝔸 := 𝔸) b) n).1 hn
      · exact (Finset.disjoint_left.1 hBw₂ hnB hn).elim
    · have e : n = (b : 𝔸) := (@Finset.mem_singleton 𝔸 (b : 𝔸) n).1 hn₂
      rw [e]; exact hb

theorem proof_localAct_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hdet : 𝓟.Determinate) :
    (M₀.withGhost El).LocalAct
      (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.exhale s)) 𝓟) where
  safe := by
    intro h g w h0 hj
    obtain ⟨_, a₁, h₁, p₁, hj₁, hp₁, -⟩ := proof_orFault_ne_none (O := exhaleSet (A := El s) 𝓟 h) h0
    obtain ⟨x, hx, hpx⟩ := join_assoc (join_comm hj₁) hj
    show orFault (exhaleSet (A := El s) 𝓟 w) ≠ none
    rw [exhaleSet_eq hdet (join_comm hpx) hp₁ hW1, orFault_singleton]
    exact Option.some_ne_none _
  frame := by
    intro h g w O B b w' h0 hj hstep hmem hsub _ _
    obtain ⟨_, a₁, h₁, p₁, hj₁, hp₁, -⟩ := proof_orFault_ne_none (O := exhaleSet (A := El s) 𝓟 h) h0
    obtain ⟨x, hx, hpx⟩ := join_assoc (join_comm hj₁) hj
    have hstep' : orFault (exhaleSet (A := El s) 𝓟 w) = some O := hstep
    rw [exhaleSet_eq hdet (join_comm hpx) hp₁ hW1, orFault_singleton] at hstep'
    have hO := Option.some.inj hstep'
    subst hO
    obtain ⟨e, -⟩ := proof_res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨h₁, hx⟩
  move := by
    intro h g w O B b w' h' g₂ w₂ h0 hj hstep hmem hsub _ _ hj' hj₂ _
    obtain ⟨_, a₁, h₁, p₁, hj₁, hp₁, -⟩ := proof_orFault_ne_none (O := exhaleSet (A := El s) 𝓟 h) h0
    obtain ⟨x, hx, hpx⟩ := join_assoc (join_comm hj₁) hj
    have hstep' : orFault (exhaleSet (A := El s) 𝓟 w) = some O := hstep
    rw [exhaleSet_eq hdet (join_comm hpx) hp₁ hW1, orFault_singleton] at hstep'
    have hO := Option.some.inj hstep'
    subst hO
    obtain ⟨e, rfl⟩ := proof_res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have e' : h' = h₁ := join_cancel hj' hx
    subst e'
    obtain ⟨x₂, hx₂, hpx₂⟩ := join_assoc (join_comm hj₁) hj₂
    refine ⟨x₂, {Res.mk ∅ (b, x₂)}, hx₂, ?_, rfl⟩
    show orFault (exhaleSet (A := El s) 𝓟 w₂) = _
    rw [exhaleSet_eq hdet (join_comm hpx₂) hp₁ hW1, orFault_singleton]
    rfl

theorem proof_localAct_observe (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hfun : 𝓟.Functional) :
    (M₀.withGhost El).LocalAct
      (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.observe s)) 𝓟) where
  safe := by
    intro h g w h0 hj
    obtain ⟨_, a₁, h₁, p₁, hj₁, hp₁, -⟩ := proof_orFault_ne_none (O := observeSet (A := El s) 𝓟 h) h0
    obtain ⟨x, hx, hpx⟩ := join_assoc (join_comm hj₁) hj
    show orFault (observeSet (A := El s) 𝓟 w) ≠ none
    rw [observeSet_eq hfun (join_comm hpx) hp₁ hW1, orFault_singleton]
    exact Option.some_ne_none _
  frame := by
    intro h g w O B b w' h0 hj hstep hmem hsub _ _
    obtain ⟨_, a₁, h₁, p₁, hj₁, hp₁, -⟩ := proof_orFault_ne_none (O := observeSet (A := El s) 𝓟 h) h0
    obtain ⟨x, hx, hpx⟩ := join_assoc (join_comm hj₁) hj
    have hstep' : orFault (observeSet (A := El s) 𝓟 w) = some O := hstep
    rw [observeSet_eq hfun (join_comm hpx) hp₁ hW1, orFault_singleton] at hstep'
    have hO := Option.some.inj hstep'
    subst hO
    obtain ⟨e, -⟩ := proof_res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨h, hj⟩
  move := by
    intro h g w O B b w' h' g₂ w₂ h0 hj hstep hmem hsub _ _ hj' hj₂ _
    obtain ⟨_, a₁, h₁, p₁, hj₁, hp₁, -⟩ := proof_orFault_ne_none (O := observeSet (A := El s) 𝓟 h) h0
    obtain ⟨x, hx, hpx⟩ := join_assoc (join_comm hj₁) hj
    have hstep' : orFault (observeSet (A := El s) 𝓟 w) = some O := hstep
    rw [observeSet_eq hfun (join_comm hpx) hp₁ hW1, orFault_singleton] at hstep'
    have hO := Option.some.inj hstep'
    subst hO
    obtain ⟨e, rfl⟩ := proof_res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have e' : h' = h := join_cancel hj' hj
    subst e'
    obtain ⟨x₂, hx₂, hpx₂⟩ := join_assoc (join_comm hj₁) hj₂
    refine ⟨w₂, {Res.mk ∅ (b, w₂)}, hj₂, ?_, rfl⟩
    show orFault (observeSet (A := El s) 𝓟 w₂) = _
    rw [observeSet_eq hfun (join_comm hpx₂) hp₁ hW1, orFault_singleton]
    rfl

theorem proof_localAct_base {a : S₀.Act} (ha : M₀.LocalAct a) :
    (M₀.withGhost El).LocalAct
      (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inl a.kind) a.arg) where
  safe := fun h0 hj => ha.safe h0 hj
  frame := fun h0 hj hstep hmem hsub hda hdw =>
    ha.frame h0 hj hstep hmem hsub (by rw [ActSig.supp_act] at hda ⊢; exact hda) hdw
  move := fun h0 hj hstep hmem hsub hda hdw hj' hj₂ hd =>
    ha.move h0 hj hstep hmem hsub (by rw [ActSig.supp_act] at hda ⊢; exact hda) hdw hj' hj₂ hd

theorem GLocal.proof_localAct (hW1 : NomSepAlg.W1 𝔸 W) {a : (ghostSig 𝔸 S₀ El W).Act}
    (h : GLocal El M₀ a) : (M₀.withGhost El).LocalAct a := by
  cases h with
  | base a ha => exact proof_localAct_base ha
  | exhale 𝓟 hd => exact proof_localAct_exhale hW1 hd
  | observe 𝓟 hf => exact proof_localAct_observe hW1 hf
  | new => exact proof_localAct_new hW1

end Machine

end SSA
