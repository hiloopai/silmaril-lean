module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongPeak.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongHavoc.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X : Type u} [Nominal 𝔸 X]

theorem proof_exhale_step_state (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) {w w' : W} {B : Finset 𝔸} {x : El s}
    (hs : (M₀.withGhostT El).Step (Tree.op (exhA S₀ s 𝓟)) w B (Tree.ret x) w') :
    ∃ p, p ∈ 𝓟.sat x ∧ Join w' p w ∧ B = ∅ := by
  obtain ⟨O, b, hstep, hmem, hsub, -, -, hx⟩ := step_op_iff.1 hs
  obtain rfl := Tree.ret_inj hx
  rw [withGhostT_step_exhale hd] at hstep
  obtain rfl := orFault_eq_some hstep
  exact exhaleSet_mk (A := El s) hW1 hd hmem hsub

theorem proof_step_exhale_of (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) {w w₀ p : W} {e : El s} (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) :
    (M₀.withGhostT El).Step (Tree.op (exhA S₀ s 𝓟)) w ∅ (Tree.ret e) w₀ :=
  step_op_iff.2 ⟨_, e, withGhostT_step_exhale_of hW1 hd hj hp, Set.mem_singleton _,
    Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩

theorem proof_supports_exhaleT {t : Srt} {𝓠 : Fam 𝔸 (El t) W} {n : Finset 𝔸} (hQ : supp 𝓠 ⊆ n) :
    Supports (↑n : Set 𝔸) (exhaleT S₀ t 𝓠) :=
  Tree.supports_op (a := exhA S₀ t 𝓠) ((supp_supports _).mono (Finset.coe_subset.2 (by
    rw [ActSig.supp_act]
    exact hQ)))

theorem proof_supports_inhaleT {t : Srt} {𝓠 : Fam 𝔸 (El t) W} {n : Finset 𝔸} (hQ : supp 𝓠 ⊆ n) :
    Supports (↑n : Set 𝔸) (inhaleT S₀ t 𝓠) :=
  Tree.supports_op (a := inhA S₀ t 𝓠) ((supp_supports _).mono (Finset.coe_subset.2 (by
    rw [ActSig.supp_act]
    exact hQ)))

theorem proof_supports_exhale_ret {t : Srt} {𝓠 : Fam 𝔸 (El t) W} {n : Finset 𝔸} (hQ : supp 𝓠 ⊆ n)
    {u : X} (hu : supp u ⊆ n) :
    Supports (↑n : Set 𝔸) (Tree.bind (exhaleT S₀ t 𝓠) fun _ =>
      (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X)) := by
  have := Tree.supports_bind (proof_supports_exhaleT (S₀ := S₀) hQ)
    (fun π hπ _ => supports_ret_of_supp hu π hπ :
      FunSupports (↑n : Set 𝔸) fun _ : El t => (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X))
  rwa [Set.union_self] at this

theorem proof_supports_inhale_exhale_ret {t' t : Srt} {𝓠' : Fam 𝔸 (El t') W} {𝓠 : Fam 𝔸 (El t) W}
    {n : Finset 𝔸} (hQ' : supp 𝓠' ⊆ n) (hQ : supp 𝓠 ⊆ n) {u : X} (hu : supp u ⊆ n) :
    Supports (↑n : Set 𝔸) (Tree.bind (inhaleT S₀ t' 𝓠') fun _ =>
      Tree.bind (exhaleT S₀ t 𝓠) fun _ => (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X)) := by
  have := Tree.supports_bind (proof_supports_inhaleT (S₀ := S₀) hQ')
    (fun π hπ _ => proof_supports_exhale_ret hQ hu π hπ : FunSupports (↑n : Set 𝔸) fun _ : El t' =>
      Tree.bind (exhaleT S₀ t 𝓠) fun _ => (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X))
  rwa [Set.union_self] at this

theorem proof_supports_havoc_exhale_ret {t' t : Srt} {𝓠' : Fam 𝔸 (El t') W} {𝓠 : Fam 𝔸 (El t) W}
    {n : Finset 𝔸} (hQ' : supp 𝓠' ⊆ n) (hQ : supp 𝓠 ⊆ n) {u : X} (hu : supp u ⊆ n) :
    Supports (↑n : Set 𝔸) (Tree.bind (exhaleT S₀ t' 𝓠') fun _ =>
      Tree.bind (inhaleT S₀ t' 𝓠') fun _ =>
        Tree.bind (exhaleT S₀ t 𝓠) fun _ => (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X)) := by
  have := Tree.supports_bind (proof_supports_exhaleT (S₀ := S₀) hQ')
    (fun π hπ _ => proof_supports_inhale_exhale_ret hQ' hQ hu π hπ :
      FunSupports (↑n : Set 𝔸) fun _ : El t' => Tree.bind (inhaleT S₀ t' 𝓠') fun _ =>
        Tree.bind (exhaleT S₀ t 𝓠) fun _ => (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X))
  rwa [Set.union_self] at this

section Laws

theorem proof_agreeNom_havoc_exhale (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hW2 : NomSepAlg.W2 𝔸 W) {t' t : Srt} {𝓠' : Fam 𝔸 (El t') W} {𝓠 : Fam 𝔸 (El t) W}
    (hent : ∀ a p, p ∈ 𝓠'.sat a → ∃ b, p ∈ 𝓠.sat b) (hd' : 𝓠'.Determinate)
    (hd : 𝓠.Determinate) {n : Finset 𝔸} {h : W} {e : El t'} (hQ' : supp 𝓠' ⊆ n)
    (hQ : supp 𝓠 ⊆ n) (hh : supp h ⊆ n) {u : X} (hu : supp u ⊆ n)
    (hpre : h ∈ star (𝓠'.sat e) Set.univ) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (exhaleT S₀ t' 𝓠') fun _ => Tree.bind (inhaleT S₀ t' 𝓠') fun _ =>
        Tree.bind (exhaleT S₀ t 𝓠) fun _ => Tree.ret u)
      (Tree.bind (exhaleT S₀ t 𝓠) fun _ => Tree.ret u) h := by
  have hI' := withGhostT_noInvent (El := El) hI hW1
  have hsa' : supp (𝔸 := 𝔸) (exhA S₀ t' 𝓠') ⊆ n := by
    rw [ActSig.supp_act]
    exact hQ'
  have hsa : supp (𝔸 := 𝔸) (exhA S₀ t 𝓠) ⊆ n := by
    rw [ActSig.supp_act]
    exact hQ
  have hQc : FunSupports (↑n : Set 𝔸) (fun _ : El t' => 𝓠) := fun π hπ _ =>
    smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hQ ha))
  refine agreeNom_iff.2 ⟨?_, ?_⟩
  · refine refNom_op_returns (a := exhA S₀ t' 𝓠') (a' := exhA S₀ t 𝓠) hI' hW1 hsa' hh hu ?_
    intro g w B x w' h' hj hs hj'
    obtain ⟨p, hp, hjp, rfl⟩ := proof_exhale_step_state hW1 hd' hs
    obtain ⟨b, hb⟩ := hent x p hp
    exact ⟨⟨b, proof_step_exhale_of hW1 hd hjp hb⟩, 2,
      returns_inhale_exhale hW1 (𝓠 := fun _ => 𝓠) hent (fun _ => hd) h' u⟩
  · refine refNom_op_frameRun (a := exhA S₀ t 𝓠) (a' := exhA S₀ t' 𝓠') hI' hW1 hsa hh hu
      (fun π hπ _ => proof_supports_inhale_exhale_ret hQ' hQ hu π hπ) ?_
    intro g w B x w' h' hj hs hj'
    obtain ⟨p₀, hp₀, hjp₀, rfl⟩ := proof_exhale_step_state hW1 hd hs
    obtain ⟨p, w₀, hp, hjw⟩ := join_star hpre hj
    obtain ⟨b, hb⟩ := hent e p hp
    obtain ⟨-, hw⟩ := hd hjp₀ hjw hp₀ hb
    subst w₀
    refine ⟨e, proof_step_exhale_of hW1 hd' hjw hp, fun F => ?_⟩
    obtain ⟨B, r⟩ := frameRun_inhale_exhale (M₀ := M₀) hW1 hW2 (𝓠 := fun _ => 𝓠) hent
      (fun _ => hd) hQc hu hj' ⟨e, p, hp, w, hjw⟩ (F ∪ n) Finset.subset_union_right
    exact ⟨B, r.anti Finset.subset_union_left⟩

variable (hE : M₀.Equivariant) (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W)

include hE hI hW1 hW2

theorem proof_agreeNom_havoc_absorb {t' t : Srt} {𝓠' : Fam 𝔸 (El t') W} {𝓠 : Fam 𝔸 (El t) W}
    (hent : ∀ a p, p ∈ 𝓠'.sat a → ∃ b, p ∈ 𝓠.sat b) (hd' : 𝓠'.Determinate)
    (hd : 𝓠.Determinate) {n : Finset 𝔸} {h : W} {e : El t'} (hQ' : supp 𝓠' ⊆ n)
    (hQ : supp 𝓠 ⊆ n) (hh : supp h ⊆ n) (hpre : h ∈ star (𝓠'.sat e) Set.univ) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (exhaleT S₀ t' 𝓠') fun _ => Tree.bind (inhaleT S₀ t' 𝓠') fun _ =>
        Tree.bind (exhaleT S₀ t 𝓠) fun _ => inhaleT S₀ t 𝓠)
      (Tree.bind (exhaleT S₀ t 𝓠) fun _ => inhaleT S₀ t 𝓠) h := by
  have hu : supp (𝔸 := 𝔸) (PUnit.unit : PUnit.{u + 1}) ⊆ n := supp_subset fun _ _ => rfl
  have hk : FunSupports (↑n : Set 𝔸) (fun _ : PUnit.{u + 1} => inhaleT S₀ t 𝓠) :=
    fun π hπ _ => proof_supports_inhaleT hQ π hπ
  have key := AgreeNom.bind (withGhostT_equivariant (El := El) hE)
    (withGhostT_noInvent (El := El) hI hW1) hW1 (proof_supports_havoc_exhale_ret hQ' hQ hu)
    (proof_supports_exhale_ret hQ hu) hh hk hk
    (proof_agreeNom_havoc_exhale hI hW1 hW2 hent hd' hd hQ' hQ hh hu hpre)
    fun _ _ _ => AgreeNom.refl _ _ _
  simpa only [Tree.bind_assoc, Tree.ret_bind] using key

end Laws

end Ghost

end Machine

end SSA
