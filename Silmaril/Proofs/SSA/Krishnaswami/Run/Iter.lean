module

public import Silmaril.SSA.Krishnaswami.Run.Iter.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Iter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M}

theorem proof_supp_subset_of_supports_ret_inr {s : Finset 𝔸} {x : X}
    (h : Supports (↑s : Set 𝔸) (Tree.ret (Sum.inr x) : Tree S.R (Y ⊕ X))) : supp x ⊆ s :=
  supp_subset fun π hπ => by
    have := h π hπ
    rw [Tree.smul_ret] at this
    exact Sum.inr.inj (Tree.ret_inj this)

section Dagger

variable {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)} {sc sQI : Finset 𝔸}
  {g : W} {D : Finset 𝔸}

/-- What remains of the loop after `e`, which is what remains of one round. -/
local notation "res" e:max => Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))

theorem proof_silent_inv (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I)) (hD : supp g ∪ sQI ∪ sc ⊆ D)
    {x x' : X} {w : W} (hs : Tree.Silent c x x') (hx : ∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I)
    (hxD : supp x ⊆ D) : (∃ h, SepAlg.Join h g w ∧ (x', h) ∈ I) ∧ supp x' ⊆ D := by
  induction hs with
  | refl x => exact ⟨hx, hxD⟩
  | @step x x₁ x' h1 _ ih =>
    obtain ⟨h, hj, hm⟩ := hx
    have hg := (hc x).good hQI (show h ∈ {h | (x, h) ∈ I} from hm) hj
      (Finset.subset_union_left.trans hD)
    rw [h1] at hg
    obtain ⟨h₁, hj₁, hm₁⟩ := hg.2 ∅ (Sum.inr x₁) w (Exits.ret _ _) (Finset.disjoint_empty_left _)
    have hsup := hcs.apply x
    rw [h1] at hsup
    have hx₁ : supp x₁ ⊆ D := (proof_supp_subset_of_supports_ret_inr hsup).trans
      (Finset.union_subset (Finset.subset_union_right.trans hD) hxD)
    exact ih ⟨h₁, hj₁, hm₁⟩ hx₁

theorem proof_normalize (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I)) (hD : supp g ∪ sQI ∪ sc ⊆ D)
    {e : Tree S.R (Y ⊕ X)} {w : W} {s : Finset 𝔸} (hne : res e ≠ ⊥)
    (hg : M.Good g (sumPost Q I) D e w) (hs : Supports (↑s : Set 𝔸) e) (hsD : s ⊆ D) :
    ∃ (e' : Tree S.R (Y ⊕ X)) (s' : Finset 𝔸), res e = res e' ∧ M.Good g (sumPost Q I) D e' w ∧
      Supports (↑s' : Set 𝔸) e' ∧ s' ⊆ D ∧ ∀ x', e' ≠ Tree.ret (Sum.inr x') := by
  by_cases hx : ∃ x', e = Tree.ret (Sum.inr x')
  · obtain ⟨x', rfl⟩ := hx
    obtain ⟨h₁, hj₁, hm₁⟩ := hg.2 ∅ (Sum.inr x') w (Exits.ret _ _) (Finset.disjoint_empty_left _)
    have hres : res (Tree.ret (Sum.inr x')) = Tree.dagger c x' := Tree.ret_bind _ _
    rw [hres] at hne ⊢
    obtain ⟨x'', hsil, hterm, heq⟩ := Tree.dagger_ne_bot hne
    obtain ⟨⟨h₂, hj₂, hm₂⟩, hx''⟩ := proof_silent_inv hcs hQI hc hD hsil ⟨h₁, hj₁, hm₁⟩
      ((proof_supp_subset_of_supports_ret_inr hs).trans hsD)
    refine ⟨c x'', sc ∪ supp x'', ?_, ?_, hcs.apply x'', ?_, hterm⟩
    · rw [heq, Tree.dagger_fix]
    · exact (hc x'').good hQI (show h₂ ∈ {h | (x'', h) ∈ I} from hm₂) hj₂
        (Finset.subset_union_left.trans hD)
    · exact Finset.union_subset (Finset.subset_union_right.trans hD) hx''
  · exact ⟨e, s, rfl, hg, hs, hsD, fun x' h => hx ⟨x', h⟩⟩

theorem proof_exits_res (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    {D : Finset 𝔸} {t : Tree S.R Y} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.ExitsAv D t w B y w') :
    ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), t = res e → M.Good g (sumPost Q I) D e w →
      Supports (↑s : Set 𝔸) e → s ⊆ D → supp g ∪ sQI ∪ sc ⊆ D →
      ∃ h₁, SepAlg.Join h₁ g w' ∧ (y, h₁) ∈ Q := by
  induction h with
  | ret D y w =>
    intro e s he hg hs hsD hD
    have hne : res e ≠ ⊥ := by rw [← he]; exact fun h => Tree.bot_ne_ret y h.symm
    obtain ⟨e', s', heq, hg', hs', hs'D, hterm⟩ := proof_normalize hcs hQI hc hD hne hg hs hsD
    rw [heq] at he
    rcases Tree.cases e' with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at he
      exact (Tree.bot_ne_ret y he.symm).elim
    · cases z with
      | inl y' =>
        rw [Tree.ret_bind] at he
        obtain rfl : y = y' := Tree.ret_inj he
        exact hg'.2 ∅ (Sum.inl y) w (Exits.ret _ _) (Finset.disjoint_empty_left _)
      | inr x' => exact (hterm x' rfl).elim
    · rw [Tree.bind_node] at he
      exact (Tree.ret_ne_node y a _ he).elim
  | @step D t t₁ w w₁ w'' B₀ N B' y hstep hdis hrest ih =>
    intro e s he hg hs hsD hD
    have hne : res e ≠ ⊥ := by
      rw [← he]
      rintro rfl
      exact M.not_step_bot hstep.step
    obtain ⟨e', s', heq, hg', hs', hs'D, hterm⟩ := proof_normalize hcs hQI hc hD hne hg hs hsD
    rw [heq] at he
    subst he
    rcases Tree.cases e' with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hstep
      exact (M.not_step_bot hstep.step).elim
    · cases z with
      | inl y' =>
        rw [Tree.ret_bind] at hstep
        exact (M.not_step_ret hstep.step).elim
      | inr x' => exact (hterm x' rfl).elim
    · obtain ⟨b, rfl, hstep'⟩ := hstep.of_bind_node hs' (hdis.mono_right hs'D)
      have hsup := hstep'.supports hs'
      exact ih (κ b) _ rfl ((hg'.step hstep'.step hdis).mono
          (Finset.subset_union_left.trans Finset.subset_union_left)) hsup
        (Finset.union_subset_union (hs'D.trans Finset.subset_union_left) (Finset.Subset.refl _))
        (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))

theorem proof_not_faults_res (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    {D : Finset 𝔸} {t t'' : Tree S.R Y} {w w'' : W} {a : S.Act} {κ'' : S.R a → Tree S.R Y}
    (h : M.ReachesAv D t w t'' w'') (ht'' : t'' = Tree.node a κ'') (hf : M.step a w'' = none) :
    ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), t = res e → M.Good g (sumPost Q I) D e w →
      Supports (↑s : Set 𝔸) e → s ⊆ D → supp g ∪ sQI ∪ sc ⊆ D → False := by
  induction h with
  | refl D t w =>
    intro e s he hg hs hsD hD
    subst ht''
    have hne : res e ≠ ⊥ := by rw [← he]; exact fun h => Tree.bot_ne_node a κ'' h.symm
    obtain ⟨e', s', heq, hg', hs', hs'D, hterm⟩ := proof_normalize hcs hQI hc hD hne hg hs hsD
    rw [heq] at he
    rcases Tree.cases e' with rfl | ⟨z, rfl⟩ | ⟨a₀, κ, rfl⟩
    · rw [Tree.bot_bind] at he
      exact Tree.bot_ne_node a κ'' he.symm
    · cases z with
      | inl y' =>
        rw [Tree.ret_bind] at he
        exact Tree.ret_ne_node _ a κ'' he.symm
      | inr x' => exact hterm x' rfl
    · rw [Tree.bind_node] at he
      obtain rfl := Tree.node_act_inj he
      exact hg'.1 ⟨_, w, a, κ, Reaches.refl _ _, rfl, hf⟩
  | @step D t t₁ t'' w w₁ w'' B₀ N hstep hdis hrest ih =>
    intro e s he hg hs hsD hD
    have hne : res e ≠ ⊥ := by
      rw [← he]
      rintro rfl
      exact M.not_step_bot hstep.step
    obtain ⟨e', s', heq, hg', hs', hs'D, hterm⟩ := proof_normalize hcs hQI hc hD hne hg hs hsD
    rw [heq] at he
    subst he
    rcases Tree.cases e' with rfl | ⟨z, rfl⟩ | ⟨a₀, κ, rfl⟩
    · rw [Tree.bot_bind] at hstep
      exact M.not_step_bot hstep.step
    · cases z with
      | inl y' =>
        rw [Tree.ret_bind] at hstep
        exact M.not_step_ret hstep.step
      | inr x' => exact hterm x' rfl
    · obtain ⟨b, rfl, hstep'⟩ := hstep.of_bind_node hs' (hdis.mono_right hs'D)
      have hsup := hstep'.supports hs'
      exact ih ht'' hf (κ b) _ rfl ((hg'.step hstep'.step hdis).mono
          (Finset.subset_union_left.trans Finset.subset_union_left)) hsup
        (Finset.union_subset_union (hs'D.trans Finset.subset_union_left) (Finset.Subset.refl _))
        (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))

theorem Triple.proof_dagger (hE : M.Equivariant)
    (hcs : FunSupports (↑sc : Set 𝔸) c) {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I)) (x : X) :
    M.Triple (Tree.dagger c x) {h | (x, h) ∈ I} Q := by
  intro h hh g w hj
  let D : Finset 𝔸 := supp g ∪ sQI ∪ sc ∪ supp x ∪ sQ
  have hD : supp g ∪ sQI ∪ sc ⊆ D :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hxD : supp x ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have hstart : Tree.dagger c x = res (Tree.ret (Sum.inr x)) :=
    (Tree.ret_bind (Sum.inr x) (Sum.elim Tree.ret (Tree.dagger c))).symm
  have hgood : M.Good g (sumPost Q I) D (Tree.ret (Sum.inr x) : Tree S.R (Y ⊕ X)) w := by
    refine ⟨M.not_faults_ret, fun B z w₁ hex _ => ?_⟩
    obtain ⟨-, rfl, rfl⟩ := M.exits_ret_iff.1 hex
    exact ⟨h, hj, hh⟩
  have hsup : Supports (↑(supp (𝔸 := 𝔸) x) : Set 𝔸) (Tree.ret (Sum.inr x) : Tree S.R (Y ⊕ X)) := by
    intro π hπ
    rw [Tree.smul_ret, Sum.smul_inr, smul_eq_of_fixes_supp hπ]
  constructor
  · intro hf
    obtain ⟨t'', w'', a, κ'', hav, ht'', hfa⟩ := Halts.avoiding hE hE.fault hf D
    exact proof_not_faults_res hcs hQI hc hav ht'' hfa _ _ hstart hgood hsup hxD hD
  · intro B y w' hex
    obtain ⟨B₁, y₁, w₁, hav, heq⟩ := hex.avoiding hE D
    obtain ⟨h₁, hj₁, hm₁⟩ := proof_exits_res hcs hQI hc hav _ _ hstart hgood hsup hxD hD
    exact ⟨B₁, y₁, h₁, w₁, heq,
      hav.disjoint.mono_right (Finset.subset_union_left.trans (Finset.subset_union_left.trans
        (Finset.subset_union_left.trans Finset.subset_union_left))),
      ⟨sQ, hQ, hav.disjoint.mono_right Finset.subset_union_right⟩, hj₁, hm₁⟩

end Dagger

end Machine

end SSA
