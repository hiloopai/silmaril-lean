module

public import Silmaril.SSA.Krishnaswami.Par.Nest.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ActsLoop.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

namespace Machine

section

variable {S : ActSig.{u}} {X Y : Type u}

theorem Acts.proof_node_intro {𝒜 : S.Act → Prop} {a : S.Act} {κ : S.R a → Tree S.R X} (ha : 𝒜 a)
    (hκ : ∀ r, Acts 𝒜 (κ r)) : Acts 𝒜 (Tree.node a κ) := by
  refine ⟨fun t => t = Tree.node a κ ∨ Acts 𝒜 t, Or.inl rfl, ?_⟩
  rintro t a' κ' (rfl | ht) e
  · obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨ha, fun r => Or.inr (hκ r)⟩
  · subst e
    exact ⟨ht.node.1, fun r => Or.inr (ht.node.2 r)⟩

theorem Acts.proof_dagger {𝒜 : S.Act → Prop} {c : X → Tree S.R (Y ⊕ X)} (hc : ∀ x, Acts 𝒜 (c x))
    (x : X) : Acts 𝒜 (Tree.dagger c x) := by
  let res : Tree S.R (Y ⊕ X) → Tree S.R Y := fun e =>
    Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))
  let J : Tree S.R Y → Prop := fun t => ∃ e, Acts 𝒜 e ∧ t = res e
  have aux : ∀ (e : Tree S.R (Y ⊕ X)), Acts 𝒜 e → (∀ x', e ≠ Tree.ret (Sum.inr x')) →
      ∀ (a : S.Act) (κ : S.R a → Tree S.R Y), res e = Tree.node a κ → 𝒜 a ∧ ∀ r, J (κ r) := by
    intro e he hne a κ eq
    rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a', κ', rfl⟩
    · have eq' : Tree.bind (⊥ : Tree S.R (Y ⊕ X)) (Sum.elim Tree.ret (Tree.dagger c)) =
          Tree.node a κ := eq
      rw [Tree.bot_bind] at eq'
      exact (Tree.bot_ne_node a κ eq').elim
    · cases z with
      | inl y =>
        have eq' : Tree.bind (Tree.ret (Sum.inl y) : Tree S.R (Y ⊕ X))
            (Sum.elim Tree.ret (Tree.dagger c)) = Tree.node a κ := eq
        rw [Tree.ret_bind] at eq'
        exact (Tree.ret_ne_node y a κ eq').elim
      | inr x' => exact (hne x' rfl).elim
    · have eq' : Tree.bind (Tree.node a' κ') (Sum.elim Tree.ret (Tree.dagger c)) =
          Tree.node a κ := eq
      rw [Tree.bind_node] at eq'
      obtain rfl := Tree.node_act_inj eq'
      obtain rfl := Tree.node_inj eq'
      exact ⟨he.node.1, fun r => ⟨κ' r, he.node.2 r, rfl⟩⟩
  refine ⟨J, ⟨Tree.ret (Sum.inr x), Acts.ret 𝒜 _,
    (Tree.ret_bind (Sum.inr x) (Sum.elim Tree.ret (Tree.dagger c))).symm⟩, ?_⟩
  rintro t a κ ⟨e, he, rfl⟩ eq
  by_cases hne : ∀ x', e ≠ Tree.ret (Sum.inr x')
  · exact aux e he hne a κ eq
  · obtain ⟨x', rfl⟩ : ∃ x', e = Tree.ret (Sum.inr x') := by
      by_contra hcon
      exact hne fun x' e' => hcon ⟨x', e'⟩
    have e0 : res (Tree.ret (Sum.inr x')) = Tree.dagger c x' := Tree.ret_bind _ _
    have hb : Tree.dagger c x' ≠ ⊥ := by
      intro hb
      rw [e0, hb] at eq
      exact Tree.bot_ne_node a κ eq
    obtain ⟨x'', -, hnr, heq⟩ := Tree.dagger_ne_bot hb
    rw [e0, heq, Tree.dagger_fix] at eq
    exact aux (c x'') (hc x'') hnr a κ eq

end

section

open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem Thread.proof_dagger {𝒜 : S.Act → Prop} (hE : M.Equivariant) {c : X → Tree S.R (Y ⊕ X)}
    {sc : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : Set (Y × W)} {I : Set (X × W)}
    {sQ sQI : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Thread 𝒜 (c x) {h | (x, h) ∈ I} (sumPost Q I)) (x : X) :
    M.Thread 𝒜 (Tree.dagger c x) {h | (x, h) ∈ I} Q := by
  refine ⟨Acts.proof_dagger (fun x => (hc x).acts) x,
    Triple.dagger hE hcs hQ hQI (fun x => (hc x).triple) x, ⟨sc ∪ supp x, ?_⟩, ⟨sQ, hQ⟩⟩
  intro π hπ
  rw [hcs.dagger π (fun a ha => hπ a (by
      simp only [Finset.coe_union, Set.mem_union]; exact Or.inl ha)) x,
    smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])]

end

end Machine

end SSA
