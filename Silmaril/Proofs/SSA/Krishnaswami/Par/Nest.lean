module

public import Silmaril.SSA.Krishnaswami.Par.Nest.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Nest.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem Sched.proof_localAct (𝒮 : M.Sched) : M.LocalAct 𝒮.ch where
  safe := fun _ _ => by rw [𝒮.step_eq]; exact Option.some_ne_none _
  frame := fun {h g w} _ _ _ _ _ hj hstep hmem hsub _ _ => by
    obtain ⟨-, rfl, -⟩ := 𝒮.mem_inv hstep hmem hsub
    exact ⟨h, hj⟩
  move := fun {h g w} _ _ _ _ h' g₂ w₂ _ hj hstep hmem hsub _ _ hj' hj₂ _ => by
    obtain ⟨rfl, rfl, hb⟩ := 𝒮.mem_inv hstep hmem hsub
    obtain rfl := join_cancel hj hj'
    refine ⟨w₂, _, hj₂, 𝒮.step_eq w₂, ?_⟩
    rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] in
theorem Acts.proof_ret (𝒜 : S.Act → Prop) (x : X) : Acts 𝒜 (Tree.ret x : Tree S.R X) :=
  ⟨fun c => c = Tree.ret x, rfl, fun _ a κ hc e => (Tree.ret_ne_node x a κ (hc ▸ e)).elim⟩

theorem Acts.proof_bind {𝒜 : S.Act → Prop} {c : Tree S.R X} {d : X → Tree S.R Y} (hc : Acts 𝒜 c)
    (hd : ∀ x, Acts 𝒜 (d x)) : Acts 𝒜 (Tree.bind c d) := by
  refine ⟨fun t => Acts 𝒜 t ∨ ∃ c, Acts 𝒜 c ∧ t = Tree.bind c d, Or.inr ⟨c, hc, rfl⟩, ?_⟩
  rintro t a κ (ht | ⟨c, hc, rfl⟩) e
  · subst e
    exact ⟨ht.node.1, fun r => Or.inl (ht.node.2 r)⟩
  · rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a', κ', rfl⟩
    · rw [Tree.bot_bind] at e
      exact (Tree.bot_ne_node a κ e).elim
    · rw [Tree.ret_bind] at e
      have := hd x
      rw [e] at this
      exact ⟨this.node.1, fun r => Or.inl (this.node.2 r)⟩
    · rw [Tree.bind_node] at e
      obtain rfl := Tree.node_act_inj e
      obtain rfl := Tree.node_inj e
      exact ⟨hc.node.1, fun r => Or.inr ⟨κ' r, hc.node.2 r, rfl⟩⟩

/-- The actions of one side of an interleaving. -/
private theorem acts_side {𝒜 : S.Act → Prop} {V : Type u} {f : X → Y → V}
    {k : Tree S.R X → Tree S.R Y → Tree S.R V} {I : Tree S.R V → Prop}
    (hk : ∀ t u, Acts 𝒜 t → Acts 𝒜 u → I (k t u))
    (hself : ∀ x u, Acts 𝒜 u → I (Tree.side f k (Tree.ret x) u))
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} (h₁ : Acts 𝒜 c₁) (h₂ : Acts 𝒜 c₂) {a : S.Act}
    {κ : S.R a → Tree S.R V} (e : Tree.side f k c₁ c₂ = Tree.node a κ) :
    𝒜 a ∧ ∀ r, I (κ r) := by
  rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨a', κ', rfl⟩
  · rw [Tree.side_bot] at e
    exact (Tree.bot_ne_node a κ e).elim
  · rcases Tree.cases c₂ with rfl | ⟨y, rfl⟩ | ⟨a', κ', rfl⟩
    · rw [Tree.side_ret, Tree.bot_bind] at e
      exact (Tree.bot_ne_node a κ e).elim
    · rw [Tree.side_ret, Tree.ret_bind] at e
      exact (Tree.ret_ne_node _ a κ e).elim
    · rw [Tree.side_ret, Tree.bind_node] at e
      obtain rfl := Tree.node_act_inj e
      obtain rfl := Tree.node_inj e
      refine ⟨h₂.node.1, fun r => ?_⟩
      have := hself x (κ' r) (h₂.node.2 r)
      rwa [Tree.side_ret] at this
  · rw [Tree.side_node] at e
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨h₁.node.1, fun r => hk _ _ (h₁.node.2 r) h₂⟩

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem Acts.proof_inter (𝒮 : M.Sched) {𝒜 : S.Act → Prop} (hch : 𝒜 𝒮.ch) {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} (h₁ : Acts 𝒜 c₁) (h₂ : Acts 𝒜 c₂) : Acts 𝒜 (𝒮.inter c₁ c₂) := by
  classical
  let I : Tree S.R (X × Y) → Prop := fun t => ∃ (c₁ : Tree S.R X) (c₂ : Tree S.R Y),
    Acts 𝒜 c₁ ∧ Acts 𝒜 c₂ ∧ (t = 𝒮.inter c₁ c₂ ∨ t = 𝒮.interL c₁ c₂ ∨ t = 𝒮.interR c₁ c₂)
  refine ⟨I, ⟨c₁, c₂, h₁, h₂, Or.inl rfl⟩, ?_⟩
  rintro t a κ ⟨c₁, c₂, h₁, h₂, ht⟩ e
  rcases 𝒮.form_norm ht with ⟨rfl, hn₁, hn₂⟩ | rfl | rfl
  · rw [𝒮.inter_eq hn₁ hn₂] at e
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    refine ⟨hch, fun r => ⟨c₁, c₂, h₁, h₂, ?_⟩⟩
    by_cases hr : r = 𝒮.l
    · exact Or.inr (Or.inl (ite_eq_left hr))
    · exact Or.inr (Or.inr (ite_eq_right hr))
  · exact acts_side (I := I) (fun t u ht hu => ⟨t, u, ht, hu, Or.inl rfl⟩)
      (fun x u hu => ⟨Tree.ret x, u, Acts.proof_ret 𝒜 x, hu, Or.inr (Or.inl rfl)⟩) h₁ h₂ e
  · exact acts_side (I := I) (fun u t hu ht => ⟨t, u, ht, hu, Or.inl rfl⟩)
      (fun y t ht => ⟨t, Tree.ret y, ht, Acts.proof_ret 𝒜 y, Or.inr (Or.inr rfl)⟩) h₂ h₁ e

namespace Thread

variable {𝒜 : S.Act → Prop}

theorem proof_inter (𝒮 : M.Sched) (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (h𝒜 : ∀ a, 𝒜 a → M.PersAct a) (hch : 𝒜 𝒮.ch) {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)} (t₁ : M.Thread 𝒜 c₁ P₁ Q₁)
    (t₂ : M.Thread 𝒜 c₂ P₂ Q₂) :
    M.Thread 𝒜 (𝒮.inter c₁ c₂) (star P₁ P₂) (parPost 𝔸 Q₁ Q₂) := by
  obtain ⟨s₁, hs₁⟩ := t₁.sup
  obtain ⟨s₂, hs₂⟩ := t₂.sup
  obtain ⟨sQ₁, hQ₁⟩ := t₁.supQ
  obtain ⟨sQ₂, hQ₂⟩ := t₂.supQ
  refine ⟨Acts.proof_inter 𝒮 hch t₁.acts t₂.acts, ?_, ⟨s₁ ∪ s₂, ?_⟩, ⟨sQ₁ ∪ sQ₂, ?_⟩⟩
  · exact 𝒮.inter_triple hE (persInv_acts hW h𝒜) (persInv_acts hW h𝒜) t₁.triple t₂.triple
      hQ₁ hQ₂ hs₁ hs₂ (fun h hh => ⟨t₁.acts, (t₁.triple h hh _ _ (join_emp h)).1⟩)
      (fun h hh => ⟨t₂.acts, (t₂.triple h hh _ _ (join_emp h)).1⟩)
  · intro π hπ
    rw [𝒮.smul_inter, hs₁ π fun a ha => hπ a (by simp [Finset.mem_coe.1 ha]),
      hs₂ π fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])]
  · rw [Finset.coe_union]
    exact supports_parPost hQ₁ hQ₂

theorem proof_bind (hE : M.Equivariant) {c : Tree S.R X} {d : X → Tree S.R Y}
    {P : Set W} {Q : Set (X × W)} {Q' : Set (Y × W)} (t : M.Thread 𝒜 c P Q)
    (hd : ∀ x, M.Thread 𝒜 (d x) {h | (x, h) ∈ Q} Q') {sd : Finset 𝔸}
    (hsd : FunSupports (↑sd : Set 𝔸) d) [Inhabited X] : M.Thread 𝒜 (Tree.bind c d) P Q' := by
  obtain ⟨s, hs⟩ := t.sup
  obtain ⟨sQ, hQ⟩ := t.supQ
  obtain ⟨sQ', hQ'⟩ := (hd default).supQ
  refine ⟨t.acts.proof_bind fun x => (hd x).acts,
    Triple.bind hE hs hQ hQ' t.triple fun x => (hd x).triple, ⟨s ∪ sd, ?_⟩, ⟨sQ', hQ'⟩⟩
  rw [Finset.coe_union]
  exact Tree.supports_bind hs hsd

end Thread

end Machine

end SSA
