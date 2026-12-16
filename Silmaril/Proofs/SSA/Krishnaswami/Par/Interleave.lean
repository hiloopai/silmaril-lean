module

public import Silmaril.SSA.Krishnaswami.Par.Interleave.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Interleave.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u} {α : Type*}

section Side

variable {Z : Type u} (f : X → Y → Z) (k : Tree R X → Tree R Y → Tree R Z)

theorem proof_side_bind {A B : Type u} (f : X → Y → A) (k : Tree R X → Tree R Y → B)
    (φ : B → Tree R A) (c₁ : Tree R X) (c₂ : Tree R Y) :
    (side (fun x y => (Sum.inl (f x y) : A ⊕ B)) (fun t u => ret (Sum.inr (k t u))) c₁ c₂).bind
      (Sum.elim ret φ) = side f (fun t u => φ (k t u)) c₁ c₂ := by
  rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [side_bot, side_bot, bot_bind]
  · rw [side_ret, side_ret, bind_assoc]
    congr 1
    funext y
    rw [ret_bind]
    rfl
  · rw [side_node, side_node, bind_node]
    congr 1
    funext b
    rw [ret_bind]
    rfl

variable {f k}

theorem proof_side_eq_ret {c₁ : Tree R X} {c₂ : Tree R Y} {z : Z} (h : side f k c₁ c₂ = ret z) :
    ∃ x y, c₁ = ret x ∧ c₂ = ret y ∧ z = f x y := by
  rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [side_bot] at h
    exact (bot_ne_ret z h).elim
  · rw [side_ret] at h
    rcases Tree.cases c₂ with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [bot_bind] at h
      exact (bot_ne_ret z h).elim
    · rw [ret_bind] at h
      exact ⟨x, y, rfl, rfl, (ret_inj h).symm⟩
    · rw [bind_node] at h
      exact (ret_ne_node z _ _ h.symm).elim
  · rw [side_node] at h
    exact (ret_ne_node z _ _ h.symm).elim

theorem proof_side_eq_bot {c₁ : Tree R X} {c₂ : Tree R Y} (h : side f k c₁ c₂ = ⊥) :
    c₁ = ⊥ ∨ c₂ = ⊥ := by
  rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact Or.inl rfl
  · rw [side_ret] at h
    rcases Tree.cases c₂ with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · exact Or.inr rfl
    · rw [ret_bind] at h
      exact (bot_ne_ret _ h.symm).elim
    · rw [bind_node] at h
      exact (bot_ne_node _ _ h.symm).elim
  · rw [side_node] at h
    exact (bot_ne_node _ _ h.symm).elim

theorem proof_side_eq_node {c₁ : Tree R X} {c₂ : Tree R Y} {a : Act} {κ : R a → Tree R Z}
    (h : side f k c₁ c₂ = node a κ) :
    (∃ κ' : R a → Tree R X, c₁ = node a κ') ∨
      ∃ x, ∃ κ' : R a → Tree R Y, c₁ = ret x ∧ c₂ = node a κ' := by
  rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨a', κ', rfl⟩
  · rw [side_bot] at h
    exact (bot_ne_node _ _ h).elim
  · rw [side_ret] at h
    rcases Tree.cases c₂ with rfl | ⟨y, rfl⟩ | ⟨a', κ', rfl⟩
    · rw [bot_bind] at h
      exact (bot_ne_node _ _ h).elim
    · rw [ret_bind] at h
      exact (ret_ne_node _ _ _ h).elim
    · rw [bind_node] at h
      obtain rfl := node_act_inj h
      exact Or.inr ⟨x, κ', rfl, rfl⟩
  · rw [side_node] at h
    obtain rfl := node_act_inj h
    exact Or.inl ⟨κ', rfl⟩

end Side

end Tree

section Smul

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X Y Z : Type u} [MulAction (FinPerm 𝔸) X]
  [MulAction (FinPerm 𝔸) Y] [MulAction (FinPerm 𝔸) Z]

theorem Tree.proof_smul_node_fixed (π : FinPerm 𝔸) {a : S.Act} (ha : π • a = a)
    (κ : S.R a → Tree S.R X) :
    π • Tree.node a κ = Tree.node a fun r => π • κ (π⁻¹ • r : S.Ret a.kind) := by
  rw [Tree.smul_node]
  obtain ⟨k, v⟩ := a
  have hv : π • v = v := by
    have ha' : (⟨k, π • v⟩ : S.Act) = ⟨k, v⟩ := ha
    injection ha'
  have key : ∀ v' : S.Arg k, v' = v → ∀ g : S.Ret k → Tree S.R X,
      Tree.node (R := S.R) ⟨k, v'⟩ g = Tree.node ⟨k, v⟩ g := by
    rintro _ rfl g
    rfl
  exact key _ hv _

theorem Tree.proof_smul_side' (π : FinPerm 𝔸) {f f' : X → Y → Z}
    {k k' : Tree S.R X → Tree S.R Y → Tree S.R Z} (hf : ∀ x y, π • f x y = f' (π • x) (π • y))
    (hk : ∀ t u, π • k t u = k' (π • t) (π • u)) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    π • Tree.side f k c₁ c₂ = Tree.side f' k' (π • c₁) (π • c₂) := by
  rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [Tree.side_bot, Tree.smul_bot, Tree.smul_bot, Tree.side_bot]
  · rw [Tree.side_ret, Tree.smul_ret, Tree.side_ret, Tree.smul_bind]
    congr 1
    funext y
    rw [Tree.smul_ret, hf, smul_inv_smul]
  · rw [Tree.side_node, Tree.smul_node, Tree.smul_node, Tree.side_node]
    congr 1
    funext b
    rw [hk]

theorem Tree.proof_smul_side (π : FinPerm 𝔸) {f : X → Y → Z}
    {k : Tree S.R X → Tree S.R Y → Tree S.R Z} (hf : ∀ x y, π • f x y = f (π • x) (π • y))
    (hk : ∀ t u, π • k t u = k (π • t) (π • u)) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    π • Tree.side f k c₁ c₂ = Tree.side f k (π • c₁) (π • c₂) :=
  Tree.proof_smul_side' π hf hk c₁ c₂

end Smul

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

namespace Sched

variable (𝒮 : M.Sched)

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem proof_inter_ret_left (x : X) (c₂ : Tree S.R Y) :
    𝒮.inter (Tree.ret x) c₂ = c₂.bind fun y => Tree.ret (x, y) := by
  unfold inter
  rw [Tree.dagger_fix]
  unfold body
  rw [Tree.elimRet_ret, Tree.bind_assoc]
  congr 1
  funext y
  rw [Tree.ret_bind]
  rfl

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem proof_inter_ret_right (c₁ : Tree S.R X) (y : Y) :
    𝒮.inter c₁ (Tree.ret y) = c₁.bind fun x => Tree.ret (x, y) := by
  by_cases h : ∃ x, c₁ = Tree.ret x
  · obtain ⟨x, rfl⟩ := h
    rw [proof_inter_ret_left, Tree.ret_bind, Tree.ret_bind]
  · unfold inter
    rw [Tree.dagger_fix]
    unfold body
    rw [Tree.elimRet_of_ne fun x e => h ⟨x, e⟩, Tree.elimRet_ret, Tree.bind_assoc]
    congr 1
    funext x
    rw [Tree.ret_bind]
    rfl

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
open Classical in
theorem proof_inter_eq {c₁ : Tree S.R X} {c₂ : Tree S.R Y} (h₁ : ∀ x, c₁ ≠ Tree.ret x)
    (h₂ : ∀ y, c₂ ≠ Tree.ret y) :
    𝒮.inter c₁ c₂ = Tree.node 𝒮.ch fun b =>
      if b = 𝒮.l then 𝒮.interL c₁ c₂ else 𝒮.interR c₁ c₂ := by
  unfold inter
  rw [Tree.dagger_fix]
  unfold body
  rw [Tree.elimRet_of_ne h₁, Tree.elimRet_of_ne h₂]
  unfold choose
  rw [Tree.bind_node]
  congr 1
  funext b
  by_cases hb : b = 𝒮.l
  · rw [ite_eq_left hb, ite_eq_left hb]
    exact Tree.proof_side_bind (fun (x : X) (y : Y) => (x, y))
      (fun (t : Tree S.R X) (u : Tree S.R Y) => (t, u)) (Tree.dagger 𝒮.body) c₁ c₂
  · rw [ite_eq_right hb, ite_eq_right hb]
    exact Tree.proof_side_bind (fun (y : Y) (x : X) => (x, y))
      (fun (u : Tree S.R Y) (t : Tree S.R X) => (t, u)) (Tree.dagger 𝒮.body) c₂ c₁

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem proof_interL_ret (x : X) (c₂ : Tree S.R Y) :
    𝒮.interL (Tree.ret x) c₂ = c₂.bind fun y => Tree.ret (x, y) := Tree.side_ret _ _ _ _

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem proof_interL_node (a : S.Act) (κ : S.R a → Tree S.R X) (c₂ : Tree S.R Y) :
    𝒮.interL (Tree.node a κ) c₂ = Tree.node a fun b => 𝒮.inter (κ b) c₂ :=
  Tree.side_node _ _ _ _ _

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem proof_interR_ret (c₁ : Tree S.R X) (y : Y) :
    𝒮.interR c₁ (Tree.ret y) = c₁.bind fun x => Tree.ret (x, y) := Tree.side_ret _ _ _ _

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem proof_interR_node (c₁ : Tree S.R X) (a : S.Act) (κ : S.R a → Tree S.R Y) :
    𝒮.interR c₁ (Tree.node a κ) = Tree.node a fun b => 𝒮.inter c₁ (κ b) :=
  Tree.side_node _ _ _ _ _

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem proof_inter_eq_interL (x : X) (c₂ : Tree S.R Y) :
    𝒮.inter (Tree.ret x) c₂ = 𝒮.interL (Tree.ret x) c₂ := by
  rw [proof_inter_ret_left, proof_interL_ret]

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem proof_inter_eq_interR (c₁ : Tree S.R X) (y : Y) :
    𝒮.inter c₁ (Tree.ret y) = 𝒮.interR c₁ (Tree.ret y) := by
  rw [proof_inter_ret_right, proof_interR_ret]

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
open Classical in
theorem proof_inter_cases (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    (∃ x, c₁ = Tree.ret x) ∨ (∃ y, c₂ = Tree.ret y) ∨
      ((∀ x, c₁ ≠ Tree.ret x) ∧ (∀ y, c₂ ≠ Tree.ret y) ∧
        𝒮.inter c₁ c₂ = Tree.node 𝒮.ch fun b =>
          if b = 𝒮.l then 𝒮.interL c₁ c₂ else 𝒮.interR c₁ c₂) := by
  by_cases h₁ : ∃ x, c₁ = Tree.ret x
  · exact Or.inl h₁
  · by_cases h₂ : ∃ y, c₂ = Tree.ret y
    · exact Or.inr (Or.inl h₂)
    · exact Or.inr (Or.inr ⟨fun x e => h₁ ⟨x, e⟩, fun y e => h₂ ⟨y, e⟩,
        𝒮.proof_inter_eq (fun x e => h₁ ⟨x, e⟩) (fun y e => h₂ ⟨y, e⟩)⟩)

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem _root_.SSA.Tree.proof_smul_ne_ret (π : FinPerm 𝔸) {t : Tree S.R X} (h : ∀ x, t ≠ Tree.ret x)
    (x : X) : π • t ≠ Tree.ret x := fun e => h (π⁻¹ • x) (by
  rw [← Tree.smul_ret, ← e, inv_smul_smul])

open Classical in
theorem proof_smul_choose (π : FinPerm 𝔸) (p : Tree S.R X × Tree S.R Y) :
    π • 𝒮.choose p = 𝒮.choose (π • p) := by
  unfold choose
  rw [Tree.proof_smul_node_fixed π (𝒮.fix_ch π)]
  congr 1
  funext b
  rw [𝒮.fix_res π⁻¹ b]
  by_cases hb : b = 𝒮.l
  · rw [ite_eq_left hb, ite_eq_left hb]
    exact Tree.proof_smul_side π (f := fun (x : X) (y : Y) => (Sum.inl (x, y) : (X × Y) ⊕ (Tree S.R X × Tree S.R Y)))
      (k := fun (t : Tree S.R X) (u : Tree S.R Y) =>
        (Tree.ret (Sum.inr (t, u)) : Tree S.R ((X × Y) ⊕ (Tree S.R X × Tree S.R Y)))) (fun x y => rfl)
      (fun t u => by rw [Tree.smul_ret]; rfl) p.1 p.2
  · rw [ite_eq_right hb, ite_eq_right hb]
    exact Tree.proof_smul_side π (f := fun (y : Y) (x : X) => (Sum.inl (x, y) : (X × Y) ⊕ (Tree S.R X × Tree S.R Y)))
      (k := fun (u : Tree S.R Y) (t : Tree S.R X) =>
        (Tree.ret (Sum.inr (t, u)) : Tree S.R ((X × Y) ⊕ (Tree S.R X × Tree S.R Y)))) (fun x y => rfl)
      (fun t u => by rw [Tree.smul_ret]; rfl) p.2 p.1

theorem proof_smul_body (π : FinPerm 𝔸) (p : Tree S.R X × Tree S.R Y) :
    π • 𝒮.body p = 𝒮.body (π • p) := by
  obtain ⟨c₁, c₂⟩ := p
  unfold body
  show π • c₁.elimRet _ _ = (π • c₁).elimRet _ _
  by_cases h₁ : ∃ x, c₁ = Tree.ret x
  · obtain ⟨x, rfl⟩ := h₁
    rw [Tree.smul_ret, Tree.elimRet_ret, Tree.elimRet_ret, Tree.smul_bind]
    congr 1
    funext y
    rw [Tree.smul_ret]
    show Tree.ret (Sum.inl (π • x, π • π⁻¹ • y)) = _
    rw [smul_inv_smul]
  · have h₁' : ∀ x, c₁ ≠ Tree.ret x := fun x e => h₁ ⟨x, e⟩
    rw [Tree.elimRet_of_ne h₁', Tree.elimRet_of_ne (Tree.proof_smul_ne_ret π h₁')]
    show π • c₂.elimRet _ _ = (π • c₂).elimRet _ _
    by_cases h₂ : ∃ y, c₂ = Tree.ret y
    · obtain ⟨y, rfl⟩ := h₂
      rw [Tree.smul_ret, Tree.elimRet_ret, Tree.elimRet_ret, Tree.smul_bind]
      congr 1
      funext x
      rw [Tree.smul_ret]
      show Tree.ret (Sum.inl (π • π⁻¹ • x, π • y)) = _
      rw [smul_inv_smul]
    · have h₂' : ∀ y, c₂ ≠ Tree.ret y := fun y e => h₂ ⟨y, e⟩
      rw [Tree.elimRet_of_ne h₂', Tree.elimRet_of_ne (Tree.proof_smul_ne_ret π h₂')]
      exact 𝒮.proof_smul_choose π (c₁, c₂)

theorem proof_smul_inter (π : FinPerm 𝔸) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    π • 𝒮.inter c₁ c₂ = 𝒮.inter (π • c₁) (π • c₂) :=
  FunSupports.dagger (s := (∅ : Set 𝔸)) (fun π _ p => 𝒮.proof_smul_body π p) π (fun _ h => h.elim)
    (c₁, c₂)

theorem proof_smul_interL (π : FinPerm 𝔸) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    π • 𝒮.interL c₁ c₂ = 𝒮.interL (π • c₁) (π • c₂) :=
  Tree.proof_smul_side π (f := fun (x : X) (y : Y) => (x, y))
    (k := fun (t : Tree S.R X) (u : Tree S.R Y) => 𝒮.inter t u) (fun _ _ => rfl)
    (fun t u => 𝒮.proof_smul_inter π t u) c₁ c₂

theorem proof_smul_interR (π : FinPerm 𝔸) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    π • 𝒮.interR c₁ c₂ = 𝒮.interR (π • c₁) (π • c₂) :=
  Tree.proof_smul_side π (f := fun (y : Y) (x : X) => (x, y))
    (k := fun (u : Tree S.R Y) (t : Tree S.R X) => 𝒮.inter t u) (fun _ _ => rfl)
    (fun u t => 𝒮.proof_smul_inter π t u) c₂ c₁

end Sched

namespace Known

variable {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w : W}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_sup_mono {Z : Type u} [MulAction (FinPerm 𝔸) Z] {t : Tree S.R Z} {D D' : Finset 𝔸}
    (h : Supports (↑D : Set 𝔸) t) (hD : D ⊆ D') : Supports (↑D' : Set 𝔸) t :=
  fun π hπ => h π fun a ha => hπ a (Finset.mem_coe.2 (hD (Finset.mem_coe.1 ha)))

theorem proof_left (g : Known D c₁ c₂ w) (hI : M.NoInvent) {B : Finset 𝔸} {c₁' : Tree S.R X} {w' : W}
    (hs : M.Step c₁ w B c₁' w') : Known (D ∪ B) c₁' c₂ w' := by
  have e : D ∪ supp w ∪ B = D ∪ B := by rw [Finset.union_eq_left.2 g.sw]
  have := hs.supports hI g.s₁
  rw [e] at this
  exact ⟨this.1, proof_sup_mono g.s₂ Finset.subset_union_left, this.2⟩

theorem proof_right (g : Known D c₁ c₂ w) (hI : M.NoInvent) {B : Finset 𝔸} {c₂' : Tree S.R Y} {w' : W}
    (hs : M.Step c₂ w B c₂' w') : Known (D ∪ B) c₁ c₂' w' := by
  have e : D ∪ supp w ∪ B = D ∪ B := by rw [Finset.union_eq_left.2 g.sw]
  have := hs.supports hI g.s₂
  rw [e] at this
  exact ⟨proof_sup_mono g.s₁ Finset.subset_union_left, this.1, this.2⟩

theorem proof_inter (g : Known D c₁ c₂ w) (𝒮 : M.Sched) : Supports (↑D : Set 𝔸) (𝒮.inter c₁ c₂) :=
  fun π hπ => by rw [𝒮.proof_smul_inter, g.s₁ π hπ, g.s₂ π hπ]

theorem proof_interL (g : Known D c₁ c₂ w) (𝒮 : M.Sched) : Supports (↑D : Set 𝔸) (𝒮.interL c₁ c₂) :=
  fun π hπ => by rw [𝒮.proof_smul_interL, g.s₁ π hπ, g.s₂ π hπ]

theorem proof_interR (g : Known D c₁ c₂ w) (𝒮 : M.Sched) : Supports (↑D : Set 𝔸) (𝒮.interR c₁ c₂) :=
  fun π hπ => by rw [𝒮.proof_smul_interR, g.s₁ π hπ, g.s₂ π hπ]

end Known

namespace Sched

variable (𝒮 : M.Sched) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w : W}

theorem proof_step_left (h₁ : ∀ x, c₁ ≠ Tree.ret x) (h₂ : ∀ y, c₂ ≠ Tree.ret y)
    (hs : Supports (↑D : Set 𝔸) (𝒮.inter c₁ c₂)) (w : W) :
    M.Step (𝒮.inter c₁ c₂) w ∅ (𝒮.interL c₁ c₂) w :=
  ⟨𝒮.ch, _, _, 𝒮.l, 𝒮.proof_inter_eq h₁ h₂, 𝒮.step_eq w, Or.inl rfl, Finset.empty_subset _,
    ⟨D, hs, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, (ite_eq_left rfl).symm⟩

theorem proof_step_right (h₁ : ∀ x, c₁ ≠ Tree.ret x) (h₂ : ∀ y, c₂ ≠ Tree.ret y)
    (hs : Supports (↑D : Set 𝔸) (𝒮.inter c₁ c₂)) (w : W) :
    M.Step (𝒮.inter c₁ c₂) w ∅ (𝒮.interR c₁ c₂) w :=
  ⟨𝒮.ch, _, _, 𝒮.r, 𝒮.proof_inter_eq h₁ h₂, 𝒮.step_eq w, Or.inr rfl, Finset.empty_subset _,
    ⟨D, hs, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _,
    (ite_eq_right 𝒮.ne.symm).symm⟩

theorem proof_step_inv (h₁ : ∀ x, c₁ ≠ Tree.ret x) (h₂ : ∀ y, c₂ ≠ Tree.ret y) {B : Finset 𝔸}
    {t : Tree S.R (X × Y)} {w' : W} (h : M.Step (𝒮.inter c₁ c₂) w B t w') :
    B = ∅ ∧ w' = w ∧ (t = 𝒮.interL c₁ c₂ ∨ t = 𝒮.interR c₁ c₂) := by
  obtain ⟨a, κ, O, b, he, hstep, hmem, hsub, -, -, rfl⟩ := h
  rw [𝒮.proof_inter_eq h₁ h₂] at he
  obtain rfl := Tree.node_act_inj he
  obtain rfl := Tree.node_inj he
  rw [𝒮.step_eq] at hstep
  obtain rfl := Option.some.inj hstep
  rcases hmem with h | h
  · obtain ⟨e, rfl⟩ := res_eq_empty h hsub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, Or.inl (ite_eq_left rfl)⟩
  · obtain ⟨e, rfl⟩ := res_eq_empty h hsub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, Or.inr (ite_eq_right 𝒮.ne.symm)⟩

theorem proof_step_interL {B : Finset 𝔸} {c₁' : Tree S.R X} {w' : W} (hs : M.Step c₁ w B c₁' w')
    (hsup : Supports (↑D : Set 𝔸) (𝒮.interL c₁ c₂)) (hBD : Disjoint B D) :
    M.Step (𝒮.interL c₁ c₂) w B (𝒮.inter c₁' c₂) w' := by
  obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, -, hdis, rfl⟩ := hs
  exact ⟨a, _, O, b, 𝒮.proof_interL_node a κ c₂, hstep, hmem, hsub, ⟨D, hsup, hBD⟩, hdis, rfl⟩

theorem proof_step_interR {B : Finset 𝔸} {c₂' : Tree S.R Y} {w' : W} (hs : M.Step c₂ w B c₂' w')
    (hsup : Supports (↑D : Set 𝔸) (𝒮.interR c₁ c₂)) (hBD : Disjoint B D) :
    M.Step (𝒮.interR c₁ c₂) w B (𝒮.inter c₁ c₂') w' := by
  obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, -, hdis, rfl⟩ := hs
  exact ⟨a, _, O, b, 𝒮.proof_interR_node c₁ a κ, hstep, hmem, hsub, ⟨D, hsup, hBD⟩, hdis, rfl⟩

theorem proof_step_interL_inv (h₁ : Supports (↑D : Set 𝔸) c₁) (h₂ : Supports (↑D : Set 𝔸) c₂)
    {B : Finset 𝔸} (hBD : Disjoint B D) {t : Tree S.R (X × Y)} {w' : W}
    (h : M.Step (𝒮.interL c₁ c₂) w B t w') :
    (∃ c₁', M.Step c₁ w B c₁' w' ∧ t = 𝒮.inter c₁' c₂) ∨
      ∃ x c₂', c₁ = Tree.ret x ∧ M.Step c₂ w B c₂' w' ∧ t = 𝒮.interL (Tree.ret x) c₂' := by
  rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [interL, Tree.side_bot] at h
    exact (not_step_bot M h).elim
  · rw [proof_interL_ret] at h
    rcases Tree.cases c₂ with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at h
      exact (not_step_bot M h).elim
    · rw [Tree.ret_bind] at h
      exact (not_step_ret M h).elim
    · obtain ⟨b, rfl, hst⟩ := Step.of_bind_node h₂ h hBD
      exact Or.inr ⟨x, κ b, rfl, hst, (𝒮.proof_interL_ret x (κ b)).symm⟩
  · rw [proof_interL_node] at h
    obtain ⟨a', κ', O, b, he, hstep, hmem, hsub, -, hdis, rfl⟩ := h
    obtain rfl := Tree.node_act_inj he
    obtain rfl := Tree.node_inj he
    exact Or.inl ⟨κ b, ⟨a, κ, O, b, rfl, hstep, hmem, hsub, ⟨D, h₁, hBD⟩, hdis, rfl⟩, rfl⟩

theorem proof_step_interR_inv (h₁ : Supports (↑D : Set 𝔸) c₁) (h₂ : Supports (↑D : Set 𝔸) c₂)
    {B : Finset 𝔸} (hBD : Disjoint B D) {t : Tree S.R (X × Y)} {w' : W}
    (h : M.Step (𝒮.interR c₁ c₂) w B t w') :
    (∃ c₂', M.Step c₂ w B c₂' w' ∧ t = 𝒮.inter c₁ c₂') ∨
      ∃ y c₁', c₂ = Tree.ret y ∧ M.Step c₁ w B c₁' w' ∧ t = 𝒮.interR c₁' (Tree.ret y) := by
  rcases Tree.cases c₂ with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [interR, Tree.side_bot] at h
    exact (not_step_bot M h).elim
  · rw [proof_interR_ret] at h
    rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at h
      exact (not_step_bot M h).elim
    · rw [Tree.ret_bind] at h
      exact (not_step_ret M h).elim
    · obtain ⟨b, rfl, hst⟩ := Step.of_bind_node h₁ h hBD
      exact Or.inr ⟨y, κ b, rfl, hst, (𝒮.proof_interR_ret (κ b) y).symm⟩
  · rw [proof_interR_node] at h
    obtain ⟨a', κ', O, b, he, hstep, hmem, hsub, -, hdis, rfl⟩ := h
    obtain rfl := Tree.node_act_inj he
    obtain rfl := Tree.node_inj he
    exact Or.inl ⟨κ b, ⟨a, κ, O, b, rfl, hstep, hmem, hsub, ⟨D, h₂, hBD⟩, hdis, rfl⟩, rfl⟩

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem proof_form_norm (𝒮 : M.Sched) {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {t : Tree S.R (X × Y)}
    (h : t = 𝒮.inter c₁ c₂ ∨ t = 𝒮.interL c₁ c₂ ∨ t = 𝒮.interR c₁ c₂) :
    (t = 𝒮.inter c₁ c₂ ∧ (∀ x, c₁ ≠ Tree.ret x) ∧ ∀ y, c₂ ≠ Tree.ret y) ∨
      t = 𝒮.interL c₁ c₂ ∨ t = 𝒮.interR c₁ c₂ := by
  rcases h with rfl | h | h
  · rcases 𝒮.proof_inter_cases c₁ c₂ with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨h₁, h₂, -⟩
    · exact Or.inr (Or.inl (𝒮.proof_inter_eq_interL x c₂))
    · exact Or.inr (Or.inr (𝒮.proof_inter_eq_interR c₁ y))
    · exact Or.inl ⟨rfl, h₁, h₂⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

omit [Infinite 𝔸] in
theorem proof_funSupports_pair_left {y : Y} (h : Supports (↑D : Set 𝔸) (Tree.ret y : Tree S.R Y)) :
    FunSupports (↑D : Set 𝔸) fun x : X => (Tree.ret (x, y) : Tree S.R (X × Y)) :=
  fun π hπ x => by
    have := Tree.ret_inj ((Tree.smul_ret π y).symm.trans (h π hπ))
    rw [Tree.smul_ret]
    show Tree.ret (π • x, π • y) = _
    rw [this]

omit [Infinite 𝔸] in
theorem proof_funSupports_pair_right {x : X} (h : Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X)) :
    FunSupports (↑D : Set 𝔸) fun y : Y => (Tree.ret (x, y) : Tree S.R (X × Y)) :=
  fun π hπ y => by
    have := Tree.ret_inj ((Tree.smul_ret π x).symm.trans (h π hπ))
    rw [Tree.smul_ret]
    show Tree.ret (π • x, π • y) = _
    rw [this]

theorem proof_step_ret_right {y : Y} (g : Known D c₁ (Tree.ret y : Tree S.R Y) w) {B : Finset 𝔸}
    {c₁' : Tree S.R X} {w' : W} (hs : M.Step c₁ w B c₁' w') (hd : Disjoint B D) :
    M.Step (𝒮.inter c₁ (Tree.ret y)) w B (𝒮.inter c₁' (Tree.ret y)) w' := by
  rw [proof_inter_ret_right, proof_inter_ret_right]
  exact hs.bind (proof_funSupports_pair_left g.s₂) hd

theorem proof_step_ret_left {x : X} (g : Known D (Tree.ret x : Tree S.R X) c₂ w) {B : Finset 𝔸}
    {c₂' : Tree S.R Y} {w' : W} (hs : M.Step c₂ w B c₂' w') (hd : Disjoint B D) :
    M.Step (𝒮.inter (Tree.ret x) c₂) w B (𝒮.inter (Tree.ret x) c₂') w' := by
  rw [proof_inter_ret_left, proof_inter_ret_left]
  exact hs.bind (proof_funSupports_pair_right g.s₁) hd

theorem proof_pExits_of_exitsD (hI : M.NoInvent) {D : Finset 𝔸} {t : Tree S.R (X × Y)} {w w' : W}
    {B : Finset 𝔸} {z : X × Y} (h : M.ExitsD D t w B z w') :
    ∀ (c₁ : Tree S.R X) (c₂ : Tree S.R Y), Known D c₁ c₂ w →
      (t = 𝒮.inter c₁ c₂ ∨ t = 𝒮.interL c₁ c₂ ∨ t = 𝒮.interR c₁ c₂) →
      M.PExits D c₁ c₂ w B z.1 z.2 w' := by
  induction h with
  | ret D z w =>
    intro c₁ c₂ _ ht
    rcases 𝒮.proof_form_norm ht with ⟨e, h₁, h₂⟩ | e | e
    · rw [𝒮.proof_inter_eq h₁ h₂] at e
      exact (Tree.ret_ne_node _ _ _ e).elim
    · obtain ⟨x, y, rfl, rfl, rfl⟩ := Tree.proof_side_eq_ret e.symm
      exact PExits.ret D x y w
    · obtain ⟨y, x, rfl, rfl, rfl⟩ := Tree.proof_side_eq_ret e.symm
      exact PExits.ret D x y w
  | @step D t t' w w' w'' B B' z hs hd _ ih =>
    intro c₁ c₂ g ht
    rcases 𝒮.proof_form_norm ht with ⟨rfl, h₁, h₂⟩ | rfl | rfl
    · obtain ⟨rfl, rfl, ht⟩ := 𝒮.proof_step_inv h₁ h₂ hs
      rw [Finset.union_empty] at ih
      rw [Finset.empty_union]
      rcases ht with e | e
      · exact ih c₁ c₂ g (Or.inr (Or.inl e))
      · exact ih c₁ c₂ g (Or.inr (Or.inr e))
    · rcases 𝒮.proof_step_interL_inv g.s₁ g.s₂ hd hs with ⟨c₁', hst, rfl⟩ | ⟨x, c₂', rfl, hst, rfl⟩
      · exact PExits.step (PStep.left hst) hd (ih c₁' c₂ (g.proof_left hI hst) (Or.inl rfl))
      · exact PExits.step (PStep.right hst) hd
          (ih _ c₂' (g.proof_right hI hst) (Or.inr (Or.inl rfl)))
    · rcases 𝒮.proof_step_interR_inv g.s₁ g.s₂ hd hs with ⟨c₂', hst, rfl⟩ | ⟨y, c₁', rfl, hst, rfl⟩
      · exact PExits.step (PStep.right hst) hd (ih c₁ c₂' (g.proof_right hI hst) (Or.inl rfl))
      · exact PExits.step (PStep.left hst) hd
          (ih c₁' _ (g.proof_left hI hst) (Or.inr (Or.inr rfl)))

theorem proof_exitsD_of_pExits (hI : M.NoInvent) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {w w' : W} {B : Finset 𝔸} {x : X} {y : Y} (h : M.PExits D c₁ c₂ w B x y w') :
    Known D c₁ c₂ w → M.ExitsD D (𝒮.inter c₁ c₂) w B (x, y) w' := by
  induction h with
  | ret D x y w =>
    intro g
    rw [proof_inter_ret_left, Tree.ret_bind]
    exact ExitsD.ret _ _ _
  | @step D c₁ c₁' c₂ c₂' w w' w'' B B' x y hp hd _ ih =>
    intro g
    cases hp with
    | left hs =>
      have h₁ : ∀ x, c₁ ≠ Tree.ret x := fun x e => M.not_step_ret (e ▸ hs)
      by_cases h₂ : ∃ y, c₂ = Tree.ret y
      · obtain ⟨y', rfl⟩ := h₂
        exact ExitsD.step (𝒮.proof_step_ret_right g hs hd) hd (ih (g.proof_left hI hs))
      · have h₂' : ∀ y, c₂ ≠ Tree.ret y := fun y e => h₂ ⟨y, e⟩
        have h2 := ExitsD.step (𝒮.proof_step_interL hs (g.proof_interL 𝒮) hd) hd (ih (g.proof_left hI hs))
        have h1 := ExitsD.step (𝒮.proof_step_left h₁ h₂' (g.proof_inter 𝒮) _)
          (Finset.disjoint_empty_left _) (by rw [Finset.union_empty]; exact h2)
        rwa [Finset.empty_union] at h1
    | right hs =>
      have h₂ : ∀ y, c₂ ≠ Tree.ret y := fun y e => M.not_step_ret (e ▸ hs)
      by_cases h₁ : ∃ x, c₁ = Tree.ret x
      · obtain ⟨x', rfl⟩ := h₁
        exact ExitsD.step (𝒮.proof_step_ret_left g hs hd) hd (ih (g.proof_right hI hs))
      · have h₁' : ∀ x, c₁ ≠ Tree.ret x := fun x e => h₁ ⟨x, e⟩
        have h2 := ExitsD.step (𝒮.proof_step_interR hs (g.proof_interR 𝒮) hd) hd (ih (g.proof_right hI hs))
        have h1 := ExitsD.step (𝒮.proof_step_right h₁' h₂ (g.proof_inter 𝒮) _)
          (Finset.disjoint_empty_left _) (by rw [Finset.union_empty]; exact h2)
        rwa [Finset.empty_union] at h1

theorem proof_exitsTo_inter_iff (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c₁ c₂ w)
    (o : Res 𝔸 ((X × Y) × W)) : M.ExitsTo (𝒮.inter c₁ c₂) w o ↔ M.PExitsTo D c₁ c₂ w o := by
  constructor
  · rintro ⟨B, z, w', hex, rfl⟩
    obtain ⟨B₁, z₁, w₁, hD, heq⟩ := hex.exitsD hE D
    exact ⟨B₁, z₁.1, z₁.2, w₁, 𝒮.proof_pExits_of_exitsD hI hD c₁ c₂ g (Or.inl rfl), heq⟩
  · rintro ⟨B, x, y, w', hp, rfl⟩
    exact ⟨B, (x, y), w', (𝒮.proof_exitsD_of_pExits hI hp g).exits, rfl⟩

theorem proof_divD_of_pDiv (hI : M.NoInvent) (h : M.PDiv D c₁ c₂ w) (g : Known D c₁ c₂ w) :
    M.DivD D (𝒮.inter c₁ c₂) w := by
  let I₀ : Finset 𝔸 → Tree S.R (X × Y) → W → Prop := fun D t w =>
    ∃ (c₁ : Tree S.R X) (c₂ : Tree S.R Y), Known D c₁ c₂ w ∧ M.PDiv D c₁ c₂ w ∧ t = 𝒮.inter c₁ c₂
  refine ⟨fun D t w => t = ⊥ ∨ I₀ D t w ∨
    ∃ B t' w', M.Step t w B t' w' ∧ Disjoint B D ∧ I₀ (D ∪ B) t' w',
    Or.inr (Or.inl ⟨c₁, c₂, g, h, rfl⟩), ?_⟩
  rintro D t w (rfl | ⟨c₁, c₂, g, hd, rfl⟩ | ⟨B, t', w', hs, hdis, hI₀⟩)
  · exact Or.inl rfl
  · rcases hd.unfold with rfl | rfl | ⟨B, c₁', c₂', w', hp, hdis, hd'⟩
    · have h₁ : ∀ x, (⊥ : Tree S.R X) ≠ Tree.ret x := fun x e => Tree.bot_ne_ret x e
      by_cases h₂ : ∃ y, c₂ = Tree.ret y
      · obtain ⟨y, rfl⟩ := h₂
        left
        rw [proof_inter_ret_right, Tree.bot_bind]
      · exact Or.inr ⟨∅, _, w, 𝒮.proof_step_left h₁ (fun y e => h₂ ⟨y, e⟩) (g.proof_inter 𝒮) w,
          Finset.disjoint_empty_left D, Or.inl (Tree.side_bot _ _ _)⟩
    · have h₂ : ∀ y, (⊥ : Tree S.R Y) ≠ Tree.ret y := fun y e => Tree.bot_ne_ret y e
      by_cases h₁ : ∃ x, c₁ = Tree.ret x
      · obtain ⟨x, rfl⟩ := h₁
        left
        rw [proof_inter_ret_left, Tree.bot_bind]
      · exact Or.inr ⟨∅, _, w, 𝒮.proof_step_right (fun x e => h₁ ⟨x, e⟩) h₂ (g.proof_inter 𝒮) w,
          Finset.disjoint_empty_left D, Or.inl (Tree.side_bot _ _ _)⟩
    · right
      cases hp with
      | left hs =>
        have h₁ : ∀ x, c₁ ≠ Tree.ret x := fun x e => M.not_step_ret (e ▸ hs)
        by_cases h₂ : ∃ y, c₂ = Tree.ret y
        · obtain ⟨y, rfl⟩ := h₂
          exact ⟨B, _, w', 𝒮.proof_step_ret_right g hs hdis, hdis,
            Or.inr (Or.inl ⟨c₁', _, g.proof_left hI hs, hd', rfl⟩)⟩
        · refine ⟨∅, _, w, 𝒮.proof_step_left h₁ (fun y e => h₂ ⟨y, e⟩) (g.proof_inter 𝒮) w,
            Finset.disjoint_empty_left D, ?_⟩
          rw [Finset.union_empty]
          exact Or.inr (Or.inr ⟨B, _, w', 𝒮.proof_step_interL hs (g.proof_interL 𝒮) hdis, hdis,
            c₁', c₂, g.proof_left hI hs, hd', rfl⟩)
      | right hs =>
        have h₂ : ∀ y, c₂ ≠ Tree.ret y := fun y e => M.not_step_ret (e ▸ hs)
        by_cases h₁ : ∃ x, c₁ = Tree.ret x
        · obtain ⟨x, rfl⟩ := h₁
          exact ⟨B, _, w', 𝒮.proof_step_ret_left g hs hdis, hdis,
            Or.inr (Or.inl ⟨_, c₂', g.proof_right hI hs, hd', rfl⟩)⟩
        · refine ⟨∅, _, w, 𝒮.proof_step_right (fun x e => h₁ ⟨x, e⟩) h₂ (g.proof_inter 𝒮) w,
            Finset.disjoint_empty_left D, ?_⟩
          rw [Finset.union_empty]
          exact Or.inr (Or.inr ⟨B, _, w', 𝒮.proof_step_interR hs (g.proof_interR 𝒮) hdis, hdis,
            c₁, c₂', g.proof_right hI hs, hd', rfl⟩)
  · exact Or.inr ⟨B, t', w', hs, hdis, Or.inr (Or.inl hI₀)⟩

theorem proof_pDiv_of_divD (hI : M.NoInvent) (h : M.DivD D (𝒮.inter c₁ c₂) w) (g : Known D c₁ c₂ w) :
    M.PDiv D c₁ c₂ w := by
  refine ⟨fun D c₁ c₂ w => Known D c₁ c₂ w ∧ (M.DivD D (𝒮.inter c₁ c₂) w ∨
    M.DivD D (𝒮.interL c₁ c₂) w ∨ M.DivD D (𝒮.interR c₁ c₂) w), ⟨g, Or.inl h⟩, ?_⟩
  have hL : ∀ (D : Finset 𝔸) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (w : W), Known D c₁ c₂ w →
      M.DivD D (𝒮.interL c₁ c₂) w → c₁ = ⊥ ∨ c₂ = ⊥ ∨
      ∃ B c₁' c₂' w', M.PStep c₁ c₂ w B c₁' c₂' w' ∧ Disjoint B D ∧ (Known (D ∪ B) c₁' c₂' w' ∧
        (M.DivD (D ∪ B) (𝒮.inter c₁' c₂') w' ∨ M.DivD (D ∪ B) (𝒮.interL c₁' c₂') w' ∨
          M.DivD (D ∪ B) (𝒮.interR c₁' c₂') w')) := by
    intro D c₁ c₂ w g h
    rcases h.unfold with e | ⟨B, t, w', hs, hdis, hd⟩
    · rcases Tree.proof_side_eq_bot e with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rcases 𝒮.proof_step_interL_inv g.s₁ g.s₂ hdis hs with ⟨c₁', hst, rfl⟩ | ⟨x, c₂', rfl, hst, rfl⟩
      · exact Or.inr (Or.inr ⟨B, c₁', c₂, w', PStep.left hst, hdis, g.proof_left hI hst, Or.inl hd⟩)
      · exact Or.inr (Or.inr ⟨B, _, c₂', w', PStep.right hst, hdis, g.proof_right hI hst,
          Or.inr (Or.inl hd)⟩)
  have hR : ∀ (D : Finset 𝔸) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (w : W), Known D c₁ c₂ w →
      M.DivD D (𝒮.interR c₁ c₂) w → c₁ = ⊥ ∨ c₂ = ⊥ ∨
      ∃ B c₁' c₂' w', M.PStep c₁ c₂ w B c₁' c₂' w' ∧ Disjoint B D ∧ (Known (D ∪ B) c₁' c₂' w' ∧
        (M.DivD (D ∪ B) (𝒮.inter c₁' c₂') w' ∨ M.DivD (D ∪ B) (𝒮.interL c₁' c₂') w' ∨
          M.DivD (D ∪ B) (𝒮.interR c₁' c₂') w')) := by
    intro D c₁ c₂ w g h
    rcases h.unfold with e | ⟨B, t, w', hs, hdis, hd⟩
    · rcases Tree.proof_side_eq_bot e with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inl e
    · rcases 𝒮.proof_step_interR_inv g.s₁ g.s₂ hdis hs with ⟨c₂', hst, rfl⟩ | ⟨y, c₁', rfl, hst, rfl⟩
      · exact Or.inr (Or.inr ⟨B, c₁, c₂', w', PStep.right hst, hdis, g.proof_right hI hst, Or.inl hd⟩)
      · exact Or.inr (Or.inr ⟨B, c₁', _, w', PStep.left hst, hdis, g.proof_left hI hst,
          Or.inr (Or.inr hd)⟩)
  rintro D c₁ c₂ w ⟨g, h | h | h⟩
  · rcases 𝒮.proof_inter_cases c₁ c₂ with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨h₁, h₂, -⟩
    · rw [proof_inter_eq_interL] at h
      exact hL D _ c₂ w g h
    · rw [proof_inter_eq_interR] at h
      exact hR D c₁ _ w g h
    · rcases h.unfold with e | ⟨B, t, w', hs, hdis, hd⟩
      · rw [𝒮.proof_inter_eq h₁ h₂] at e
        exact (Tree.bot_ne_node _ _ e.symm).elim
      · obtain ⟨rfl, rfl, ht⟩ := 𝒮.proof_step_inv h₁ h₂ hs
        rw [Finset.union_empty] at hd
        rcases ht with rfl | rfl
        · exact hL D c₁ c₂ w' g hd
        · exact hR D c₁ c₂ w' g hd
  · exact hL D c₁ c₂ w g h
  · exact hR D c₁ c₂ w g h

theorem proof_pReaches_of_reachesAv (hI : M.NoInvent) {D : Finset 𝔸} {t t' : Tree S.R (X × Y)}
    {w w' : W} (h : M.ReachesAv D t w t' w') :
    ∀ (c₁ : Tree S.R X) (c₂ : Tree S.R Y), Known D c₁ c₂ w →
      (t = 𝒮.inter c₁ c₂ ∨ t = 𝒮.interL c₁ c₂ ∨ t = 𝒮.interR c₁ c₂) →
      ∃ e₁ e₂, M.PReaches D c₁ c₂ w e₁ e₂ w' ∧
        (t' = 𝒮.inter e₁ e₂ ∨ t' = 𝒮.interL e₁ e₂ ∨ t' = 𝒮.interR e₁ e₂) := by
  induction h with
  | refl D t w => exact fun c₁ c₂ _ ht => ⟨c₁, c₂, PReaches.refl D c₁ c₂ w, ht⟩
  | @step D t t₁ t' w w₁ w' B N hs hd _ ih =>
    intro c₁ c₂ g ht
    have hts : Supports (↑D : Set 𝔸) t := by
      rcases ht with rfl | rfl | rfl
      exacts [g.proof_inter 𝒮, g.proof_interL 𝒮, g.proof_interR 𝒮]
    have e : D ∪ supp w ∪ N = D ∪ B := by
      have hN := hs.names_subset hI hts
      rw [Finset.union_eq_left.2 g.sw] at hN ⊢
      exact Finset.Subset.antisymm (Finset.union_subset Finset.subset_union_left hN)
        (Finset.union_subset_union_right hs.subset)
    rw [e] at ih
    replace hs := hs.step
    rcases 𝒮.proof_form_norm ht with ⟨rfl, h₁, h₂⟩ | rfl | rfl
    · obtain ⟨rfl, rfl, ht⟩ := 𝒮.proof_step_inv h₁ h₂ hs
      rw [Finset.union_empty] at ih
      rcases ht with e | e
      · exact ih c₁ c₂ g (Or.inr (Or.inl e))
      · exact ih c₁ c₂ g (Or.inr (Or.inr e))
    · rcases 𝒮.proof_step_interL_inv g.s₁ g.s₂ hd hs with ⟨c₁', hst, rfl⟩ | ⟨x, c₂', rfl, hst, rfl⟩
      · obtain ⟨e₁, e₂, hr, hf⟩ := ih c₁' c₂ (g.proof_left hI hst) (Or.inl rfl)
        exact ⟨e₁, e₂, PReaches.step (PStep.left hst) hd hr, hf⟩
      · obtain ⟨e₁, e₂, hr, hf⟩ := ih _ c₂' (g.proof_right hI hst) (Or.inr (Or.inl rfl))
        exact ⟨e₁, e₂, PReaches.step (PStep.right hst) hd hr, hf⟩
    · rcases 𝒮.proof_step_interR_inv g.s₁ g.s₂ hd hs with ⟨c₂', hst, rfl⟩ | ⟨y, c₁', rfl, hst, rfl⟩
      · obtain ⟨e₁, e₂, hr, hf⟩ := ih c₁ c₂' (g.proof_right hI hst) (Or.inl rfl)
        exact ⟨e₁, e₂, PReaches.step (PStep.right hst) hd hr, hf⟩
      · obtain ⟨e₁, e₂, hr, hf⟩ := ih c₁' _ (g.proof_left hI hst) (Or.inr (Or.inr rfl))
        exact ⟨e₁, e₂, PReaches.step (PStep.left hst) hd hr, hf⟩

theorem proof_not_halts_inter (hE : M.Equivariant) (hI : M.NoInvent) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) (hch : ∀ w, ¬ P 𝒮.ch w)
    (g : Known D c₁ c₂ w)
    (hsafe : ∀ e₁ e₂ w', M.PReaches D c₁ c₂ w e₁ e₂ w' →
      (∀ a κ, e₁ = Tree.node a κ → ¬ P a w') ∧ (∀ a κ, e₂ = Tree.node a κ → ¬ P a w')) :
    ¬ M.Halts P (𝒮.inter c₁ c₂) w := by
  intro hf
  obtain ⟨t', w', a, κ, hr, rfl, hPa⟩ := Halts.avoiding hE hP hf D
  obtain ⟨e₁, e₂, hp, hform⟩ := 𝒮.proof_pReaches_of_reachesAv hI hr c₁ c₂ g (Or.inl rfl)
  rcases 𝒮.proof_form_norm hform with ⟨e, h₁, h₂⟩ | e | e
  · rw [𝒮.proof_inter_eq h₁ h₂] at e
    obtain rfl := Tree.node_act_inj e
    exact hch _ hPa
  · rcases Tree.proof_side_eq_node e.symm with ⟨κ', rfl⟩ | ⟨x, κ', rfl, rfl⟩
    · exact (hsafe _ _ _ hp).1 a κ' rfl hPa
    · exact (hsafe _ _ _ hp).2 a κ' rfl hPa
  · rcases Tree.proof_side_eq_node e.symm with ⟨κ', rfl⟩ | ⟨y, κ', rfl, rfl⟩
    · exact (hsafe _ _ _ hp).2 a κ' rfl hPa
    · exact (hsafe _ _ _ hp).1 a κ' rfl hPa

theorem proof_not_blocked_inter (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c₁ c₂ w)
    (hsafe : ∀ e₁ e₂ w', M.PReaches D c₁ c₂ w e₁ e₂ w' →
      (∀ a κ, e₁ = Tree.node a κ → M.step a w' ≠ some ∅) ∧
      (∀ a κ, e₂ = Tree.node a κ → M.step a w' ≠ some ∅)) :
    ¬ M.Blocked (𝒮.inter c₁ c₂) w :=
  fun hb => 𝒮.proof_not_halts_inter hE hI (P := fun a w => M.step a w = some ∅)
    (fun π a w h => hE.block π a w h)
    (fun w h => by
      rw [𝒮.step_eq] at h
      have hmem : Res.mk ∅ (𝒮.l, w) ∈
          {o : Res 𝔸 (S.Ret 𝒮.ch.kind × W) | o = Res.mk ∅ (𝒮.l, w) ∨ o = Res.mk ∅ (𝒮.r, w)} :=
        Or.inl rfl
      rw [Option.some.inj h] at hmem
      exact hmem) g hsafe ((blocked_iff_halts M _ _).1 hb)

end Sched

omit [Infinite 𝔸] in
theorem proof_supports_parPost {s₁ s₂ : Set 𝔸} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hQ₁ : Supports s₁ Q₁) (hQ₂ : Supports s₂ Q₂) : Supports (s₁ ∪ s₂) (parPost 𝔸 Q₁ Q₂) := by
  refine supports_set fun π hπ p hp => ?_
  obtain ⟨h₁, h₂, hj, m₁, m₂⟩ := hp
  exact ⟨π • h₁, π • h₂, NomSepAlg.join_smul π hj,
    Supports.smul_mem hQ₁ (fun a ha => hπ a (Or.inl ha)) m₁,
    Supports.smul_mem hQ₂ (fun a ha => hπ a (Or.inr ha)) m₂⟩

end Machine

end SSA
