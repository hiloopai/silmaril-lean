module

public import Silmaril.SSA.Krishnaswami.Par.ChSim.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.ChSim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChSim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Tree.Match

variable {Act : Type u} {R : Act → Type u} {X X' X'' : Type u}

theorem mono {ρ ρ' : X → X' → Prop} {r r' : Tree R X → Tree R X' → Prop}
    (hρ : ∀ x x', ρ x x' → ρ' x x') (hr : ∀ t t', r t t' → r' t t') {t : Tree R X}
    {t' : Tree R X'} (h : Tree.Match ρ r t t') : Tree.Match ρ' r' t t' :=
  proof_mono hρ hr h

theorem refl {r : Tree R X → Tree R X → Prop} (hr : ∀ t, r t t) (t : Tree R X) :
    Tree.Match Eq r t t :=
  proof_refl hr t

theorem comp {ρ : X → X' → Prop} {σ : X' → X'' → Prop} {r : Tree R X → Tree R X' → Prop}
    {s : Tree R X' → Tree R X'' → Prop} {t : Tree R X} {t' : Tree R X'} {t'' : Tree R X''}
    (h : Tree.Match ρ r t t') (h' : Tree.Match σ s t' t'') :
    Tree.Match (fun x z => ∃ y, ρ x y ∧ σ y z) (fun u w => ∃ v, r u v ∧ s v w) t t'' :=
  proof_comp h h'

theorem ret_left {ρ : X → X' → Prop} {r : Tree R X → Tree R X' → Prop} {x : X}
    {t' : Tree R X'} (h : Tree.Match ρ r (Tree.ret x) t') : ∃ x', t' = Tree.ret x' ∧ ρ x x' :=
  proof_ret_left h

theorem bot_left {ρ : X → X' → Prop} {r : Tree R X → Tree R X' → Prop}
    {t' : Tree R X'} (h : Tree.Match ρ r ⊥ t') : t' = ⊥ :=
  proof_bot_left h

theorem node_left {ρ : X → X' → Prop} {r : Tree R X → Tree R X' → Prop} {a : Act}
    {κ : R a → Tree R X} {t' : Tree R X'} (h : Tree.Match ρ r (Tree.node a κ) t') :
    ∃ κ' : R a → Tree R X', t' = Tree.node a κ' ∧ ∀ b, r (κ b) (κ' b) :=
  proof_node_left h

end Tree.Match

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' X'' Y Y' : Type u}

namespace Sched

variable (𝒮 : M.Sched)

variable {𝒮}

theorem chStep_l (κ : S.R 𝒮.ch → Tree S.R X) : 𝒮.ChStep (Tree.node 𝒮.ch κ) (κ 𝒮.l) :=
  proof_chStep_l κ

theorem chStep_r (κ : S.R 𝒮.ch → Tree S.R X) : 𝒮.ChStep (Tree.node 𝒮.ch κ) (κ 𝒮.r) :=
  proof_chStep_r κ

theorem ChStep.inv {κ : S.R 𝒮.ch → Tree S.R X} {t' : Tree S.R X}
    (h : 𝒮.ChStep (Tree.node 𝒮.ch κ) t') : t' = κ 𝒮.l ∨ t' = κ 𝒮.r :=
  ChStep.proof_inv h

theorem ChStep.not_noCh {t t' : Tree S.R X} (h : 𝒮.ChStep t t') : ¬ 𝒮.NoCh t :=
  ChStep.proof_not_noCh h

theorem ChStep.ne_ret {t t' : Tree S.R X} (h : 𝒮.ChStep t t') (x : X) : t ≠ Tree.ret x := by
  obtain ⟨κ, rfl, -⟩ := h
  exact fun e => Tree.ret_ne_node _ _ _ e.symm

theorem noCh_ret (x : X) : 𝒮.NoCh (Tree.ret x : Tree S.R X) :=
  proof_noCh_ret x

theorem noCh_bot : 𝒮.NoCh (⊥ : Tree S.R X) :=
  proof_noCh_bot

theorem noCh_node {a : S.Act} (ha : a ≠ 𝒮.ch) (κ : S.R a → Tree S.R X) :
    𝒮.NoCh (Tree.node a κ) :=
  proof_noCh_node ha κ

/-- A tree is one at which the scheduler does not choose, or a choice. -/
theorem noCh_or (t : Tree S.R X) : 𝒮.NoCh t ∨ ∃ κ : S.R 𝒮.ch → Tree S.R X, t = Tree.node 𝒮.ch κ := by
  by_cases h : ∃ κ : S.R 𝒮.ch → Tree S.R X, t = Tree.node 𝒮.ch κ
  · exact Or.inr h
  · exact Or.inl fun κ e => h ⟨κ, e⟩

/-- A tree at which the scheduler does not choose: `⊥`, a leaf, or a node of another action. -/
theorem NoCh.cases {t : Tree S.R X} (h : 𝒮.NoCh t) :
    t = ⊥ ∨ (∃ x, t = Tree.ret x) ∨
      ∃ (a : S.Act) (κ : S.R a → Tree S.R X), a ≠ 𝒮.ch ∧ t = Tree.node a κ :=
  NoCh.proof_cases h

theorem Reach.refl (t : Tree S.R X) : 𝒮.Reach t t :=
  Reach.proof_refl t

theorem Reach.trans {t t' t'' : Tree S.R X} (h : 𝒮.Reach t t') (h' : 𝒮.Reach t' t'') :
    𝒮.Reach t t'' :=
  Reach.proof_trans h h'

theorem ChStep.reach {t t' : Tree S.R X} (h : 𝒮.ChStep t t') : 𝒮.Reach t t' :=
  ChStep.proof_reach h

theorem Reach.head {t t₁ t' : Tree S.R X} (h : 𝒮.ChStep t t₁) (h' : 𝒮.Reach t₁ t') :
    𝒮.Reach t t' :=
  Reach.proof_head h h'

theorem reach_l (κ : S.R 𝒮.ch → Tree S.R X) : 𝒮.Reach (Tree.node 𝒮.ch κ) (κ 𝒮.l) :=
  proof_reach_l κ

theorem reach_r (κ : S.R 𝒮.ch → Tree S.R X) : 𝒮.Reach (Tree.node 𝒮.ch κ) (κ 𝒮.r) :=
  proof_reach_r κ

/-- No choice leads from a tree at which the scheduler does not choose. -/
theorem NoCh.reach_eq {t t' : Tree S.R X} (hn : 𝒮.NoCh t) (h : 𝒮.Reach t t') : t' = t :=
  NoCh.proof_reach_eq hn h

theorem Reach.ret_eq {x : X} {t' : Tree S.R X} (h : 𝒮.Reach (Tree.ret x) t') :
    t' = Tree.ret x :=
  Reach.proof_ret_eq h

theorem Reach.bot_eq {t' : Tree S.R X} (h : 𝒮.Reach (⊥ : Tree S.R X) t') : t' = ⊥ :=
  noCh_bot.reach_eq h

/-- A tree that has not ended, and that choices lead to, is reached from one that has not
ended. -/
theorem Reach.ne_ret {t t' : Tree S.R X} (h : 𝒮.Reach t t') (hn : ∀ x, t' ≠ Tree.ret x) :
    ∀ x, t ≠ Tree.ret x := by
  rintro x rfl
  exact hn x h.ret_eq

theorem NoCh.head {t : Tree S.R X} (h : 𝒮.NoCh t) : 𝒮.Head t t :=
  NoCh.proof_head h

theorem NoCh.head_eq {t h : Tree S.R X} (hn : 𝒮.NoCh t) (hh : 𝒮.Head t h) : h = t :=
  NoCh.proof_head_eq hn hh

theorem Head.of_reach {t t₁ h : Tree S.R X} (hr : 𝒮.Reach t t₁) (hh : 𝒮.Head t₁ h) :
    𝒮.Head t h :=
  Head.proof_of_reach hr hh

theorem head_ret (x : X) : 𝒮.Head (Tree.ret x : Tree S.R X) (Tree.ret x) :=
  proof_head_ret x

theorem Reach.head_ret {t : Tree S.R X} {x : X} (h : 𝒮.Reach t (Tree.ret x)) :
    𝒮.Head t (Tree.ret x) :=
  Reach.proof_head_ret h

theorem Reach.head_bot {t : Tree S.R X} (h : 𝒮.Reach t ⊥) : 𝒮.Head t ⊥ := ⟨h, noCh_bot⟩

/-! ## Choices and `;` -/

theorem ChStep.bind {t t' : Tree S.R X} (h : 𝒮.ChStep t t') (k : X → Tree S.R Y) :
    𝒮.ChStep (t.bind k) (t'.bind k) :=
  ChStep.proof_bind h k

theorem Reach.bind {t t' : Tree S.R X} (h : 𝒮.Reach t t') (k : X → Tree S.R Y) :
    𝒮.Reach (t.bind k) (t'.bind k) :=
  Reach.proof_bind h k

/-- A choice of `t ; k` is a choice of `t`, or `t` has ended and it is a choice of `k`. -/
theorem ChStep.of_bind {t : Tree S.R X} {k : X → Tree S.R Y} {T : Tree S.R Y}
    (h : 𝒮.ChStep (t.bind k) T) :
    (∃ t', 𝒮.ChStep t t' ∧ T = t'.bind k) ∨ ∃ x, t = Tree.ret x ∧ 𝒮.ChStep (k x) T :=
  ChStep.proof_of_bind h

/-- The trees that choices lead to from `t ; k`. -/
theorem Reach.of_bind {k : X → Tree S.R Y} {T₀ T : Tree S.R Y} (h : 𝒮.Reach T₀ T) :
    ∀ t : Tree S.R X, T₀ = t.bind k →
      (∃ t', 𝒮.Reach t t' ∧ T = t'.bind k) ∨ ∃ x, 𝒮.Reach t (Tree.ret x) ∧ 𝒮.Reach (k x) T :=
  Reach.proof_of_bind h

/-- `t ; k` at a tree at which the scheduler does not choose: so is `t`, if it has not ended. -/
theorem NoCh.of_bind {t : Tree S.R X} {k : X → Tree S.R Y} (h : 𝒮.NoCh (t.bind k)) :
    𝒮.NoCh t :=
  NoCh.proof_of_bind h

theorem NoCh.bind {t : Tree S.R X} (h : 𝒮.NoCh t) (hn : ∀ x, t ≠ Tree.ret x)
    (k : X → Tree S.R Y) : 𝒮.NoCh (t.bind k) :=
  NoCh.proof_bind h hn k

/-- The heads of `t ; k`: the heads of `k x` for a head `ret x` of `t`, and `h ; k` for another
head `h` of `t`. -/
theorem Head.of_bind {t : Tree S.R X} {k : X → Tree S.R Y} {h : Tree S.R Y}
    (hh : 𝒮.Head (t.bind k) h) :
    (∃ x, 𝒮.Head t (Tree.ret x) ∧ 𝒮.Head (k x) h) ∨
      ∃ h₀, 𝒮.Head t h₀ ∧ (∀ x, h₀ ≠ Tree.ret x) ∧ h = h₀.bind k :=
  Head.proof_of_bind hh

theorem Head.bind_ret {t : Tree S.R X} {k : X → Tree S.R Y} {x : X} {h : Tree S.R Y}
    (ht : 𝒮.Head t (Tree.ret x)) (hk : 𝒮.Head (k x) h) : 𝒮.Head (t.bind k) h :=
  Head.proof_bind_ret ht hk

theorem Head.bind {t h₀ : Tree S.R X} (ht : 𝒮.Head t h₀) (hn : ∀ x, h₀ ≠ Tree.ret x)
    (k : X → Tree S.R Y) : 𝒮.Head (t.bind k) (h₀.bind k) :=
  Head.proof_bind ht hn k

variable (𝒮)

variable {𝒮} {ρ : X → X' → Prop}

theorem LeF.mono {ρ' : X → X' → Prop} {r r' : Tree S.R X → Tree S.R X' → Prop}
    (hρ : ∀ x x', ρ x x' → ρ' x x') (hr : ∀ t t', r t t' → r' t t') {t : Tree S.R X}
    {t' : Tree S.R X'} (h : 𝒮.LeF ρ r t t') : 𝒮.LeF ρ' r' t t' :=
  LeF.proof_mono hρ hr h

/-- The heads of a tree that choices lead to from `t` are heads of `t`. -/
theorem LeF.of_reach_left {r : Tree S.R X → Tree S.R X' → Prop} {t t₀ : Tree S.R X}
    {t' : Tree S.R X'} (h : 𝒮.LeF ρ r t t') (hr : 𝒮.Reach t t₀) (hn : ∀ x, t₀ ≠ Tree.ret x) :
    𝒮.LeF ρ r t₀ t' :=
  LeF.proof_of_reach_left h hr hn

theorem Le.unfold {t : Tree S.R X} {t' : Tree S.R X'} (h : 𝒮.Le ρ t t') :
    𝒮.LeF ρ (𝒮.Le ρ) t t' :=
  Le.proof_unfold h

/-- Coinduction, up to the simulation itself and up to choices on the left. -/
theorem Le.coind (r : Tree S.R X → Tree S.R X' → Prop) {t : Tree S.R X} {t' : Tree S.R X'}
    (h : r t t')
    (hstep : ∀ t t', r t t' → 𝒮.LeF ρ (fun u u' => r u u' ∨ 𝒮.Le ρ u u' ∨
      ∃ u₀, 𝒮.Reach u₀ u ∧ (∀ x, u ≠ Tree.ret x) ∧ r u₀ u') t t') : 𝒮.Le ρ t t' :=
  Le.proof_coind r h hstep

theorem Le.ret {x : X} {x' : X'} (h : ρ x x') :
    𝒮.Le ρ (Tree.ret x : Tree S.R X) (Tree.ret x') :=
  Le.proof_ret h

theorem Le.ret_inv {x : X} {t' : Tree S.R X'} (h : 𝒮.Le ρ (Tree.ret x) t') :
    ∃ x', t' = Tree.ret x' ∧ ρ x x' :=
  Le.proof_ret_inv h

theorem Le.ret_inv_right {t : Tree S.R X} {x' : X'} (h : 𝒮.Le ρ t (Tree.ret x')) :
    ∃ x, t = Tree.ret x :=
  Le.proof_ret_inv_right h

/-- What simulates a tree that has not ended has not ended. -/
theorem Le.ne_ret {t : Tree S.R X} {t' : Tree S.R X'} (h : 𝒮.Le ρ t t')
    (hn : ∀ x, t ≠ Tree.ret x) : ∀ x', t' ≠ Tree.ret x' := by
  rintro x' rfl
  obtain ⟨x, rfl⟩ := h.ret_inv_right
  exact hn x rfl

theorem Le.bot : 𝒮.Le ρ (⊥ : Tree S.R X) (⊥ : Tree S.R X') :=
  Le.proof_bot

/-- Nodes of the same action with related subtrees. -/
theorem Le.node (a : S.Act) {κ : S.R a → Tree S.R X} {κ' : S.R a → Tree S.R X'}
    (h : ∀ b, 𝒮.Le ρ (κ b) (κ' b)) : 𝒮.Le ρ (Tree.node a κ) (Tree.node a κ') :=
  Le.proof_node a h

theorem Le.refl (t : Tree S.R X) : 𝒮.Le Eq t t :=
  Le.proof_refl t

theorem Le.of_eq {t t' : Tree S.R X} (h : t = t') : 𝒮.Le Eq t t' := h ▸ Le.refl t

theorem Le.mono {ρ' : X → X' → Prop} (hρ : ∀ x x', ρ x x' → ρ' x x') {t : Tree S.R X}
    {t' : Tree S.R X'} (h : 𝒮.Le ρ t t') : 𝒮.Le ρ' t t' :=
  ⟨𝒮.Le ρ, h, fun _ _ hu => hu.unfold.mono hρ fun _ _ h => h⟩

theorem Le.trans {σ : X' → X'' → Prop} {t : Tree S.R X} {t' : Tree S.R X'} {t'' : Tree S.R X''}
    (h : 𝒮.Le ρ t t') (h' : 𝒮.Le σ t' t'') : 𝒮.Le (fun x z => ∃ y, ρ x y ∧ σ y z) t t'' :=
  Le.proof_trans h h'

/-- `Le.trans` with a relation on results that the composite implies. -/
theorem Le.trans' {σ : X' → X'' → Prop} {τ : X → X'' → Prop} {t : Tree S.R X}
    {t' : Tree S.R X'} {t'' : Tree S.R X''} (h : 𝒮.Le ρ t t') (h' : 𝒮.Le σ t' t'')
    (hτ : ∀ x y z, ρ x y → σ y z → τ x z) : 𝒮.Le τ t t'' :=
  (h.trans h').mono fun _ _ ⟨y, hy, hz⟩ => hτ _ y _ hy hz

/-- A tree that choices lead to from `t`, and that has not ended, is simulated by what
simulates `t`. -/
theorem Le.of_reach_left {t t₀ : Tree S.R X} {t' : Tree S.R X'} (h : 𝒮.Le ρ t t')
    (hr : 𝒮.Reach t t₀) (hn : ∀ x, t₀ ≠ Tree.ret x) : 𝒮.Le ρ t₀ t' :=
  Le.proof_of_reach_left h hr hn

/-- A tree that choices lead to from `t`, and that has not ended, is simulated by `t`. -/
theorem Reach.le {t t₀ : Tree S.R X} (hr : 𝒮.Reach t t₀) (hn : ∀ x, t₀ ≠ Tree.ret x) :
    𝒮.Le Eq t₀ t := (Le.refl t).of_reach_left hr hn

/-- Choices of `t` are matched by choices of what simulates it. -/
theorem Le.reach_left {t t₀ : Tree S.R X} {t' : Tree S.R X'} (h : 𝒮.Le ρ t t')
    (hr : 𝒮.Reach t t₀) : ∃ t₀', 𝒮.Reach t' t₀' ∧ 𝒮.Le ρ t₀ t₀' :=
  Le.proof_reach_left h hr

/-- A head of `t` is matched by a head of what simulates it. -/
theorem Le.head {t h : Tree S.R X} {t' : Tree S.R X'} (hle : 𝒮.Le ρ t t') (hh : 𝒮.Head t h) :
    ∃ h', 𝒮.Head t' h' ∧ Tree.Match ρ (𝒮.Le ρ) h h' :=
  Le.proof_head hle hh

/-- `;` is monotone. -/
theorem Le.bind {σ : Y → Y' → Prop} {t : Tree S.R X} {t' : Tree S.R X'} {k : X → Tree S.R Y}
    {k' : X' → Tree S.R Y'} (h : 𝒮.Le ρ t t') (hk : ∀ x x', ρ x x' → 𝒮.Le σ (k x) (k' x')) :
    𝒮.Le σ (t.bind k) (t'.bind k') :=
  Le.proof_bind h hk

/-- A map of the results on the left. -/
theorem Le.map_left (f : X → Y) (t : Tree S.R X) :
    𝒮.Le (fun y x => y = f x) (t.bind fun x => Tree.ret (f x)) t := by
  have := (Le.refl (𝒮 := 𝒮) t).bind (σ := fun y x => y = f x)
    (k := fun x => Tree.ret (f x)) (k' := Tree.ret) fun x x' e => Le.ret (e ▸ rfl)
  rwa [Tree.bind_ret] at this

/-- A map of the results on the right. -/
theorem Le.map_right (f : X → Y) (t : Tree S.R X) :
    𝒮.Le (fun x y => y = f x) t (t.bind fun x => Tree.ret (f x)) := by
  have := (Le.refl (𝒮 := 𝒮) t).bind (σ := fun x y => y = f x)
    (k := Tree.ret) (k' := fun x => Tree.ret (f x)) fun x x' e => Le.ret (e ▸ rfl)
  rwa [Tree.bind_ret] at this

end Sched

end Machine

end SSA
