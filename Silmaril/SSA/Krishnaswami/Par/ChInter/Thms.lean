module

public import Silmaril.SSA.Krishnaswami.Par.ChInter.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.ChInter

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChInter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' Z Z' : Type u}

namespace Sched

variable {𝒮 : M.Sched}

theorem inter_eq_ret {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {p : X × Y}
    (h : 𝒮.inter c₁ c₂ = Tree.ret p) : c₁ = Tree.ret p.1 ∧ c₂ = Tree.ret p.2 :=
  proof_inter_eq_ret h

theorem inter_ret_ret (x : X) (y : Y) :
    𝒮.inter (Tree.ret x : Tree S.R X) (Tree.ret y : Tree S.R Y) = Tree.ret (x, y) :=
  proof_inter_ret_ret x y

theorem interL_ne_ret {c₁ : Tree S.R X} (h₁ : ∀ x, c₁ ≠ Tree.ret x) (c₂ : Tree S.R Y)
    (p : X × Y) : 𝒮.interL c₁ c₂ ≠ Tree.ret p :=
  proof_interL_ne_ret h₁ c₂ p

theorem interR_ne_ret (c₁ : Tree S.R X) {c₂ : Tree S.R Y} (h₂ : ∀ y, c₂ ≠ Tree.ret y)
    (p : X × Y) : 𝒮.interR c₁ c₂ ≠ Tree.ret p :=
  proof_interR_ne_ret c₁ h₂ p

theorem interL_bot (c₂ : Tree S.R Y) : 𝒮.interL (⊥ : Tree S.R X) c₂ = ⊥ :=
  proof_interL_bot c₂

theorem interR_bot (c₁ : Tree S.R X) : 𝒮.interR c₁ (⊥ : Tree S.R Y) = ⊥ :=
  proof_interR_bot c₁

/-- One choice from a tree of an interleaving. -/
theorem ChStep.of_inter {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {T T' : Tree S.R (X × Y)}
    (hf : 𝒮.IForm c₁ c₂ T) (hs : 𝒮.ChStep T T') :
    ∃ d₁ d₂, 𝒮.Reach c₁ d₁ ∧ 𝒮.Reach c₂ d₂ ∧ 𝒮.IForm d₁ d₂ T' :=
  ChStep.proof_of_inter hf hs

/-- The trees that choices lead to from a tree of an interleaving. -/
theorem Reach.of_iform {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {T T' : Tree S.R (X × Y)}
    (hr : 𝒮.Reach T T') (hf : 𝒮.IForm c₁ c₂ T) :
    ∃ d₁ d₂, 𝒮.Reach c₁ d₁ ∧ 𝒮.Reach c₂ d₂ ∧ 𝒮.IForm d₁ d₂ T' :=
  Reach.proof_of_iform hr hf

/-- The trees that choices lead to from `c₁ ∥ c₂`. -/
theorem Reach.of_inter {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {T' : Tree S.R (X × Y)}
    (hr : 𝒮.Reach (𝒮.inter c₁ c₂) T') :
    ∃ d₁ d₂, 𝒮.Reach c₁ d₁ ∧ 𝒮.Reach c₂ d₂ ∧ 𝒮.IForm d₁ d₂ T' :=
  Reach.proof_of_inter hr

theorem ChStep.inter_left {c₁ c₁' : Tree S.R X} (hs : 𝒮.ChStep c₁ c₁') (c₂ : Tree S.R Y) :
    𝒮.Reach (𝒮.inter c₁ c₂) (𝒮.inter c₁' c₂) :=
  ChStep.proof_inter_left hs c₂

theorem ChStep.inter_right (c₁ : Tree S.R X) {c₂ c₂' : Tree S.R Y} (hs : 𝒮.ChStep c₂ c₂') :
    𝒮.Reach (𝒮.inter c₁ c₂) (𝒮.inter c₁ c₂') :=
  ChStep.proof_inter_right c₁ hs

/-- Choices of the two trees are choices of their interleaving. -/
theorem Reach.inter {c₁ d₁ : Tree S.R X} {c₂ d₂ : Tree S.R Y} (h₁ : 𝒮.Reach c₁ d₁)
    (h₂ : 𝒮.Reach c₂ d₂) : 𝒮.Reach (𝒮.inter c₁ c₂) (𝒮.inter d₁ d₂) :=
  Reach.proof_inter h₁ h₂

theorem reach_interL {c₁ : Tree S.R X} {c₂ : Tree S.R Y} (h₁ : ∀ x, c₁ ≠ Tree.ret x)
    (h₂ : ∀ y, c₂ ≠ Tree.ret y) : 𝒮.Reach (𝒮.inter c₁ c₂) (𝒮.interL c₁ c₂) :=
  proof_reach_interL h₁ h₂

theorem reach_interR {c₁ : Tree S.R X} {c₂ : Tree S.R Y} (h₁ : ∀ x, c₁ ≠ Tree.ret x)
    (h₂ : ∀ y, c₂ ≠ Tree.ret y) : 𝒮.Reach (𝒮.inter c₁ c₂) (𝒮.interR c₁ c₂) :=
  proof_reach_interR h₁ h₂

/-- Choices lead from `d₁ ∥ d₂` to each tree of its form. -/
theorem IForm.reach {d₁ : Tree S.R X} {d₂ : Tree S.R Y} {T : Tree S.R (X × Y)}
    (hf : 𝒮.IForm d₁ d₂ T) : 𝒮.Reach (𝒮.inter d₁ d₂) T :=
  IForm.proof_reach hf

theorem NoCh.act_ne {a : S.Act} {κ : S.R a → Tree S.R X} (h : 𝒮.NoCh (Tree.node a κ)) :
    a ≠ 𝒮.ch :=
  NoCh.proof_act_ne h

/-! ## The heads of an interleaving -/

/-- An action of a head of the first tree. -/
theorem head_inter_left {c₁ : Tree S.R X} {c₂ d₂ : Tree S.R Y} {a : S.Act}
    {κ : S.R a → Tree S.R X} (h₁ : 𝒮.Head c₁ (Tree.node a κ)) (h₂ : 𝒮.Reach c₂ d₂) :
    𝒮.Head (𝒮.inter c₁ c₂) (Tree.node a fun b => 𝒮.inter (κ b) d₂) :=
  proof_head_inter_left h₁ h₂

/-- An action of a head of the second tree. -/
theorem head_inter_right {c₁ d₁ : Tree S.R X} {c₂ : Tree S.R Y} {a : S.Act}
    {κ : S.R a → Tree S.R Y} (h₁ : 𝒮.Reach c₁ d₁) (h₂ : 𝒮.Head c₂ (Tree.node a κ)) :
    𝒮.Head (𝒮.inter c₁ c₂) (Tree.node a fun b => 𝒮.inter d₁ (κ b)) :=
  proof_head_inter_right h₁ h₂

theorem head_inter_bot_left {c₁ : Tree S.R X} (h₁ : 𝒮.Reach c₁ ⊥) (c₂ : Tree S.R Y) :
    𝒮.Head (𝒮.inter c₁ c₂) ⊥ :=
  proof_head_inter_bot_left h₁ c₂

theorem head_inter_bot_right (c₁ : Tree S.R X) {c₂ : Tree S.R Y} (h₂ : 𝒮.Reach c₂ ⊥) :
    𝒮.Head (𝒮.inter c₁ c₂) ⊥ :=
  proof_head_inter_bot_right c₁ h₂

theorem head_inter_ret {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {x : X} {y : Y}
    (h₁ : 𝒮.Reach c₁ (Tree.ret x)) (h₂ : 𝒮.Reach c₂ (Tree.ret y)) :
    𝒮.Head (𝒮.inter c₁ c₂) (Tree.ret (x, y)) :=
  proof_head_inter_ret h₁ h₂

/-- The heads of `c₁ ∥ c₂`. -/
theorem Head.of_inter {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {h : Tree S.R (X × Y)}
    (hh : 𝒮.Head (𝒮.inter c₁ c₂) h) :
    (∃ (a : S.Act) (κ : S.R a → Tree S.R X) (d₂ : Tree S.R Y), 𝒮.Head c₁ (Tree.node a κ) ∧
        𝒮.Reach c₂ d₂ ∧ h = Tree.node a fun b => 𝒮.inter (κ b) d₂) ∨
      (∃ (a : S.Act) (κ : S.R a → Tree S.R Y) (d₁ : Tree S.R X), 𝒮.Reach c₁ d₁ ∧
        𝒮.Head c₂ (Tree.node a κ) ∧ h = Tree.node a fun b => 𝒮.inter d₁ (κ b)) ∨
      (h = ⊥ ∧ (𝒮.Reach c₁ ⊥ ∨ 𝒮.Reach c₂ ⊥)) ∨
      ∃ x y, 𝒮.Reach c₁ (Tree.ret x) ∧ 𝒮.Reach c₂ (Tree.ret y) ∧ h = Tree.ret (x, y) :=
  Head.proof_of_inter hh

/-! ## `∥` is monotone -/

/-- `∥` is monotone. -/
theorem Le.inter {ρ₁ : X → X' → Prop} {ρ₂ : Y → Y' → Prop} {c₁ : Tree S.R X}
    {c₁' : Tree S.R X'} {c₂ : Tree S.R Y} {c₂' : Tree S.R Y'} (h₁ : 𝒮.Le ρ₁ c₁ c₁')
    (h₂ : 𝒮.Le ρ₂ c₂ c₂') :
    𝒮.Le (fun p p' => ρ₁ p.1 p'.1 ∧ ρ₂ p.2 p'.2) (𝒮.inter c₁ c₂) (𝒮.inter c₁' c₂') :=
  Le.proof_inter h₁ h₂

/-! ## Commutativity and associativity -/

/-- `∥` is commutative, up to the choices of the scheduler. -/
theorem inter_comm_le (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    𝒮.Le (fun p q => q = (p.2, p.1)) (𝒮.inter c₁ c₂) (𝒮.inter c₂ c₁) :=
  proof_inter_comm_le c₁ c₂

/-- `(c₁ ∥ c₂) ∥ c₃` is simulated by `c₁ ∥ (c₂ ∥ c₃)`. -/
theorem inter_assoc_le (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (c₃ : Tree S.R Z) :
    𝒮.Le (fun p q => q = (p.1.1, (p.1.2, p.2))) (𝒮.inter (𝒮.inter c₁ c₂) c₃)
      (𝒮.inter c₁ (𝒮.inter c₂ c₃)) :=
  proof_inter_assoc_le c₁ c₂ c₃

/-- `c₁ ∥ (c₂ ∥ c₃)` is simulated by `(c₁ ∥ c₂) ∥ c₃`.  From `inter_assoc_le`, since `∥` is commutative and
monotone. -/
theorem inter_assoc_ge (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (c₃ : Tree S.R Z) :
    𝒮.Le (fun q p => q = (p.1.1, (p.1.2, p.2))) (𝒮.inter c₁ (𝒮.inter c₂ c₃))
      (𝒮.inter (𝒮.inter c₁ c₂) c₃) :=
  proof_inter_assoc_ge c₁ c₂ c₃

end Sched

end Machine

end SSA
