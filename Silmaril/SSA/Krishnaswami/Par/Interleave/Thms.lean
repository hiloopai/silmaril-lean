module

public import Silmaril.SSA.Krishnaswami.Par.Interleave.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Interleave

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Interleave.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u} {α : Type*}

section Side

variable {Z : Type u} (f : X → Y → Z) (k : Tree R X → Tree R Y → Tree R Z)

/-- A side of the body of a loop, followed by the loop. -/
theorem side_bind {A B : Type u} (f : X → Y → A) (k : Tree R X → Tree R Y → B)
    (φ : B → Tree R A) (c₁ : Tree R X) (c₂ : Tree R Y) :
    (side (fun x y => (Sum.inl (f x y) : A ⊕ B)) (fun t u => ret (Sum.inr (k t u))) c₁ c₂).bind
      (Sum.elim ret φ) = side f (fun t u => φ (k t u)) c₁ c₂ :=
  proof_side_bind f k φ c₁ c₂

variable {f k}

theorem side_eq_ret {c₁ : Tree R X} {c₂ : Tree R Y} {z : Z} (h : side f k c₁ c₂ = ret z) :
    ∃ x y, c₁ = ret x ∧ c₂ = ret y ∧ z = f x y :=
  proof_side_eq_ret h

theorem side_eq_bot {c₁ : Tree R X} {c₂ : Tree R Y} (h : side f k c₁ c₂ = ⊥) :
    c₁ = ⊥ ∨ c₂ = ⊥ :=
  proof_side_eq_bot h

theorem side_eq_node {c₁ : Tree R X} {c₂ : Tree R Y} {a : Act} {κ : R a → Tree R Z}
    (h : side f k c₁ c₂ = node a κ) :
    (∃ κ' : R a → Tree R X, c₁ = node a κ') ∨
      ∃ x, ∃ κ' : R a → Tree R Y, c₁ = ret x ∧ c₂ = node a κ' :=
  proof_side_eq_node h

end Side

end Tree

section Smul

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X Y Z : Type u} [MulAction (FinPerm 𝔸) X]
  [MulAction (FinPerm 𝔸) Y] [MulAction (FinPerm 𝔸) Z]

/-- A node whose action a permutation fixes. -/
theorem Tree.smul_node_fixed (π : FinPerm 𝔸) {a : S.Act} (ha : π • a = a)
    (κ : S.R a → Tree S.R X) :
    π • Tree.node a κ = Tree.node a fun r => π • κ (π⁻¹ • r : S.Ret a.kind) :=
  Tree.proof_smul_node_fixed π ha κ

/-- `side` is equivariant if its two arguments are. -/
theorem Tree.smul_side' (π : FinPerm 𝔸) {f f' : X → Y → Z}
    {k k' : Tree S.R X → Tree S.R Y → Tree S.R Z} (hf : ∀ x y, π • f x y = f' (π • x) (π • y))
    (hk : ∀ t u, π • k t u = k' (π • t) (π • u)) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    π • Tree.side f k c₁ c₂ = Tree.side f' k' (π • c₁) (π • c₂) :=
  Tree.proof_smul_side' π hf hk c₁ c₂

theorem Tree.smul_side (π : FinPerm 𝔸) {f : X → Y → Z}
    {k : Tree S.R X → Tree S.R Y → Tree S.R Z} (hf : ∀ x y, π • f x y = f (π • x) (π • y))
    (hk : ∀ t u, π • k t u = k (π • t) (π • u)) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    π • Tree.side f k c₁ c₂ = Tree.side f k (π • c₁) (π • c₂) :=
  Tree.proof_smul_side π hf hk c₁ c₂

end Smul

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

namespace Sched

variable (𝒮 : M.Sched)

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- The first tree has ended: the second runs to its end. -/
theorem inter_ret_left (x : X) (c₂ : Tree S.R Y) :
    𝒮.inter (Tree.ret x) c₂ = c₂.bind fun y => Tree.ret (x, y) :=
  proof_inter_ret_left 𝒮 x c₂

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- The second tree has ended: the first runs to its end. -/
theorem inter_ret_right (c₁ : Tree S.R X) (y : Y) :
    𝒮.inter c₁ (Tree.ret y) = c₁.bind fun x => Tree.ret (x, y) :=
  proof_inter_ret_right 𝒮 c₁ y

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
open Classical in
/-- The unfolding of an interleaving of two trees that have not ended. -/
theorem inter_eq {c₁ : Tree S.R X} {c₂ : Tree S.R Y} (h₁ : ∀ x, c₁ ≠ Tree.ret x)
    (h₂ : ∀ y, c₂ ≠ Tree.ret y) :
    𝒮.inter c₁ c₂ = Tree.node 𝒮.ch fun b =>
      if b = 𝒮.l then 𝒮.interL c₁ c₂ else 𝒮.interR c₁ c₂ :=
  proof_inter_eq 𝒮 h₁ h₂

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem interL_ret (x : X) (c₂ : Tree S.R Y) :
    𝒮.interL (Tree.ret x) c₂ = c₂.bind fun y => Tree.ret (x, y) :=
  proof_interL_ret 𝒮 x c₂

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem interL_node (a : S.Act) (κ : S.R a → Tree S.R X) (c₂ : Tree S.R Y) :
    𝒮.interL (Tree.node a κ) c₂ = Tree.node a fun b => 𝒮.inter (κ b) c₂ :=
  proof_interL_node 𝒮 a κ c₂

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem interR_ret (c₁ : Tree S.R X) (y : Y) :
    𝒮.interR c₁ (Tree.ret y) = c₁.bind fun x => Tree.ret (x, y) :=
  proof_interR_ret 𝒮 c₁ y

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem interR_node (c₁ : Tree S.R X) (a : S.Act) (κ : S.R a → Tree S.R Y) :
    𝒮.interR c₁ (Tree.node a κ) = Tree.node a fun b => 𝒮.inter c₁ (κ b) :=
  proof_interR_node 𝒮 c₁ a κ

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- An interleaving whose first tree has ended is its first branch. -/
theorem inter_eq_interL (x : X) (c₂ : Tree S.R Y) :
    𝒮.inter (Tree.ret x) c₂ = 𝒮.interL (Tree.ret x) c₂ :=
  proof_inter_eq_interL 𝒮 x c₂

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- An interleaving whose second tree has ended is its second branch. -/
theorem inter_eq_interR (c₁ : Tree S.R X) (y : Y) :
    𝒮.inter c₁ (Tree.ret y) = 𝒮.interR c₁ (Tree.ret y) :=
  proof_inter_eq_interR 𝒮 c₁ y

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
open Classical in
/-- The three shapes of an interleaving. -/
theorem inter_cases (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    (∃ x, c₁ = Tree.ret x) ∨ (∃ y, c₂ = Tree.ret y) ∨
      ((∀ x, c₁ ≠ Tree.ret x) ∧ (∀ y, c₂ ≠ Tree.ret y) ∧
        𝒮.inter c₁ c₂ = Tree.node 𝒮.ch fun b =>
          if b = 𝒮.l then 𝒮.interL c₁ c₂ else 𝒮.interR c₁ c₂) :=
  proof_inter_cases 𝒮 c₁ c₂

/-! ## Supports -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] in
/-- A permutation of a tree that has not ended has not ended. -/
theorem _root_.SSA.Tree.smul_ne_ret (π : FinPerm 𝔸) {t : Tree S.R X} (h : ∀ x, t ≠ Tree.ret x)
    (x : X) : π • t ≠ Tree.ret x :=
  _root_.SSA.Tree.proof_smul_ne_ret π h x

open Classical in
theorem smul_choose (π : FinPerm 𝔸) (p : Tree S.R X × Tree S.R Y) :
    π • 𝒮.choose p = 𝒮.choose (π • p) :=
  proof_smul_choose 𝒮 π p

theorem smul_body (π : FinPerm 𝔸) (p : Tree S.R X × Tree S.R Y) :
    π • 𝒮.body p = 𝒮.body (π • p) :=
  proof_smul_body 𝒮 π p

/-- An interleaving is equivariant. -/
theorem smul_inter (π : FinPerm 𝔸) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    π • 𝒮.inter c₁ c₂ = 𝒮.inter (π • c₁) (π • c₂) :=
  proof_smul_inter 𝒮 π c₁ c₂

theorem smul_interL (π : FinPerm 𝔸) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    π • 𝒮.interL c₁ c₂ = 𝒮.interL (π • c₁) (π • c₂) :=
  proof_smul_interL 𝒮 π c₁ c₂

theorem smul_interR (π : FinPerm 𝔸) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    π • 𝒮.interR c₁ c₂ = 𝒮.interR (π • c₁) (π • c₂) :=
  proof_smul_interR 𝒮 π c₁ c₂

end Sched

namespace Known

variable {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w : W}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem sup_mono {Z : Type u} [MulAction (FinPerm 𝔸) Z] {t : Tree S.R Z} {D D' : Finset 𝔸}
    (h : Supports (↑D : Set 𝔸) t) (hD : D ⊆ D') : Supports (↑D' : Set 𝔸) t :=
  proof_sup_mono h hD

theorem left (g : Known D c₁ c₂ w) (hI : M.NoInvent) {B : Finset 𝔸} {c₁' : Tree S.R X} {w' : W}
    (hs : M.Step c₁ w B c₁' w') : Known (D ∪ B) c₁' c₂ w' :=
  proof_left g hI hs

theorem right (g : Known D c₁ c₂ w) (hI : M.NoInvent) {B : Finset 𝔸} {c₂' : Tree S.R Y} {w' : W}
    (hs : M.Step c₂ w B c₂' w') : Known (D ∪ B) c₁ c₂' w' :=
  proof_right g hI hs

theorem inter (g : Known D c₁ c₂ w) (𝒮 : M.Sched) : Supports (↑D : Set 𝔸) (𝒮.inter c₁ c₂) :=
  proof_inter g 𝒮

theorem interL (g : Known D c₁ c₂ w) (𝒮 : M.Sched) : Supports (↑D : Set 𝔸) (𝒮.interL c₁ c₂) :=
  proof_interL g 𝒮

theorem interR (g : Known D c₁ c₂ w) (𝒮 : M.Sched) : Supports (↑D : Set 𝔸) (𝒮.interR c₁ c₂) :=
  proof_interR g 𝒮

end Known

namespace Sched

variable (𝒮 : M.Sched) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w : W}

/-! ## Steps -/

/-- The scheduler chooses the first tree. -/
theorem step_left (h₁ : ∀ x, c₁ ≠ Tree.ret x) (h₂ : ∀ y, c₂ ≠ Tree.ret y)
    (hs : Supports (↑D : Set 𝔸) (𝒮.inter c₁ c₂)) (w : W) :
    M.Step (𝒮.inter c₁ c₂) w ∅ (𝒮.interL c₁ c₂) w :=
  proof_step_left 𝒮 h₁ h₂ hs w

/-- The scheduler chooses the second tree. -/
theorem step_right (h₁ : ∀ x, c₁ ≠ Tree.ret x) (h₂ : ∀ y, c₂ ≠ Tree.ret y)
    (hs : Supports (↑D : Set 𝔸) (𝒮.inter c₁ c₂)) (w : W) :
    M.Step (𝒮.inter c₁ c₂) w ∅ (𝒮.interR c₁ c₂) w :=
  proof_step_right 𝒮 h₁ h₂ hs w

/-- A step of an interleaving of two trees that have not ended is a choice of the
scheduler. -/
theorem step_inv (h₁ : ∀ x, c₁ ≠ Tree.ret x) (h₂ : ∀ y, c₂ ≠ Tree.ret y) {B : Finset 𝔸}
    {t : Tree S.R (X × Y)} {w' : W} (h : M.Step (𝒮.inter c₁ c₂) w B t w') :
    B = ∅ ∧ w' = w ∧ (t = 𝒮.interL c₁ c₂ ∨ t = 𝒮.interR c₁ c₂) :=
  proof_step_inv 𝒮 h₁ h₂ h

/-- A step of the first tree, after the scheduler chose it. -/
theorem step_interL {B : Finset 𝔸} {c₁' : Tree S.R X} {w' : W} (hs : M.Step c₁ w B c₁' w')
    (hsup : Supports (↑D : Set 𝔸) (𝒮.interL c₁ c₂)) (hBD : Disjoint B D) :
    M.Step (𝒮.interL c₁ c₂) w B (𝒮.inter c₁' c₂) w' :=
  proof_step_interL 𝒮 hs hsup hBD

/-- A step of the second tree, after the scheduler chose it. -/
theorem step_interR {B : Finset 𝔸} {c₂' : Tree S.R Y} {w' : W} (hs : M.Step c₂ w B c₂' w')
    (hsup : Supports (↑D : Set 𝔸) (𝒮.interR c₁ c₂)) (hBD : Disjoint B D) :
    M.Step (𝒮.interR c₁ c₂) w B (𝒮.inter c₁ c₂') w' :=
  proof_step_interR 𝒮 hs hsup hBD

/-- A step after the scheduler chose the first tree: a step of the first tree, or, if it
has ended, a step of the second. -/
theorem step_interL_inv (h₁ : Supports (↑D : Set 𝔸) c₁) (h₂ : Supports (↑D : Set 𝔸) c₂)
    {B : Finset 𝔸} (hBD : Disjoint B D) {t : Tree S.R (X × Y)} {w' : W}
    (h : M.Step (𝒮.interL c₁ c₂) w B t w') :
    (∃ c₁', M.Step c₁ w B c₁' w' ∧ t = 𝒮.inter c₁' c₂) ∨
      ∃ x c₂', c₁ = Tree.ret x ∧ M.Step c₂ w B c₂' w' ∧ t = 𝒮.interL (Tree.ret x) c₂' :=
  proof_step_interL_inv 𝒮 h₁ h₂ hBD h

/-- A step after the scheduler chose the second tree. -/
theorem step_interR_inv (h₁ : Supports (↑D : Set 𝔸) c₁) (h₂ : Supports (↑D : Set 𝔸) c₂)
    {B : Finset 𝔸} (hBD : Disjoint B D) {t : Tree S.R (X × Y)} {w' : W}
    (h : M.Step (𝒮.interR c₁ c₂) w B t w') :
    (∃ c₂', M.Step c₂ w B c₂' w' ∧ t = 𝒮.inter c₁ c₂') ∨
      ∃ y c₁', c₂ = Tree.ret y ∧ M.Step c₁ w B c₁' w' ∧ t = 𝒮.interR c₁' (Tree.ret y) :=
  proof_step_interR_inv 𝒮 h₁ h₂ hBD h

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- The trees of a run of an interleaving: an interleaving of two trees that have not ended,
or one of its branches. -/
theorem form_norm (𝒮 : M.Sched) {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {t : Tree S.R (X × Y)}
    (h : t = 𝒮.inter c₁ c₂ ∨ t = 𝒮.interL c₁ c₂ ∨ t = 𝒮.interR c₁ c₂) :
    (t = 𝒮.inter c₁ c₂ ∧ (∀ x, c₁ ≠ Tree.ret x) ∧ ∀ y, c₂ ≠ Tree.ret y) ∨
      t = 𝒮.interL c₁ c₂ ∨ t = 𝒮.interR c₁ c₂ :=
  proof_form_norm 𝒮 h

omit [Infinite 𝔸] in
theorem funSupports_pair_left {y : Y} (h : Supports (↑D : Set 𝔸) (Tree.ret y : Tree S.R Y)) :
    FunSupports (↑D : Set 𝔸) fun x : X => (Tree.ret (x, y) : Tree S.R (X × Y)) :=
  proof_funSupports_pair_left h

omit [Infinite 𝔸] in
theorem funSupports_pair_right {x : X} (h : Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X)) :
    FunSupports (↑D : Set 𝔸) fun y : Y => (Tree.ret (x, y) : Tree S.R (X × Y)) :=
  proof_funSupports_pair_right h

/-- A step of the first tree beside a tree that has ended. -/
theorem step_ret_right {y : Y} (g : Known D c₁ (Tree.ret y : Tree S.R Y) w) {B : Finset 𝔸}
    {c₁' : Tree S.R X} {w' : W} (hs : M.Step c₁ w B c₁' w') (hd : Disjoint B D) :
    M.Step (𝒮.inter c₁ (Tree.ret y)) w B (𝒮.inter c₁' (Tree.ret y)) w' :=
  proof_step_ret_right 𝒮 g hs hd

/-- A step of the second tree beside a tree that has ended. -/
theorem step_ret_left {x : X} (g : Known D (Tree.ret x : Tree S.R X) c₂ w) {B : Finset 𝔸}
    {c₂' : Tree S.R Y} {w' : W} (hs : M.Step c₂ w B c₂' w') (hd : Disjoint B D) :
    M.Step (𝒮.inter (Tree.ret x) c₂) w B (𝒮.inter (Tree.ret x) c₂') w' :=
  proof_step_ret_left 𝒮 g hs hd

/-! ## Runs that exit -/

/-- A run of an interleaving that exits is a run of the pool. -/
theorem pExits_of_exitsD (hI : M.NoInvent) {D : Finset 𝔸} {t : Tree S.R (X × Y)} {w w' : W}
    {B : Finset 𝔸} {z : X × Y} (h : M.ExitsD D t w B z w') :
    ∀ (c₁ : Tree S.R X) (c₂ : Tree S.R Y), Known D c₁ c₂ w →
      (t = 𝒮.inter c₁ c₂ ∨ t = 𝒮.interL c₁ c₂ ∨ t = 𝒮.interR c₁ c₂) →
      M.PExits D c₁ c₂ w B z.1 z.2 w' :=
  proof_pExits_of_exitsD 𝒮 hI h

/-- A run of the pool that exits is a run of the interleaving. -/
theorem exitsD_of_pExits (hI : M.NoInvent) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {w w' : W} {B : Finset 𝔸} {x : X} {y : Y} (h : M.PExits D c₁ c₂ w B x y w') :
    Known D c₁ c₂ w → M.ExitsD D (𝒮.inter c₁ c₂) w B (x, y) w' :=
  proof_exitsD_of_pExits 𝒮 hI h

/-- The runs of an interleaving that exit are those of the pool. -/
theorem exitsD_inter_iff (hI : M.NoInvent) (g : Known D c₁ c₂ w) {B : Finset 𝔸} {x : X} {y : Y}
    {w' : W} : M.ExitsD D (𝒮.inter c₁ c₂) w B (x, y) w' ↔ M.PExits D c₁ c₂ w B x y w' :=
  ⟨fun h => 𝒮.pExits_of_exitsD hI h c₁ c₂ g (Or.inl rfl), fun h => 𝒮.exitsD_of_pExits hI h g⟩

/-- An interleaving and the pool have the same outcomes. -/
theorem exitsTo_inter_iff (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c₁ c₂ w)
    (o : Res 𝔸 ((X × Y) × W)) : M.ExitsTo (𝒮.inter c₁ c₂) w o ↔ M.PExitsTo D c₁ c₂ w o :=
  proof_exitsTo_inter_iff 𝒮 hE hI g o

/-! ## Runs that diverge -/

/-- A pool that diverges: the interleaving does. -/
theorem divD_of_pDiv (hI : M.NoInvent) (h : M.PDiv D c₁ c₂ w) (g : Known D c₁ c₂ w) :
    M.DivD D (𝒮.inter c₁ c₂) w :=
  proof_divD_of_pDiv 𝒮 hI h g

/-- An interleaving that diverges: the pool does. -/
theorem pDiv_of_divD (hI : M.NoInvent) (h : M.DivD D (𝒮.inter c₁ c₂) w) (g : Known D c₁ c₂ w) :
    M.PDiv D c₁ c₂ w :=
  proof_pDiv_of_divD 𝒮 hI h g

/-- An interleaving diverges exactly when the pool does. -/
theorem divD_inter_iff (hI : M.NoInvent) (g : Known D c₁ c₂ w) :
    M.DivD D (𝒮.inter c₁ c₂) w ↔ M.PDiv D c₁ c₂ w :=
  ⟨fun h => 𝒮.pDiv_of_divD hI h g, fun h => 𝒮.divD_of_pDiv hI h g⟩

/-! ## Faults -/

/-- A configuration that an interleaving reaches is one of a configuration that the pool
reaches. -/
theorem pReaches_of_reachesAv (hI : M.NoInvent) {D : Finset 𝔸} {t t' : Tree S.R (X × Y)}
    {w w' : W} (h : M.ReachesAv D t w t' w') :
    ∀ (c₁ : Tree S.R X) (c₂ : Tree S.R Y), Known D c₁ c₂ w →
      (t = 𝒮.inter c₁ c₂ ∨ t = 𝒮.interL c₁ c₂ ∨ t = 𝒮.interR c₁ c₂) →
      ∃ e₁ e₂, M.PReaches D c₁ c₂ w e₁ e₂ w' ∧
        (t' = 𝒮.inter e₁ e₂ ∨ t' = 𝒮.interL e₁ e₂ ∨ t' = 𝒮.interR e₁ e₂) :=
  proof_pReaches_of_reachesAv 𝒮 hI h

/-- An interleaving reaches no node with `P`, if no thread of the pool does and the choice
has not `P`. -/
theorem not_halts_inter (hE : M.Equivariant) (hI : M.NoInvent) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) (hch : ∀ w, ¬ P 𝒮.ch w)
    (g : Known D c₁ c₂ w)
    (hsafe : ∀ e₁ e₂ w', M.PReaches D c₁ c₂ w e₁ e₂ w' →
      (∀ a κ, e₁ = Tree.node a κ → ¬ P a w') ∧ (∀ a κ, e₂ = Tree.node a κ → ¬ P a w')) :
    ¬ M.Halts P (𝒮.inter c₁ c₂) w :=
  proof_not_halts_inter 𝒮 hE hI hP hch g hsafe

/-- An interleaving does not fault, if no thread of the pool does. -/
theorem not_faults_inter (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c₁ c₂ w)
    (hsafe : ∀ e₁ e₂ w', M.PReaches D c₁ c₂ w e₁ e₂ w' →
      (∀ a κ, e₁ = Tree.node a κ → M.step a w' ≠ none) ∧
      (∀ a κ, e₂ = Tree.node a κ → M.step a w' ≠ none)) :
    ¬ M.Faults (𝒮.inter c₁ c₂) w :=
  fun hf => 𝒮.not_halts_inter hE hI (P := fun a w => M.step a w = none)
    (fun π a w h => hE.fault π a w h)
    (fun w h => by rw [𝒮.step_eq] at h; cases h) g hsafe ((faults_iff_halts M _ _).1 hf)

/-- An interleaving is not blocked, if no thread of the pool is. -/
theorem not_blocked_inter (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c₁ c₂ w)
    (hsafe : ∀ e₁ e₂ w', M.PReaches D c₁ c₂ w e₁ e₂ w' →
      (∀ a κ, e₁ = Tree.node a κ → M.step a w' ≠ some ∅) ∧
      (∀ a κ, e₂ = Tree.node a κ → M.step a w' ≠ some ∅)) :
    ¬ M.Blocked (𝒮.inter c₁ c₂) w :=
  proof_not_blocked_inter 𝒮 hE hI g hsafe

end Sched

omit [Infinite 𝔸] in
theorem supports_parPost {s₁ s₂ : Set 𝔸} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hQ₁ : Supports s₁ Q₁) (hQ₂ : Supports s₂ Q₂) : Supports (s₁ ∪ s₂) (parPost 𝔸 Q₁ Q₂) :=
  proof_supports_parPost hQ₁ hQ₂

end Machine

end SSA
