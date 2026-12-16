module

public import Silmaril.SSA.PoolBisim.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms

/-!
# Auxiliary runs with continuation edits, reserved names and a progress budget

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7, P8 and G4.
-/

@[expose] public section

universe u
namespace SSA.PoolBisim.Proofs
open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- Only other threads need this to move a step across a change of frame. -/
def BaseOK (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) : Prop :=
  ∀ k (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X) p,
    σ.pool.val t = some (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ, p) →
    M.step ⟨k, v⟩ p.1 ≠ none

/-- Safety without restricting the return value or the stop part. -/
abbrev SafeAt (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  M.SafeD sem (fun _ => Set.univ) (fun _ => Set.univ) D c p

/-- `Replaces M sem p d c` matches observations of `c` by observations of `d`.
An auxiliary run may temporarily edit `d` back to `c` to replay the original
suffix. Removing that edit uses the forward simulation from `c` to `d`. -/
def Replaces (p : Part 𝔸 W Fml) (d c : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  (∃ G, M.TRef sem (fun _ => Set.univ) (fun _ => Set.univ) G c d p) ∨
    ((LocalEnabled M ∨ ∃ G, SafeAt M sem G c p ∧ SafeAt M sem G d p) ∧ M.Bisim c d)

/-- One edit at a thread node, before a step allocating B. -/
def Edit (p : Part 𝔸 W Fml) (B : Finset 𝔸) (c d : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
    (κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X) (G : Finset 𝔸),
    c = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ ∧
    d = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ' ∧ Disjoint B G ∧
    (LocksPrecise sem p → ∀ r m G' p', Gives sem G p k v r m G' p' → Replaces M sem p' (κ r) (κ' r))

def Swap (σ τ : Cfg 𝔸 S W Fml X) : Prop :=
  ∃ t c d p, σ.pool.val t = some (c, p) ∧ Replaces M sem p c d ∧ τ = σ.setThr t d p

variable (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (K : Finset 𝔸)

/-- A finite set of reserved names can be increased before the next step. -/
def Fresh (σ : Cfg 𝔸 S W Fml X) (q : E.Q) (B : Finset 𝔸) : Prop :=
  ∃ D, K ⊆ D ∧ Known E D σ q ∧ Disjoint B D

/-- An edit uses only reserved names, local names and newly made names. -/
def Bound (A : Finset 𝔸) (c d : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ∀ D : Finset 𝔸, K ⊆ D → Supports (↑D : Set 𝔸) c → supp p ⊆ D → Supports (↑(D ∪ A) : Set 𝔸) d

/-- The budget counts thread actions until the next mark or halt. -/
inductive Turn : Cfg 𝔸 S W Fml X → E.Q → Nat → 𝔸 → Finset 𝔸 → Cfg 𝔸 S W Fml X → Nat → Prop
  | base {σ τ q n t B N} : ¬ σ.AtEnd t → BaseOK M σ t → Step M sem σ (E.part q) t B N τ →
      Turn σ q n t B τ n
  | head {σ τ q n m t c d p B A N} :
      σ.pool.val t = some (c, p) → σ.AtEnd t → (F q ∨ m < n) →
      Relation.ReflTransGen (Edit M sem p B) c d → Bound K A c d p →
      Step M sem (σ.setThr t d p) (E.part q) t B N τ →
      Turn σ q n t (B ∪ A) τ m

abbrev Pos (S : ActSig.{u}) (E : Pool.Env 𝔸 W Fml X) := Cfg 𝔸 S W Fml X × E.Q × Nat

/-- Budgeted auxiliary runs. A thread action may change its continuations by
    finitely many edits. Machine steps are always genuine. -/
def game : Sys (Pos S E) where
  step x y := ∃ t A, Fits sem x.1 (E.part x.2.1) ∧ Fresh E K x.1 x.2.1 A ∧
    Turn M sem E F K x.1 x.2.1 x.2.2 t A y.1 y.2.2 ∧ y.2.1 = x.2.1
  move x a y := ∃ B N l, Fits sem x.1 (E.part x.2.1) ∧ Fresh E K x.1 x.2.1 B ∧
    E.move x.2.1 B N l a y.2.1 ∧ Move sem x.1 (E.part x.2.1) l y.1 (E.part y.2.1) ∧
    Fits sem y.1 (E.part y.2.1) ∧ (a = true ∨ y.2.2 = x.2.2)
  bot x := x.1.AtBot

def Wins (x : Pos S E) : Prop :=
  (game M sem E F K).Inf x ∨
    ∃ y, (game M sem E F K).Reach x y ∧ F y.2.1 ∧ (game M sem E F K).Div y

/-- Parameters fixed for every stage of normalization. -/
structure Laws : Prop where
  world : NomSepAlg.W1 𝔸 W
  pers : ∀ a, M.PersAct a
  equiv : M.Equivariant
  invent : M.NoInvent
  formula : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  env : E.Named K
  halt : ∀ π : FinPerm 𝔸, (∀ a ∈ K, π a = a) → ∀ q, F q → F (π • q)
  stuck : ∀ q B N l a q', F q → ¬ E.move q B N l a q'

abbrev RPos (S : ActSig.{u}) (E : Pool.Env 𝔸 W Fml X) := Finset 𝔸 × Pos S E

def rigid : Sys (RPos S E) where
  step x y := ∃ t A, Fits sem x.2.1 (E.part x.2.2.1) ∧ Disjoint A x.1 ∧
    Turn M sem E F K x.2.1 x.2.2.1 x.2.2.2 t A y.2.1 y.2.2.2 ∧
    y.2.2.1 = x.2.2.1 ∧ y.1 = x.1 ∪ A
  move x a y := ∃ B N l, Fits sem x.2.1 (E.part x.2.2.1) ∧ Disjoint B x.1 ∧
    E.move x.2.2.1 B N l a y.2.2.1 ∧ Move sem x.2.1 (E.part x.2.2.1) l y.2.1 (E.part y.2.2.1) ∧
    Fits sem y.2.1 (E.part y.2.2.1) ∧ (a = true ∨ y.2.2.2 = x.2.2.2) ∧ y.1 = x.1 ∪ B
  bot x := x.2.1.AtBot

def RWins (x : RPos S E) : Prop :=
  (rigid M sem E F K).Inf x ∨
    ∃ y, (rigid M sem E F K).Reach x y ∧ F y.2.2.1 ∧ (rigid M sem E F K).Div y

def RKnown (x : RPos S E) : Prop := K ⊆ x.1 ∧ Known E x.1 x.2.1 x.2.2.1

/-- Allow extra reserved names when a new segment starts. -/
def Possible (x : Pos S E) : Prop := ∃ G, K ⊆ G ∧ Wins M sem E F G x

def Finish (Z : Cfg 𝔸 S W Fml X → E.Q → Prop) (x : Pos S E) : Prop :=
  ∃ G y, K ⊆ G ∧ (game M sem E (fun _ => False) G).Reach x y ∧ Z y.1 y.2.1

variable {M sem E F K}

theorem LocalEnabled.baseOK {σ τ : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N D : Finset 𝔸}
    {g : Part 𝔸 W Fml} (h : LocalEnabled M) (hs : Step M sem σ g t B N τ)
    (hk : Supports (↑D : Set 𝔸) σ) (hd : Disjoint B D) : BaseOK M σ t := by
  intro k v κ p hv
  obtain ⟨e, z, b, w', h', _, hj, hact, hj', _⟩ := hs.base_inv hv
  have hv' := Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := .inl k)
    (Cfg.supports_thr hk hv).2.1
  refine h _ _ _ _ _ _ _ _ hj.1 hact ?_ hj'
  rw [ActSig.supp_act]
  exact hd.mono_right (supp_subset hv')

end SSA.PoolBisim.Proofs
