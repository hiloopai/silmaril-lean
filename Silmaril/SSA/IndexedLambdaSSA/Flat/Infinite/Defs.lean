module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Semantics.Thms

/-!
# Infinite paths of native indexed flat λSSA

New Silmaril operational rules for the calculus of Jad Ghalayini and
Neel Krishnaswami. A transfer requires an actual successful jump. A
divergent operand requires an explicit primitive divergence witness.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope
open LambdaSSA.Semantics (Env extend)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {l b e n : Nat}
  (instr : Φ → Value α → σ → Value α → σ → Prop) (prim : Φ → Value α → σ → Prop)

/-- A finite operand prefix reaches a divergent primitive. The prefix
uses the same stateful instruction relation as successful operands. -/
abbrev OperandDiverges (env : Env α) (a : Operand p Φ n) (s : σ) : Prop :=
  LambdaSSA.Semantics.Tm.ExternalDiverges instr prim env a.erase.expand s

/-- Divergence inside a single written flat tree. Its finite syntax has
no backedges. Only a selected arm can contribute a divergent call. -/
def LocalDivergence : {n : Nat} → Env α → Flat p Φ l n → σ → Prop
  | _, env, .br _ a, s => OperandDiverges instr prim env a s
  | _, env, .let₁ a r, s => OperandDiverges instr prim env a s ∨
      ∃ x t, Operand.Eval instr env a s x t ∧ LocalDivergence (extend env x) r t
  | _, env, .split _ a r, s => OperandDiverges instr prim env a s ∨
      ∃ x y t, Operand.Eval instr env a s (.pair x y) t ∧
        LocalDivergence (extend (extend env x) y) r t
  | _, env, .switch _ a arms, s => OperandDiverges instr prim env a s ∨
      ∃ j x t, Operand.Eval instr env a s (variant j x) t ∧
        LocalDivergence (extend env x) (arms j) t

/-- Common observation space for graphs with different block counts.
The first point is the entry. Every later point records an internal jump. -/
inductive Point (α : Type v) (σ : Type w)
  | entry
  | block (index : Nat) (payload : Value α) (state : σ)

def Point.inBounds (b : Nat) : Point α σ → Prop
  | .entry => True
  | .block i _ _ => i < b

def Point.stateAt (start : σ) : Point α σ → σ
  | .entry => start
  | .block _ _ s => s

/-- A completed indexed jump to an internal block. -/
def Arrives (env : Env α) (r : Flat p Φ (b + e) n) (s : σ) : Point α σ → Prop
  | .entry => False
  | .block j x t => ∃ h : j < b, Flat.Step instr env r s ((⟨j, h⟩ : Fin b).castAdd e) x t

def Transfer (env : Env α) (g : FiniteCFG p Φ b e n) (s : σ) :
    Point α σ → Point α σ → Prop
  | .entry, y => Arrives instr env g.entry s y
  | .block i x t, y => ∃ h : i < b, Arrives instr (extend env x) (g.block ⟨i, h⟩) t y

def AtPrimitive (env : Env α) (g : FiniteCFG p Φ b e n) (s : σ) : Point α σ → Prop
  | .entry => LocalDivergence instr prim env g.entry s
  | .block i x t => ∃ h : i < b, LocalDivergence instr prim (extend env x) (g.block ⟨i, h⟩) t

/-- Exactly one internal transfer per successor. Silent transfers count. -/
def IsPath (R : Point α σ → Point α σ → Prop) (path : Nat → Point α σ) : Prop :=
  path 0 = .entry ∧ ∀ k, R (path k) (path (k + 1))

abbrev Reach (R : Point α σ → Point α σ → Prop) := Relation.ReflTransGen R .entry

def RunsForever (env : Env α) (g : FiniteCFG p Φ b e n) (s : σ) : Prop :=
  ∃ path, IsPath (Transfer instr env g s) path

def ReachesPrimitive (env : Env α) (g : FiniteCFG p Φ b e n) (s : σ) : Prop :=
  ∃ x, Reach (Transfer instr env g s) x ∧ AtPrimitive instr prim env g s x

/-- Native transfers use the existing region evaluator on erased binary
code. Exits have no successor point. -/
def NativeArrives (env : Env α) (r : LambdaSSA.Flat Φ (b + e) n) (s : σ) : Point α σ → Prop
  | .entry => False
  | .block j x t => j < b ∧ LambdaSSA.Semantics.Region.Eval instr env r.erase s j x t

def NativeTransfer (env : Env α) (g : LambdaSSA.FiniteCFG Φ b e n) (s : σ) :
    Point α σ → Point α σ → Prop
  | .entry, y => NativeArrives instr env g.entry s y
  | .block i x t, y => ∃ h : i < b, NativeArrives instr (extend env x) (g.block ⟨i, h⟩) t y

def NativeLocal (env : Env α) (g : LambdaSSA.FiniteCFG Φ b e n) (s : σ) : Point α σ → Prop
  | .entry => LambdaSSA.Semantics.External.Diverges instr prim (.region env g.entry.erase s)
  | .block i x t => ∃ h : i < b, LambdaSSA.Semantics.External.Diverges instr prim
      (.region (extend env x) (g.block ⟨i, h⟩).erase t)

end Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
