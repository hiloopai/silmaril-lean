module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Equations
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite successful paths of a selected nested λSSA region

This extension of Jad Ghalayini and Neel Krishnaswami's calculus uses
the native LetCase operand relations and Isotope's relational iteration.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational

open Silmaril.Isotope Semantics
open Isotope.Institution (InstrSig)
open Isotope.Institution.Relational (Model)
open Isotope.SSA.FiniteSum (append append_left append_right)

universe v

variable {τ ε : Type} {n k c : Nat} {β : BoundCtx τ n} {R : Fin c → τ} {L : Fin k → τ}
  {A B : τ} (D : τ → Type v)

/-- Distinct exit labels remain distinct even if their types coincide. -/
abbrev Output (L : Fin k → τ) := Σ i, D (L i)

/-- Local labels come first in a CFG. Relational iteration instead puts
external returns on the left and internal transfers on the right. -/
def route (R : Fin c → τ) (L : Fin k → τ) : Output D L ⊕ Output D R ≃ Output D (append R L) :=
  (Equiv.sumSigmaDistrib (fun i => D (Sum.elim L R i))).symm.trans
    (Equiv.sigmaCongr ((Equiv.sumComm _ _).trans finSumFinEquiv) fun
      | .inl i => Equiv.cast (congrArg D (append_right R L i).symm)
      | .inr i => Equiv.cast (congrArg D (append_left R L i).symm))

@[simp] theorem route_exit (i : Fin k) (y : D (L i)) :
    route D R L (.inl ⟨i, y⟩) = ⟨i.natAdd c, cast (congrArg D (append_right R L i).symm) y⟩ := rfl

@[simp] theorem route_block (i : Fin c) (y : D (R i)) :
    route D R L (.inr ⟨i, y⟩) = ⟨i.castAdd k, cast (congrArg D (append_left R L i).symm) y⟩ := rfl

abbrev Flow (β : BoundCtx τ n) (L : Fin k → τ) := BoundEnv D β → Output D L → Prop

variable {D}

def jump (i : Fin k) (x : BoundEnv D β → D (L i) → Prop) : Flow D β L :=
  fun ρ z => ∃ a, x ρ a ∧ z = ⟨i, a⟩

def bind (x : BoundEnv D β → D A → Prop) (b : Flow D (.snoc β A) L) : Flow D β L :=
  fun ρ z => ∃ a, x ρ a ∧ b (ρ.snoc a) z

/-- Each block sees the saved CFG input extended by just its own payload. -/
def loop (R : Fin c → τ) (e : Flow D β (append R L))
    (b : ∀ i, Flow D (.snoc β (R i)) (append R L)) : Flow D β L :=
  fun ρ z => e ρ (route D R L (.inl z)) ∨
    ∃ s : Output D R, e ρ (route D R L (.inr s)) ∧
      Relation.Iterates (fun x y => b x.1 (ρ.snoc x.2) (route D R L y)) s z

variable [TypeFormers τ] [ProductModel D] [UnitModel D] [CoproductModel D]

def unpack (x : BoundEnv D β → D (product A B) → Prop)
    (b : Flow D (.snoc (.snoc β A) B) L) : Flow D β L :=
  fun ρ z => ∃ a, x ρ a ∧
    let p := ProductModel.productEquiv (D := D) A B a
    b ((ρ.snoc p.1).snoc p.2) z

def branch (x : BoundEnv D β → D (coprod A B) → Prop)
    (l : Flow D (.snoc β A) L) (r : Flow D (.snoc β B) L) : Flow D β L :=
  fun ρ z => ∃ a, x ρ a ∧
    match CoproductModel.coprodEquiv (D := D) A B a with
    | .inl v => l (ρ.snoc v) z
    | .inr v => r (ρ.snoc v) z

variable {P : InstrSig τ ε} (M : Model D P)

def operand (x : Argument P β A) : BoundEnv D β → D A → Prop :=
  (Argument.positional P β A x).2.denoteRelation D M (fun v => nomatch v)

/-- Interpret the actual typing data, recursively through entries and blocks. -/
def interpret :
    {n k : Nat} → {β : BoundCtx τ n} → {L : Fin k → τ} → {r : LambdaSSA.Region P.Instr} →
    LambdaSSA.Region.Derivation P.Instr L β r → Flow D β L
  | _, _, _, _, _, .br i h d => jump i (operand M ⟨⟨_, h⟩, d⟩)
  | _, _, _, _, _, .let₁ h d b => bind (operand M ⟨⟨_, h⟩, d⟩) (interpret b)
  | _, _, _, _, _, .let₂ h d b => unpack (operand M ⟨⟨_, h⟩, d⟩) (interpret b)
  | _, _, _, _, _, .case h d l r => branch (operand M ⟨⟨_, h⟩, d⟩) (interpret l) (interpret r)
  | _, _, _, _, _, .cfg R e b => loop R (interpret e) (fun i => interpret (b i))

def returns (a : Binary P β L) : Flow D β L := interpret M a.2

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational
