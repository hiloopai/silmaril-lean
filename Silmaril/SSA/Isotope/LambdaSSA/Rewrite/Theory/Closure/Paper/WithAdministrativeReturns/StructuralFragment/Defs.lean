module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Model.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.Defs

/-! # Exact packed representatives for structural block-free reflection -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.StructuralFragment

open Acyclic.Native (Endpoint Outward)
open LetCase.Structural.Finite (Types)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

section Syntax

variable {τ : Type} [TypeFormers τ] {Φ : Type} [HasTy Φ τ]

/-- An exact operand, optionally preceded by any number of unused Unit lets.
The inner operand stays at its original context and is explicitly weakened
in the written spelling. -/
inductive LetOperand (Γ : VCtx τ) (A : τ) where
  | term (a : Tm Φ) (typed : Tm.HasType Γ a A)
  | prefixUnit (inner : LetOperand Γ A)

def LetOperand.written {Γ : VCtx τ} {A : τ} : LetOperand (Φ := Φ) Γ A → Tm Φ
  | .term a _ => a
  | .prefixUnit a => .let₁ .unit (a.written.rename Nat.succ)

def LetOperand.emitted {Γ : VCtx τ} {A : τ} : LetOperand (Φ := Φ) Γ A → Tm Φ
  | .term a _ => a
  | .prefixUnit a => a.emitted

/-- A recursively typed block-free region with ordered exits. Case arms
may bind different payload types. The written and emitted regions use
the same branch values, case tests, and operand effects. -/
inductive BlockFree (L : LCtx τ) : VCtx τ → Type where
  | ret {Γ : VCtx τ} {A : τ} (lbl : Nat) (arg : Tm Φ)
      (exit : At L lbl A) (value : Tm.BranchValue Γ arg A) : BlockFree L Γ
  | let₁ {Γ : VCtx τ} {A : τ} (arg : LetOperand (Φ := Φ) Γ A)
      (body : BlockFree L (A :: Γ)) : BlockFree L Γ
  | let₂ {Γ : VCtx τ} {A B : τ} (arg : Tm Φ) (typed : Tm.HasType Γ arg (product A B))
      (body : BlockFree L (B :: A :: Γ)) : BlockFree L Γ
  | case {Γ : VCtx τ} {A B : τ} (test : Tm Φ) (typed : Tm.HasType Γ test (coprod A B))
      (left : BlockFree L (A :: Γ)) (right : BlockFree L (B :: Γ)) : BlockFree L Γ

/-- Render the original block-free syntax or strip the declared unused
prefixes from its unary let operands. -/
def BlockFree.region {L : LCtx τ} (normalize : Bool) :
    {Γ : VCtx τ} → BlockFree (Φ := Φ) L Γ → Region Φ
  | _, .ret lbl arg _ _ => .br lbl arg
  | _, .let₁ arg body =>
    .let₁ (if normalize then arg.emitted else arg.written) (body.region normalize)
  | _, .let₂ arg _ body => .let₂ arg (body.region normalize)
  | _, .case test _ left right => .case test (left.region normalize) (right.region normalize)

end Syntax

variable {Φ : Type} [LetCase.Structural.Finite.Signature Φ] {X A : Types}

/-- An exact singleton representative. For a region with several exits,
supply its literal `packExits` and the corresponding ordered sum type. -/
structure Packed (Φ : Type) [LetCase.Structural.Finite.Signature Φ] (X A : Types) where
  region : Region Φ
  typed : ValueBranches [X] region [A]
  outward : Outward 0 region

def Packed.endpoint (p : Packed Φ X A) : Endpoint Φ (.snoc .nil X) A :=
  ⟨p.region, p.typed.hasType, p.outward⟩

def Packed.arrow (p : Packed Φ X A) :=
  Extension.Singleton.ofRegion (Step false) p.typed

/-- Native equality at the actual outputs of the outward-region compiler. -/
def Packed.CompiledEq (p q : Packed Φ X A) : Prop :=
  LetCase.LocallyNameless.Equiv false LetCase.Structural.Reply.Γ₀ (.snoc .nil X)
    p.endpoint.compile.1 q.endpoint.compile.1 A

/-- Run the actual compiler output in the ordered typed trace model. The
comparison to any exact code witness is independent of the compiler choice. -/
noncomputable def Packed.trace (p : Packed Φ X A)
    (ρ : Semantics.BoundEnv LetCase.Structural.Finite.Value (.snoc .nil X)) :=
  LetCase.Structural.Reply.run p.endpoint.compile.2 ρ

/-- The concrete output of typed normalization and its native replay at
the original packed interface. A normalizer supplies this from its syntax. -/
structure Normalization (p : Packed Φ X A) where
  emitted : Packed Φ X A
  replay : Eqv false [X] p.region emitted.region [A]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.StructuralFragment
