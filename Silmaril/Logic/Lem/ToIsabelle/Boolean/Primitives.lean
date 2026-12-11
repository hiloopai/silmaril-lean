module

public import Silmaril.Logic.Lem.ToIsabelle.Boolean.Defs
public import Silmaril.Logic.Lem.ToHOL.Representation.Defs
public import Silmaril.Logic.Lem.Core.Library.Thms
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Boolean.Operations

@[expose] public section

/-! # First-class quotations and value preservation without a constant table -/

namespace Silmaril.Logic.Lem.ToIsabelle.Boolean

open HOLLight
open HOLLight.Shallow (Quote)
open Library.Boolean (Binary Op world)
open Isabelle.HOL.Native (typedIf evalIf)

universe u

variable {sig : Signature} {Γ : List Ty} {p q : Tm}
  {M : Model.{u} sig} {ρ : TypeValuation.{u}} {ν : FreeEnv M ρ}
  {η : BoundEnv M ρ Γ} {x y : Bool}

theorem typedBinary (b : Binary) (hp : HasType sig Γ p .bool) (hq : HasType sig Γ q .bool) :
    HasType sig Γ (binary b p q) .bool :=
  Proofs.typedBinary b hp hq

theorem evalNeg (hp : Eval M ρ ν η p .bool (.up x)) :
    Eval M ρ ν η (.neg p) .bool (.up (!x)) :=
  Proofs.evalNeg hp

theorem evalBinary (b : Binary) (hp : Eval M ρ ν η p .bool (.up x))
    (hq : Eval M ρ ν η q .bool (.up y)) :
    Eval M ρ ν η (binary b p q) .bool (.up ((Op.bin b).result x y)) :=
  Proofs.evalBinary b hp hq

def negQuote : Quote.{u} sig Γ (.arr .bool .bool) (fun _ _ _ _ p => .up (!p.down)) :=
  ⟨⟨primitive .neg, .lam trivial (HasType.neg (.bvar rfl trivial))⟩,
    fun _ _ _ _ => .lam (A := .bool) trivial (fun _ => evalNeg (.bvar _ rfl trivial))⟩

def binaryQuote (b : Binary) : Quote.{u} sig Γ (.arr .bool (.arr .bool .bool))
    (fun _ _ _ _ p q => .up ((Op.bin b).result p.down q.down)) :=
  ⟨⟨primitive (.bin b), .lam trivial (.lam trivial
    (typedBinary b (.bvar rfl trivial) (.bvar rfl trivial)))⟩, fun _ _ _ _ =>
    .lam (A := .bool) trivial (fun _ => .lam (A := .bool) trivial (fun _ =>
      evalBinary b (.bvar _ rfl trivial) (.bvar _ rfl trivial)))⟩

def conditionalQuote {A : Ty} (wf : A.WellFormed sig.tyOps) :
    Quote.{u} sig Γ (.arr .bool (.arr A (.arr A A))) (fun _ _ _ _ p x y => if p.down then x else y) :=
  ⟨⟨conditional A, .lam trivial (.lam wf (.lam wf
    (typedIf (.bvar rfl trivial) (.bvar rfl wf) (.bvar rfl wf))))⟩, fun _ _ _ _ =>
    .lam (A := .bool) trivial (fun _ => .lam wf (fun _ => .lam wf (fun _ =>
      evalIf (.bvar _ rfl trivial) (.bvar _ rfl wf) (.bvar _ rfl wf))))⟩

variable {n : Nat} {T : Core.TypeModel} {l : Lem.ToHOL.Layout n}
  {δ : Core.TyEnv n} {N : Model.{u} l.sig}

theorem covered (o : Op) : Lem.ToHOL.Covers l.types (ref o).type := by
  cases o <;> exact List.nil_subset _

/-- The shared ground-type encoding transports the *entire* curried
source function. No assumption about any HOL constant is needed. -/
theorem primitive_eval (o : Op) (A : Lem.ToHOL.AtomEquiv T l δ N)
    (ρ : TypeValuation.{u}) (ν : FreeEnv N ρ) (η : BoundEnv N ρ Γ) :
    Eval N ρ ν η (primitive o) (Lem.ToHOL.ty l.types (ref o).type)
      (A.encode ρ _ (covered o) ((ref o).eval world.model δ)) := by
  cases o with
  | neg => exact negQuote.eval N ρ ν η
  | bin b => exact (binaryQuote b).eval N ρ ν η

/-- A conditional commutes with any value encoding at the selected instance.
This includes opaque nominal types and higher-order results. -/
theorem conditional_eval {d : Nat} {γ : Core.Ctx n d} (xs : Core.Env δ γ)
    {a : Core.Ty n} {B : Ty} (e : Core.Val δ a ≃ (Value M ρ B).val)
    (b : Bool) (s t : Core.Val δ a) {r : Tm}
    (hp : Eval M ρ ν η p .bool (.up b)) (hq : Eval M ρ ν η q B (e s))
    (hr : Eval M ρ ν η r B (e t)) :
    Eval M ρ ν η (Isabelle.HOL.Native.ifTerm B p q r) B
      (e ((Core.Data.cond a).eval Core.Data.model δ xs b s t)) := by
  rw [Core.Data.eval_cond]
  cases b <;> exact evalIf hp hq hr

end Silmaril.Logic.Lem.ToIsabelle.Boolean
