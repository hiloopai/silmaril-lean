module

public import Silmaril.Logic.Lem.ToIsabelle.Boolean.Primitives

@[expose] public section

/-! # Inline saturated applications in Lem's checked Bool world

The result uses the initial HOL signature. The source is recovered at the
original context and compared by erasure, so this pass cannot accept an
ill-typed application. Free names stand for Boolean locals. -/

namespace Silmaril.Logic.Lem.ToIsabelle.Boolean

open Core
open Library.Boolean (Binary Op world)
open HOLLight (Carrier Eval initialSignature)

universe u

variable {d : Nat} {Γ : Ctx 0 d}

def localTerm (i : Fin d) (h : Γ i = Ty.bool) : Term world.frag Γ .bool :=
  h ▸ .var i

theorem erase_local (i : Fin d) (h : Γ i = Ty.bool) : (localTerm i h).erase = .var i := by
  have aux (a : Ty 0) (e : Γ i = a) : (e ▸ (Term.var (F := world.frag) (Γ := Γ) i)).erase = .var i := by
    cases e; rfl
  exact aux _ h

def Names {T : TypeModel} {M : HOLLight.Model.{u} initialSignature} {ρ : HOLLight.TypeValuation.{u}}
    (ν : HOLLight.FreeEnv M ρ) (xs : Env Fin.elim0 Γ) : Prop :=
  ∀ i h, ν i.val .bool = ULift.up ((localTerm i h).eval world.model Fin.elim0 xs)

/-- Only the names of Boolean locals need to agree. No condition is imposed
on the model, the type valuation, or the interpretation of any target slot. -/
structure Inlined (Γ : Ctx 0 d) (v : Linked world.frag 0 d) where
  source : Term world.frag Γ .bool
  erases : source.erase = v
  target : HOLLight.Checked initialSignature [] .bool
  eval : ∀ [TypeModel] (M : HOLLight.Model.{u} initialSignature) ρ ν xs, Names ν xs →
    Eval M ρ ν .empty target.term .bool (.up (source.eval world.model Fin.elim0 xs))

abbrev sign : Institution.Metatheory.HolSig := ⟨initialSignature⟩

def Inlined.sentence {v} (c : Inlined.{u} Γ v) : Isabelle.Pure.Sentence sign :=
  ⟨.trueprop c.target.term, c.target.typing⟩

theorem truth_lift : Carrier.truth.{u} = ULift.up true :=
  Carrier.bool_ext (iff_of_true Carrier.truth_truth rfl)

theorem false_lift : Carrier.falsity.{u} = ULift.up false :=
  Carrier.bool_ext (iff_of_false Carrier.not_truth_falsity Bool.false_ne_true)

/-- Dispatch by the resolved sum injection, symbol, scheme and application
spine. A partial application or a reference outside this profile fails. -/
def inline? (Γ : Ctx 0 d) : (v : Linked world.frag 0 d) → Option (Inlined.{u} Γ v)
  | .var i =>
    if h : Γ i = .bool then
      some ⟨localTerm i h, erase_local i h, ⟨.fvar i.val .bool, .fvar _ trivial⟩,
        fun [_] _ _ _ _ names => names i h ▸ Eval.fvar .empty i.val trivial⟩
    else none
  | .bool true => some ⟨.bool true, rfl, ⟨.truth, .truth⟩, fun [_] _ _ _ _ _ => truth_lift ▸ .truth⟩
  | .bool false => some ⟨.bool false, rfl, ⟨.falsity, .falsity⟩, fun [_] _ _ _ _ _ => false_lift ▸ .falsity⟩
  | .app (.global ⟨_, .inr (.op .neg), args⟩) p => do
    let P ← inline? Γ p
    let f : Ref world.frag 0 := ⟨_, .inr (.op .neg), args⟩
    return ⟨.app (.global f) P.source, congrArg (Linked.app (.global f)) P.erases,
      ⟨.neg P.target.term, P.target.typing.neg⟩, fun [_] M ρ ν xs h => evalNeg (P.eval M ρ ν xs h)⟩
  | .app (.app (.global ⟨_, .inr (.op (.bin b)), args⟩) p) q => do
    let P ← inline? Γ p
    let Q ← inline? Γ q
    let f : Ref world.frag 0 := ⟨_, .inr (.op (.bin b)), args⟩
    return ⟨.app (.app (.global f) P.source) Q.source,
      congrArg₂ (fun x y => Linked.app (.app (.global f) x) y) P.erases Q.erases,
      ⟨binary b P.target.term Q.target.term, typedBinary b P.target.typing Q.target.typing⟩,
      fun [_] M ρ ν xs h => evalBinary b (P.eval M ρ ν xs h) (Q.eval M ρ ν xs h)⟩
  | .app (.app (.app (.global ⟨_, .inl (.inl .cond), args⟩) p) x) y =>
    if h : args 0 = .bool then do
      let P ← inline? Γ p
      let X ← inline? Γ x
      let Y ← inline? Γ y
      let f := (Data.cond (Γ := Γ) .bool).map world.data
      have he : args = (fun _ => Ty.bool) := funext fun i => (Fin.eq_zero i) ▸ h
      return ⟨((f.app P.source).app X.source).app Y.source,
        by simp only [Term.erase, P.erases, X.erases, Y.erases, he]; rfl,
        ⟨Isabelle.HOL.Native.ifTerm .bool P.target.term X.target.term Y.target.term,
          Isabelle.HOL.Native.typedIf P.target.typing X.target.typing Y.target.typing⟩,
        fun [_] M ρ ν xs k => conditional_eval (a := .bool) (B := .bool) xs Equiv.ulift.symm _ _ _
          (P.eval M ρ ν xs k) (X.eval M ρ ν xs k) (Y.eval M ρ ν xs k)⟩
    else none
  | _ => none

end Silmaril.Logic.Lem.ToIsabelle.Boolean
