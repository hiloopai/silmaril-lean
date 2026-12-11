module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Thms
public import Silmaril.Logic.Lem.Library.Structural.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.ToIsabelle.Maybe
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # The pinned Function_extra unique description on its allocated option -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Description.Source
open Core Shallow Structural.Source
set_option maxRecDepth 40000

def inputs := lem_files% [
"maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a",
"bool.lem" => "declare {isabelle;hol;ocaml;coq} rename module = lem_bool\x20",
"basic_classes.lem" => "declare {isabelle;ocaml;hol;coq} rename module = lem_basic_classes\x20",
"num.lem" => "declare {isabelle;ocaml;hol;coq} rename module = lem_num",
"function.lem" => "declare {isabelle;hol;ocaml;coq} rename module = lem_function",
"function_extra.lem" => "open import Maybe Bool Basic_classes Num Function
open import {hol} `lemTheory`
open import {isabelle} `$LIB_DIR/Lem`
val THE : forall 'a. ('a -> bool) -> maybe 'a
declare hol      target_rep function THE = `$THE`
declare ocaml    target_rep function THE = `THE`
declare isabelle target_rep function THE = `The_opt`"]

variable {D : TypeModel} (h : (Maybe.group old).Realizes D)

noncomputable def components (t : Surface.Target) :=
  let p := Maybe.Source.check.plan h
  let lib := ((Structural.adapter t p).combine (p.withPatterns t) rfl).combine (Directives.Linker.adapter t D) rfl
  (Description.adapter t p).combine lib rfl

variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)

noncomputable def dev := inputs.link _ D (components h t).hooks (by rcases ht with rfl | rfl <;> lem_rfl)

noncomputable def ref := (value? (dev h t ht).development Description.key descriptionScheme).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

theorem equation (δ : TyEnv 1) : (ref h t ht).apply δ = Description.meaning h δ := by
  rcases ht with rfl | rfl <;> lem_rfl

/-- The exact logical export satisfies THE_spec at every full predicate. -/
theorem spec (δ : TyEnv 1) (p : (δ 0).carrier → Bool) (x : (δ 0).carrier) :
    (ref h t ht).apply δ p = Maybe.pack h (fun _ => δ 0) (some x) ↔
      p x = true ∧ ∀ y, p y = true → x = y := by
  rw [equation]; exact Description.spec h δ p x

theorem missing (δ : TyEnv 1) (p : (δ 0).carrier → Bool) :
    (ref h t ht).apply δ p = Maybe.pack h (fun _ => δ 0) none ↔ ¬ ∃! x, p x = true := by
  rw [equation]; exact Description.missing h δ p

theorem empty (δ : TyEnv 1) :
    (ref h t ht).apply δ (fun _ => false) = Maybe.pack h (fun _ => δ 0) none :=
  (missing h t ht δ _).2 fun ⟨_, e, _⟩ => Bool.false_ne_true e

theorem multiple (δ : TyEnv 1) (p : (δ 0).carrier → Bool) (x y : (δ 0).carrier)
    (hx : p x = true) (hy : p y = true) (ne : x ≠ y) :
    (ref h t ht).apply δ p = Maybe.pack h (fun _ => δ 0) none :=
  (missing h t ht δ p).2 fun ⟨_, _, un⟩ => ne ((un x hx).trans (un y hy).symm)

open Isabelle.HOL.Native
open HOLLight (Carrier Eval)
universe u

/-- The Isabelle unique description computes this actual linked export when
the predicate agrees on represented arguments and has no extra witnesses. -/
theorem isabelle_eval {sig : HOLLight.Signature} {Γ : List HOLLight.Ty} {N : HOLLight.Model.{u} sig}
    {ρ : HOLLight.TypeValuation.{u}} {ν : HOLLight.FreeEnv N ρ} {η : HOLLight.BoundEnv N ρ Γ}
    {a : HOLLight.Ty} (ha : a.WellFormed sig.tyOps) (δ : TyEnv 1)
    (i : (δ 0).carrier ↪ (HOLLight.Value N ρ a).val) (p : (δ 0).carrier → Bool)
    (q : HOLLight.Value N ρ (Optional.predTy a))
    (agree : ∀ x, p x = true ↔ Carrier.Truth (q (i x)))
    (support : ∀ y, Carrier.Truth (q y) → ∃ x, i x = y)
    {s : HOLLight.Tm} (hs : Eval N ρ ν η s (Optional.predTy a) q) :
    Eval N ρ ν η (.app (Optional.uniqueQuote.{u} (Γ := Γ) ha).term s) (Optional.predTy a)
      (ToIsabelle.Maybe.embed h (fun _ => δ 0) i ((ref h .isabelle (.inr rfl)).apply δ p)) := by
  rw [equation]
  exact ToIsabelle.Maybe.unique_value h (fun _ => δ 0) i p q agree support ▸
    ((Optional.uniqueQuote ha).eval N ρ ν η).app hs

end Silmaril.Logic.Lem.Library.Structural.Description.Source
