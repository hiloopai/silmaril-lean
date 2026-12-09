module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Example.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Example.Thms

/-! # Regression: primitive theories over an open context

Over `x : unit` and a bound `y : unit`:
- **pullback**: the closed coin axiom `inl () ⊑ flip ()` is read under the
  binder `let z = x in _` through the empty interpretation of its (empty) bound
  context. The native order of `caseFlip` relates `let z = x in inl ()` to
  `let z = x in flip ()` (`inl_le_flip_open`), through `open_refinement_iff`;
- **pushforward**: the open instance `inl x ⊑ flip x` holds in the native order
  of the packed closure of `openFlip` (`inlX_le_flipX`).
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenTheoryExample

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless (Refinement)
open Silmaril.Isotope.LetIter.Semantics.Categorical (envObj)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote)
open LetIter.Semantics.Categorical.Ordered.SetModel (Coin)
open OpenExample (Γx βy nameResolved_Γx)
open CoinExample (caseFlip caseFlip_substClosed)

local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit
local notation "J" => valueInclusion (τ := Ty Empty) (Φ := Coin) false
local notation "M" => nativeTypeModel (τ := Ty Empty) (Φ := Coin) false

theorem inl_le_flip_open :
    (order false caseFlip (envObj M Γx βy).obj ⟨C2⟩).le (denote J M dInl) (denote J M dFlip) :=
  (open_refinement_iff false caseFlip_substClosed nameResolved_Γx dInl dFlip).2
    (.let₁ (Refinement.refl (.fv rfl))
      (.primitive (Or.inl (.interp (σ := Fin.elim0)
        (show caseFlip .nil (.inl .unit) (.op .flip .unit) C2 from ⟨rfl, rfl, rfl⟩)
        (.inl .unit) (.op .unit)
        (fun i => i.elim0) (fun i => i.elim0))) (.inl .unit) (.op .unit)))

theorem inlX_le_flipX :
    (order false (SubstClosure false (PackedInstance Γx openFlip)) (envObj M Γx βy).obj ⟨C2⟩).le
      (denote J M dInlX) (denote J M dFlipX) :=
  native_validates_open false nameResolved_Γx ⟨rfl, rfl, rfl⟩ dInlX dFlipX

end Silmaril.Isotope.LetCase.Syntactic.OpenTheoryExample
