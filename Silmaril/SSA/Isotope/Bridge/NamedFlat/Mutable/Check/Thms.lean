module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Check.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Typed.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Check

/-! # Checked injection writes in one-register sources

The elaborator now emits raw injections, unannotated. A source with
injection writes is typed by `regTypedD`. Each `let1 x o` is checked
against the declared type of `x`:
- the register `r` is declared at `T`;
- other binders need explicit annotations.

The rest is #8242's typing.

- `compile_block_typedD'`: every versioned row of a checked `RegSource` has
  a typed `Body` at the packet type `unit × (T × unit)`.
- `RegSource.compiledRegionValidity_iff_choiceObs_checked`: the compiled iff
  with the direct typing witness. No `Body.check?` is run; that checker could
  not synthesize the injection's type anyway.

#8242's `regTyped` theorem is unchanged. A table with no injection writes
satisfies both.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

section Rows

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]
  {source : CFG V K Φ} {r : V}

/-- **Typed rows, injections checked.** -/
theorem compile_block_typedD' (S : RegSource V K Φ source r) (exits : List K) (T : Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (hty : regTypedD source exits r T D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some g) (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    Nonempty (Body Φ (append (fun _ => packTy T) D)
      (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).snoc (packTy T)) (g.block j)) :=
  compile_block_typedD S exits T D ann hty accepted j

end Rows

variable {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] {V K : Type 1} [DecidableEq V] [DecidableEq K]
  {ε : Type} [HasEff Φ ε] {pe : ε} {r : V}

/-- **Compiled validity of one-register sources with checked injections.** -/
theorem RegSource.compiledRegionValidity_iff_choiceObs_checked (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} (S : RegSource V K Φ source r) (S' : RegSource V K Φ source' r)
    {exits : List K} {T : Ty α} (hT : IsEnum T) {D : Fin exits.length → Ty α}
    (ann ann' : V → Option (Ty α))
    (hty : regTypedD source exits r T D ann = true) (hty' : regTypedD source' exits r T D ann' = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source').blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some g) (accepted' : compile source' exits (fun _ => r) = some g')
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (encEnv ρ 0).map ULift.up = store r → (encEnv ρ 0).map ULift.up = store' r →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) :=
  RegSource.compiledRegionValidity_iff_choiceObs_checked_proof hvis S S' hT ann ann' hty hty' accepted accepted'
    hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
