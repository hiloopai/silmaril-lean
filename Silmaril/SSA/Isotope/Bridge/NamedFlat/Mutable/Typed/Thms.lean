module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Typed.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Typed.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Source.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Typed

/-! # Typed one-register sources: the output typing check, discharged

**Typed rows** (`compile_block_typed'`). Take a `RegSource` whose blocks are
all typed (`regTyped`). Every row of its versioned elaboration then has a
typed `Body` witness at the one-register packet type `unit × (T × unit)`.
The versioned row is

`let2 (p₁, p₂) := p₀; let2 (r₃, r₄) := p₂; version(β)`.

- The two unpacking bindings are typed directly, from `p₀ : unit × (T × unit)`.
- The versioned body is typed by `body_version_typed'`, under the agreement
  `p ↦ (p, 1)`, `r ↦ (r, 3)` that the unpacking establishes.
- Elaboration, from the block's name map `(p, 0) ↦ slot 0`, is typed by
  `body_typed'`.

**The iff without a checker**
(`RegSource.compiledRegionValidity_iff_choiceObs_typed`). For two typed
`RegSource`s accepted by `compile`, compiled region validity holds iff the
actual mutable RTL runs have equal typed weak observations. The typing
witness is built directly (`RegSource.typedWitness`), so no `Body.check?`
runs.

**Scope.** This is proved for the typed sub-fragment only, not for every
`RegSource`. Operands are variables, `unit`, pairs, or primitives on such
values. Injections, which carry no annotation, are outside the fragment.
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

/-- **Typed rows.** -/
theorem compile_block_typed' (S : RegSource V K Φ source r) (exits : List K) (T : Ty α)
    (D : Fin exits.length → Ty α) (hty : regTyped source exits r T D = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some g) (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    Nonempty (Body Φ (append (fun _ => packTy T) D)
      (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).snoc (packTy T)) (g.block j)) :=
  compile_block_typed S exits T D hty accepted j

end Rows

variable {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] {V K : Type 1} [DecidableEq V] [DecidableEq K]
  {ε : Type} [HasEff Φ ε] {pe : ε} {r : V}

/-- **Compiled validity of typed one-register sources**, with no checker. -/
theorem RegSource.compiledRegionValidity_iff_choiceObs_typed (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} (S : RegSource V K Φ source r) (S' : RegSource V K Φ source' r)
    {exits : List K} {T : Ty α} (hT : IsEnum T) {D : Fin exits.length → Ty α}
    (hty : regTyped source exits r T D = true) (hty' : regTyped source' exits r T D = true)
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
  RegSource.compiledRegionValidity_iff_choiceObs_typed_proof hvis S S' hT hty hty' accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
