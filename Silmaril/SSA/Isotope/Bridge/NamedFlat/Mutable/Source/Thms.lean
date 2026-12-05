module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Source.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Prefix.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Source

/-! # Source transport for one-register tables

**Versioning keeps one-request rows prefixed one-request.**
- `versioned_prefixOneRequestBlocks'`: if every source block is
  `y := f(a); β` with a call-free rest, every versioned block is a
  prefixed one-request body. The versioned block is
  `let2 (p₁, p₂) := p₀; unpack …; version(y := f(a); β)`:
  - `version` renames operands (`rnOp` keeps call-freeness) and keeps the
    shape of `let1`, `let2` and terminators;
  - `unpack` adds only `let2` reads of a variable;
  - both are read back through `Body.ofRegion?`, with the body round trip.
- `compile_prefixOneRequest'`: elaboration maps call-free operands to
  operation-free terms (#7939's `operand_opFree`). So every row of
  `compile source exits names` is a `prefixOneRequest` block, for every
  accepted one-request source.

**The entry** (`versioned_entry'`, `compile_entry'`). Under the explicit
layout assumptions of `RegSource`:
- the register support is `[r]`;
- no block parameter is `r`;
- the entry is `br L ()` to a block label.

Then the versioned entry is `br L ((), (r₀, ()))`. Its elaboration jumps to a
block row with the argument `((), (bv 0, ()))`: the one capture is the
initial value of `r`.

**The source-level iff**
(`RegSource.compiledRegionValidity_iff_choiceObs`). For two `RegSource`s
accepted by `compile`, compiled region validity holds iff the actual mutable
RTL runs have equal typed weak observations. Only the rows' typing check
(`Body.check?` at the packet type `unit × (T × unit)`) is still supplied per
compiled table.

**Not covered.** Deriving that typing check for every source would need typing
preservation through `version` and `elaborate`.
-/

public section

namespace Silmaril.SSA.LambdaRTL

universe v w

variable {V K : Type w} {F : Type v} [DecidableEq V] [DecidableEq K]

theorem versioned_prefixOneRequestBlocks' (graph : CFG V K F) (hone : graph.oneRequestBlocks = true) :
    (CFG.Cyclic.Versioning.compile graph).prefixOneRequestBlocks = true :=
  versioned_prefixOneRequestBlocks graph hone

end Silmaril.SSA.LambdaRTL

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

section Transport

universe v w

variable {V K : Type w} {F : Type v} [DecidableEq V] [DecidableEq K]

/-- **Prefix transport.** -/
theorem compile_prefixOneRequest' {n : Nat} (source : CFG V K F) (exits : List K) (names : Fin n → V)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    (accepted : compile source exits names = some g) (hone : source.oneRequestBlocks = true)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) : prefixOneRequest (g.block j) = true :=
  compile_prefixOneRequest source exits names accepted hone j

variable {source : CFG V K F} {r : V}

/-- **The versioned entry** packs the initial value of `r`. -/
theorem versioned_entry' (S : RegSource V K F source r) :
    (CFG.Cyclic.Versioning.compile source).entry =
      .term (.br S.entryLabel (.pair .unit (.pair (.var (r, 0)) .unit))) :=
  versioned_entry S

/-- **Entry transport.** -/
theorem compile_entry' (S : RegSource V K F source r) (exits : List K)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some g) :
    ∃ i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length,
      g.entry = .br (Fin.castAdd exits.length i) (.pair .unit (.pair (.bv 0) .unit)) :=
  compile_entry S exits accepted

end Transport

variable {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] {V K : Type 1} [DecidableEq V] [DecidableEq K]
  {ε : Type} [HasEff Φ ε] {pe : ε} {r : V}

/-- **Compiled validity of one-register sources.** -/
theorem RegSource.compiledRegionValidity_iff_choiceObs (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} (S : RegSource V K Φ source r) (S' : RegSource V K Φ source' r)
    {exits : List K} {T : Ty α} (hT : IsEnum T) {D : Fin exits.length → Ty α}
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source').blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some g) (accepted' : compile source' exits (fun _ => r) = some g')
    (hcheck : ∀ j, (Body.check? (append (fun _ => packTy T) D)
      (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).snoc (packTy T)) (g.block j)).isSome)
    (hcheck' : ∀ j, (Body.check? (append (fun _ => packTy T) D)
      (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).snoc (packTy T)) (g'.block j)).isSome)
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (encEnv ρ 0).map ULift.up = store r → (encEnv ρ 0).map ULift.up = store' r →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) :=
  RegSource.compiledRegionValidity_iff_choiceObs_proof hvis S S' hT accepted accepted' hcheck hcheck' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
