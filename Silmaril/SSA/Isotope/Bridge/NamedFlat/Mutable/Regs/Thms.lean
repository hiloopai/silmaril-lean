module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Check.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Norm.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs

/-! # Compiled validity of several internal writable registers

**Fragment** (`RegsSource source regs`).
- A fixed ordered layout `regs = [(r₁, T₁), …, (rₖ, Tₖ)]` of pairwise distinct
  registers, which is exactly the versioner's register support.
- No block parameter is a register.
- `unit` block arguments, and fully visible one-request rows.
- The final store is dropped.
- Register types are built from `unit` and `+`.

**Packing and unpacking.**
- The versioned entry packs every initial value in layout order
  (`versioned_entry_regs'`). First-match lookup resolves the distinct
  captures `(rᵢ, 0)` to slots `i`, so the entry jumps to a row with
  `((), (bv 0, (…, (bv (k-1), ()))))` (`compile_entry_regs'`).
- A versioned row reads `p₀ : unit × (T₁ × (… × (Tₖ × unit)))`, then
  unpacks the registers one `let₂` at a time. After unpacking, every
  register is read at its own version (`unpack_typed`, in the proof module).
  Distinct registers never overwrite each other's versions, and the
  parameter is not a register.
- Every jump to a block packs all current values, including registers the
  block does not write (`packJump`).

**Typing** (`compile_block_typedRegs'`). Every row of a typed source
(`regsTypedD`: writes and injections checked against the declared register
types) has a typed `Body` at the row type. This composes #8242/#8256's
preservation through versioning and elaboration.

**The iff** (`RegsSource.compiledRegionValidity_iff_choiceObs`). The ordered
product of the register types is normalized to a finite enumeration by
#8281's derivable retractions (`rowNorm_nonempty'`). The open converse is
applied with the `k` initial values as enumeration captures. Then compiled
region validity holds iff the actual mutable RTL runs have equal typed weak
observations, for every total choice, every initial valuation, and stores
holding it at the registers.

**Not covered.** Aliases, live-outs, silent forwarding, non-`unit` block
arguments, `empty` register types, and native RTL refinement.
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

section Transport

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {F : Type} {α : Type} {source : CFG V K F}
  {regs : List (V × Ty α)}

/-- **The versioned entry packs every initial register value.** -/
theorem versioned_entry_regs' (S : RegsSource V K F source regs) :
    (CFG.Cyclic.Versioning.compile source).entry =
      .term (.br S.entryLabel (.pair .unit (Version.pack (fun _ => 0) (regs.map Prod.fst)))) :=
  versioned_entry_regs S

/-- **Entry transport.** -/
theorem compile_entry_regs' (S : RegsSource V K F source regs) (exits : List K)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g) :
    ∃ i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length,
      g.entry = .br (Fin.castAdd exits.length i) (.pair .unit (capPack 0 (regs.map Prod.fst).length (by omega))) :=
  compile_entry_regs S exits accepted

end Transport

section Rows

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]
  {source : CFG V K Φ} {regs : List (V × Ty α)}

/-- **Typed rows.** -/
theorem compile_block_typedRegs' (S : RegsSource V K Φ source regs) (exits : List K) (D : Fin exits.length → Ty α)
    (ann : V → Option (Ty α)) (hty : regsTypedD source exits regs D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    Nonempty (Body Φ (append (fun _ => regRowTy (regs.map Prod.snd)) D) ((regsβ regs).snoc (regRowTy (regs.map Prod.snd)))
      (g.block j)) :=
  compile_block_typedRegs S exits D ann hty accepted j

end Rows

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

/-- **Compiled validity of several internal registers.** -/
theorem RegsSource.compiledRegionValidity_iff_choiceObs (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} (S : RegsSource V K Φ source regs) (S' : RegsSource V K Φ source' regs)
    {exits : List K} (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true) {D : Fin exits.length → Ty α}
    (ann ann' : V → Option (Ty α))
    (hty : regsTypedD source exits regs D ann = true) (hty' : regsTypedD source' exits regs D ann' = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source').blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g)
    (accepted' : compile source' exits (fun i => (regs.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ regs).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType (regsβ regs).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) (regsβ regs),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (regs.map Prod.fst)[i]) →
        (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (regs.map Prod.fst)[i]) →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) :=
  RegsSource.compiledRegionValidity_iff_choiceObs_proof hvis S S' hT ann ann' hty hty' accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
