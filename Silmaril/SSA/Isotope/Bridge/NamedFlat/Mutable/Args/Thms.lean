module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args

/-! # Compiled validity with finite block arguments and several registers

**Fragment** (`ArgsLayout source regs p`).
- Each label `ℓ` has a finite argument type `ptys ℓ`, built from `unit` and
  `+`.
- Every block's formal is the same name `p`, which is not a register.
- The versioner's register support without `p` is exactly the fixed ordered
  layout `regs`, of pairwise distinct registers.
- Rows are fully visible one-request rows, and the final store is dropped.
- The entry is either the fixed literal `br L ()`, with `ptys L = unit`
  (`ArgsSource`), or the external argument `br L p` (`EntrySource`).

**The external entry argument** (`EntrySource`). The entry `br L p` reads
the initial value of the shared formal `p`. The inputs are `p : ptys L`
first, then the registers (`entryIns`). Since `p` is the formal, it is not in
any packet: the entry argument is one input slot, independent of the
registers. The versioned entry carries `((p, 0), (r₁, …))`, the chosen
argument with the current initial register tuple, and elaborates to
`(bv 0, (bv 1, (…, (bv k, ()))))` (`compile_entry_ext'`).

**The true packets.** The versioned row of label `ℓ` reads
`p₀ : ptys ℓ × (T₁ × (… × (Tₖ × unit)))` (`argsR`). It unpacks the argument
to `(p, 1)` and the registers one `let₂` at a time. Every jump `br ℓ' a`
packs `a` and all current register values, including registers the block
does not write. The argument and the registers are separate packet
components, so each is preserved independently.

**Transport.**
- `versioned_entry_args'`, `compile_entry_args'`: the entry jumps to the
  entry label's row with `()` and the packet of the captured initial values.
- `compile_block_typedArgs'`: every row of a typed source (`argsTypedD`) has
  a typed `Body` at its own label's row type.

**The iff** (`EntrySource.compiledRegionValidity_iff_choiceObs`, and
`ArgsSource.compiledRegionValidity_iff_choiceObs` for `br L ()`). Both are
instances of one core (`argsIff_core`, in the proof module) over a list of
inputs and a typed operation-free entry jump. Rows are typed for any inputs
(`compile_block_typedArgsN'`), since they read only their own parameter.
Each row's
true packet is normalized to a finite enumeration by
`argNorm_nonempty'`: `ptys ℓ × packL Ts ⇄ ptys ℓ ⊗ enumL Ts`. The open
converse is applied with these per-row retractions and the `k` initial
register values as enumeration captures. Then compiled region validity holds
iff the actual mutable RTL runs have equal typed weak observations, for
every total choice, every input valuation (the entry value and the initial
register values), and stores holding it at the inputs.

**Not covered.** Entry arguments under a name other than the shared formal
(the versioner would make such a name a register of every block), distinct
block formals, aliases, live-outs, silent forwarding, `empty` types, and
native RTL refinement.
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
  {regs : List (V × Ty α)} {p : V}

/-- The shared formal is not a register. -/
theorem ArgsSource.p_not_reg' (S : ArgsSource V K F source regs p) : p ∉ regs.map Prod.fst :=
  S.p_not_reg

/-- **The versioned entry packs `()` and every initial register value.** -/
theorem versioned_entry_args' (S : ArgsSource V K F source regs p) :
    (CFG.Cyclic.Versioning.compile source).entry =
      .term (.br S.entryLabel (.pair .unit (Version.pack (fun _ => 0) (regs.map Prod.fst)))) :=
  versioned_entry_args S

/-- **Entry transport**, at the entry label's row. -/
theorem compile_entry_args' (S : ArgsSource V K F source regs p) (exits : List K)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g) :
    ∃ i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length,
      ((CFG.Cyclic.Versioning.compile source).blocks[i]).1 = S.entryLabel ∧
      g.entry = .br (Fin.castAdd exits.length i) (.pair .unit (capPack 0 (regs.map Prod.fst).length (by omega))) :=
  compile_entry_args S exits accepted

/-- **The versioned external entry packs the argument and every initial
register value.** -/
theorem versioned_entry_ext' (S : EntrySource V K F source regs p) :
    (CFG.Cyclic.Versioning.compile source).entry =
      .term (.br S.entryLabel (.pair (.var (p, 0)) (Version.pack (fun _ => 0) (regs.map Prod.fst)))) :=
  versioned_entry_ext S

/-- **External entry transport**: inputs `p` first, then the registers. The
entry carries `bv 0`, the chosen argument, with the initial register packet
`(bv 1, (…, (bv k, ())))`. -/
theorem compile_entry_ext' (S : EntrySource V K F source regs p) (P : Ty α) (exits : List K)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g) :
    ∃ i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length,
      ((CFG.Cyclic.Versioning.compile source).blocks[i]).1 = S.entryLabel ∧
      g.entry = .br (Fin.castAdd exits.length i)
        (.pair (.bv ⟨0, by simp⟩) (capPack 1 (regs.map Prod.fst).length (by simp; omega))) :=
  compile_entry_ext S P exits accepted

end Transport

section Rows

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]
  {source : CFG V K Φ} {regs : List (V × Ty α)} {p : V}

/-- **Typed rows**, each at its own label's row type. -/
theorem compile_block_typedArgs' (S : ArgsSource V K Φ source regs p) (exits : List K) (ptys : K → Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    Nonempty (Body Φ (append (argsR source regs ptys) D) ((regsβ regs).snoc (argsR source regs ptys j))
      (g.block j)) :=
  compile_block_typedArgs S exits ptys D ann hty accepted j

/-- **Typed rows for any inputs**: rows read only their own parameter. -/
theorem compile_block_typedArgsN' (S : ArgsLayout V K Φ source regs p) (exits : List K) (ptys : K → Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (hty : argsTypedD source exits regs ptys D ann = true)
    {n : Nat} (names : Fin n → V) (γ : BoundCtx (Ty α) n)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    (accepted : compile source exits names = some g)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    Nonempty (Body Φ (append (argsR source regs ptys) D) (γ.snoc (argsR source regs ptys j)) (g.block j)) :=
  compile_block_typedArgsN S exits ptys D ann hty names γ accepted j

end Rows

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

/-- **Compiled validity with finite block arguments and several internal
registers**, entered by `br L ()`. This is the core at inputs `regs`. -/
theorem ArgsSource.compiledRegionValidity_iff_choiceObs (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p p' : V} (S : ArgsSource V K Φ source regs p)
    (S' : ArgsSource V K Φ source' regs p') {exits : List K} (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (he : ptys S.entryLabel = .unit) (he' : ptys S'.entryLabel = .unit) {D : Fin exits.length → Ty α}
    (ann ann' : V → Option (Ty α))
    (hty : argsTypedD source exits regs ptys D ann = true) (hty' : argsTypedD source' exits regs ptys D ann' = true)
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
  ArgsSource.compiledRegionValidity_iff_choiceObs_proof hvis S S' hT hP hP' he he' ann ann' hty hty' accepted
    accepted' hg hg'

/-- **Compiled validity with an external entry argument.** For every entry
value and initial register values (`ρ`), and stores holding them at `p` and
the registers, the actual mutable runs have equal typed weak observations. -/
theorem EntrySource.compiledRegionValidity_iff_choiceObs (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} (S : EntrySource V K Φ source regs p)
    (S' : EntrySource V K Φ source' regs p) {exits : List K} (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P) {D : Fin exits.length → Ty α}
    (ann ann' : V → Option (Ty α))
    (hty : argsTypedD source exits regs ptys D ann = true) (hty' : argsTypedD source' exits regs ptys D ann' = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source').blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (accepted' : compile source' exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regs)),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
          (encEnv ρ i.val).map ULift.up = store ((entryIns p P regs).map Prod.fst)[i]) →
        (∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
          (encEnv ρ i.val).map ULift.up = store' ((entryIns p P regs).map Prod.fst)[i]) →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) :=
  EntrySource.compiledRegionValidity_iff_choiceObs_proof hvis S S' hT hP hP' P he he' ann ann' hty hty' accepted
    accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
