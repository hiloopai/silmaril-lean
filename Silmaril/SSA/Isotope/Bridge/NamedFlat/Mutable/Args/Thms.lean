module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args

/-! # Compiled validity with finite block arguments and several registers

**Fragment** (`ArgsSource source regs p`).
- Each label `ℓ` has a finite argument type `ptys ℓ`, built from `unit` and
  `+`.
- Every block's formal is the same name `p`, which is not a register.
- The versioner's register support without `p` is exactly the fixed ordered
  layout `regs`, of pairwise distinct registers.
- Rows are fully visible one-request rows, and the final store is dropped.
- The entry is the fixed literal `br L ()`, with `ptys L = unit`. An entry
  argument read from outside is not covered: it would need an
  external-context API.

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

**The iff** (`ArgsSource.compiledRegionValidity_iff_choiceObs`). Each row's
true packet is normalized to a finite enumeration by
`argNorm_nonempty'`: `ptys ℓ × packL Ts ⇄ ptys ℓ ⊗ enumL Ts`. The open
converse is applied with these per-row retractions and the `k` initial
register values as enumeration captures. Then compiled region validity holds
iff the actual mutable RTL runs have equal typed weak observations, for
every total choice, every initial valuation, and stores holding it at the
registers.

**Not covered.** Entry arguments from outside, distinct block formals,
aliases, live-outs, silent forwarding, `empty` types, and native RTL
refinement.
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

end Rows

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

/-- **Compiled validity with finite block arguments and several internal
registers.** -/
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

end Silmaril.Isotope.Bridge.NamedFlat
