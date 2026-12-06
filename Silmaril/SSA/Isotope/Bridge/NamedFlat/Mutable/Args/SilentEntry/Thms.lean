module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentEntry.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Silent.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.SilentEntry.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentEntry

/-! # Compiled validity with a ranked silent entry row

**Fragment** (`SilentEntrySource source regs p rank E`). #8332's
`SilentSource`, except that the entry `br L p` may jump to a silent block.
- The silent prefix from the entry runs through the entry rows `E`. They are
  call-free, jump only to block labels, and reach silent blocks only inside
  `E`.
- The ranking certifies termination. An unranked silent cycle is excluded.
- The external entry argument still varies over its finite type, and the
  initial register packet is the chosen input.

**Restriction.** On every path the silent entry prefix must reach a visible
block. A pure branch that chooses an ordered exit is excluded, because the SSA
converse needs a direct entry jump to a visible row.

**Transport to the compiled graph.**
- Elaborated call-free code is value code (`body_valCode'`). Code that jumps
  only to block labels jumps only to rows (`body_rowsOnly'`).
- So the compiled entry rows satisfy the flat entry certificate
  (`compile_entryRows'`), and so does the compiled entry
  `br L ((p, 0), (r₁, …))` (`SilentEntrySource.entry_cert'`).

**Derivable contraction** (`SilentEntrySource.contract_entry`). For every
valuation of the entry argument and the registers, the specialized compiled
graph is derivably equal to its ranked contraction entered by one jump
`br i v` to a visible row. The entry normalization follows pure unpacking,
register updates and a pure typed branch.

**The iff** (`SilentEntrySource.compiledRegionValidity_iff_choiceObs`).
Compiled validity holds iff the actual mutable RTL runs have equal typed weak
observations, for every entry value, initial register values and matching
stores. The final store is dropped.

**Not covered.** A silent prefix that exits, unranked silent cycles,
combination with live-outs, and native RTL refinement.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

section Transport

universe w

variable {V K : Type w} [DecidableEq V] {F : Type}

/-- **Elaborated call-free code is value code.** -/
theorem body_valCode' {labels : Nat} (index : K → Option (Fin labels)) {n : Nat} (names : Names V n)
    (β : CFG.Body V K F) (hc : β.callFree = true) {f : LambdaSSA.Flat F labels n} (h : body index names β = some f) :
    Flat.valCode f = true :=
  body_valCode index names β hc h

/-- **Elaborated code jumping only to block labels jumps only to rows.** -/
theorem body_rowsOnly' {nb ne : Nat} (index : K → Option (Fin (nb + ne))) {n : Nat} (names : Names V n)
    (β : CFG.Body V K F) (hi : ∀ ℓ ∈ β.targets, ∀ i, index ℓ = some i → i.val < nb)
    {f : LambdaSSA.Flat F (nb + ne) n} (h : body index names β = some f) : Flat.rowsOnly f = true :=
  body_rowsOnly index names β hi h

variable [DecidableEq K] {source : CFG V K F} {exits : List K} {n : Nat} {names : Fin n → V}
  {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}

/-- **The entry rows on the compiled graph.** -/
theorem compile_entryRows' {E : K → Bool}
    (hrow : ∀ item ∈ source.blocks, item.2.body.oneRequest = true ∨ item.2.body.callFree = true)
    (hE : ∀ item ∈ source.blocks, E item.1 = true → item.2.body.callFree = true ∧
      (∀ ℓ ∈ item.2.body.targets, ∃ item' ∈ source.blocks, item'.1 = ℓ) ∧
      ∀ ℓ ∈ item.2.body.targets, ∀ item' ∈ source.blocks, item'.1 = ℓ → item'.2.body.callFree = true →
        E ℓ = true)
    (accepted : compile source exits names = some g) :
    ∀ s, E ((CFG.Cyclic.Versioning.compile source).blocks[s]).1 = true →
      Flat.opFree (g.block s) = true ∧ Flat.valCode (g.block s) = true ∧ Flat.rowsOnly (g.block s) = true ∧
      ∀ t ∈ targets (g.block s), Flat.opFree (g.block t) = true →
        E ((CFG.Cyclic.Versioning.compile source).blocks[t]).1 = true :=
  compile_entryRows hrow hE accepted

end Transport

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

section Entry

variable {source : CFG V K Φ} {p : V} {rank : K → Nat} {E : K → Bool} {exits : List K} {ptys : K → Ty α}
  {P : Ty α} {D : Fin exits.length → Ty α} {ann : V → Option (Ty α)}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] [DecidableEq α] in
/-- **The entry certificate on the compiled graph.** -/
theorem SilentEntrySource.entry_cert' (S : SilentEntrySource V K Φ source regs p rank E)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g) :
    Flat.valCode g.entry = true ∧ Flat.rowsOnly g.entry = true ∧
      ∀ t ∈ targets g.entry, Flat.opFree (g.block t) = true →
        E ((CFG.Cyclic.Versioning.compile source).blocks[t]).1 = true :=
  S.entry_cert accepted

/-- **The derivable contraction with a silent entry**, per valuation. -/
theorem SilentEntrySource.contract_entry (S : SilentEntrySource V K Φ source regs p rank E)
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true) (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (he : ptys S.entryLabel = P) (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regs))) :
    ∃ (i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) (v : LetCase.LocallyNameless.Tm Empty Φ 0),
      (source.blocks[i.val]'(by have := i.isLt; simpa [CFG.Cyclic.Versioning.compile] using this)).2.body.oneRequest = true ∧ isVal v = true ∧
      LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
        (graphTm (g.bsubst (valσ (regsβ (entryIns p P regs)) ρ)) (argsR source regs ptys))
        (graphTm ⟨.br (Fin.castAdd exits.length i) v, ((g.bsubst (valσ (regsβ (entryIns p P regs)) ρ)).inlineRowsAll
          (silentOrder (g.bsubst (valσ (regsβ (entryIns p P regs)) ρ))
            fun j => rank ((CFG.Cyclic.Versioning.compile source).blocks[j]).1)).block⟩ (argsR source regs ptys))
        (packedExitType (List.ofFn D)) :=
  S.contract_entry_proof hT hP he hty accepted ρ

end Entry

/-- **Compiled validity with a ranked silent entry.** -/
theorem SilentEntrySource.compiledRegionValidity_iff_choiceObs (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    (S : SilentEntrySource V K Φ source regs p rank E) (S' : SilentEntrySource V K Φ source' regs p rank' E')
    {exits : List K} (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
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
  SilentEntrySource.compiledRegionValidity_iff_choiceObs_proof hvis S S' hT hP hP' P he he' ann ann' hty hty'
    accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
