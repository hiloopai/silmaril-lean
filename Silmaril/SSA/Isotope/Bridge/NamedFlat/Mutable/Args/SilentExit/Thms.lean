module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentEntry.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.SilentExit.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit

/-! # Compiled validity with a silent entry that may exit immediately

**Fragment** (`SilentExitSource source regs p rank E`). #8344's
`SilentEntrySource`, except that the entry rows `E` may jump to ordered exits.
A pure typed branch of the silent prefix can therefore choose an immediate
exit, with its payload, or a visible block. The external entry argument still
varies over its finite type, and the initial register packet is the chosen
input.

**Transport.** Elaborated call-free code is value code (#8344's
`body_valCode'`), so the compiled entry rows and the compiled entry meet the
value-code certificate (`compile_entryRowsX'`, `SilentExitSource.entry_cert'`).

**The iff** (`SilentExitSource.compiledRegionValidity_iff_choiceObs`). The
flat converse with immediate exits
(`Witness.regionValidity_iff_obs_reparam_silentExit`) handles each valuation
as follows:
- visible / visible: as in #8344;
- exit / exit: by the zero-request root, the label and payload must agree;
- exit / visible: the observations differ, so validity is impossible, by
  soundness.

Compiled validity holds iff the actual mutable RTL runs have equal typed weak
observations, for every entry value, initial register values and matching
stores. The final store is dropped.

`SilentExitSource.witness'` is the compiled graph's typing witness, and
`SilentExitSource.compiled_hasType'` the compiled graph's region typing,
which the iff takes as a premise, is derived from the typed source.

**Not covered.** Unranked silent cycles, combination with live-outs, and
native RTL refinement.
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

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {F : Type} {source : CFG V K F} {exits : List K} {n : Nat}
  {names : Fin n → V}
  {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}

/-- **The entry rows on the compiled graph**, value code. -/
theorem compile_entryRowsX' {E : K → Bool}
    (hrow : ∀ item ∈ source.blocks, item.2.body.oneRequest = true ∨ item.2.body.callFree = true)
    (hE : ∀ item ∈ source.blocks, E item.1 = true → item.2.body.callFree = true ∧
      ∀ ℓ ∈ item.2.body.targets, ∀ item' ∈ source.blocks, item'.1 = ℓ → item'.2.body.callFree = true →
        E ℓ = true)
    (accepted : compile source exits names = some g) :
    ∀ s, E ((CFG.Cyclic.Versioning.compile source).blocks[s]).1 = true →
      Flat.opFree (g.block s) = true ∧ Flat.valCode (g.block s) = true ∧
      ∀ t ∈ targets (g.block s), Flat.opFree (g.block t) = true →
        E ((CFG.Cyclic.Versioning.compile source).blocks[t]).1 = true :=
  compile_entryRowsX hrow hE accepted

end Transport

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] [DecidableEq α] in
/-- **The entry certificate on the compiled graph**, value code. -/
theorem SilentExitSource.entry_cert' {source : CFG V K Φ} {p : V} {rank : K → Nat} {E : K → Bool}
    {exits : List K} {P : Ty α} (S : SilentExitSource V K Φ source regs p rank E)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g) :
    Flat.valCode g.entry = true ∧
      ∀ t ∈ targets g.entry, Flat.opFree (g.block t) = true →
        E ((CFG.Cyclic.Versioning.compile source).blocks[t]).1 = true :=
  S.entry_cert accepted

/-- **The typing witness of the compiled graph**, from the typed source. -/
noncomputable def SilentExitSource.witness' {source : CFG V K Φ} {p : V} {rank : K → Nat} {E : K → Bool}
    {exits : List K} {ptys : K → Ty α} {D : Fin exits.length → Ty α} {ann : V → Option (Ty α)} {P : Ty α}
    (S : SilentExitSource V K Φ source regs p rank E) (he : ptys S.entryLabel = P)
    (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g) :
    Witness g (regsβ (entryIns p P regs)) (argsR source regs ptys) D :=
  S.witness he hty accepted

omit [HasEff Φ ε] in
/-- **The compiled graph is typed**, from the typed source: the region typing
the iff needs always exists. -/
theorem SilentExitSource.compiled_hasType' {source : CFG V K Φ} {p : V} {rank : K → Nat} {E : K → Bool}
    {exits : List K} {ptys : K → Ty α} {D : Fin exits.length → Ty α} {ann : V → Option (Ty α)} {P : Ty α}
    (S : SilentExitSource V K Φ source regs p rank E) (he : ptys S.entryLabel = P)
    (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g) :
    LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g.erase (List.ofFn D) :=
  LambdaSSA.FiniteCFG.HasType.erase (S.witness he hty accepted).typed

/-- **Compiled validity with a silent entry that may exit immediately.** -/
theorem SilentExitSource.compiledRegionValidity_iff_choiceObs (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    (S : SilentExitSource V K Φ source regs p rank E) (S' : SilentExitSource V K Φ source' regs p rank' E')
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
  SilentExitSource.compiledRegionValidity_iff_choiceObs_proof hvis S S' hT hP hP' P he he' ann ann' hty hty'
    accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
