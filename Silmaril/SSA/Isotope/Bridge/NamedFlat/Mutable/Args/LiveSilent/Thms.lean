module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent

/-! # Compiled validity with selected live-outs and ranked silent rows

This composes #8322's source-typed selected live-outs with #8357's ranked
silent rows. A silent entry may branch straight to an ordered exit.

**The attachment preserves the silent fragment** (`LiveSilentSource.toAttach'`).
The live-out reads `attach names source` are values:
- they add no request, so one-request rows and silent rows stay
  (`Live/Thms`'s `oneRequest`/`callFree` facts);
- every jump target is unchanged (`targets_attachBody'`);
- labels and formals are unchanged.

Hence:
- the silent ranking holds on the live-out table (`LiveSilentSource.attach_rank'`);
- pure-entry admissibility holds: the entry rows are call-free and closed
  under silent targets (`LiveSilentSource.attach_entryRows'`);
- the entry is still `br L p`;
- the compiled live-out table meets #8357's value-code entry (prefix)
  certificate (`LiveSilentSource.attach_entry_cert'`). An exit jump of a
  silent row carries the record `(x₁, (…, (xₘ, ())))` of variables, which is
  value code.

**Typing from the source** (`LiveSilentSource.attach_typed'`). This is #8322's
derivation (`attach_typed_of'`), with no recheck of the transformed table:
- `argsTypedD` at the original signature;
- the exit invariant `liveInvD`. It also checks silent rows: their exits are
  external exits too;
- **the same-layout premise** `hsupp`: the source's own register support
  without `p` is already `regs`, in the live-out table's order.

`LiveSilentSource.compiled_hasType'` derives the compiled live-out table's
region typing, which the iff takes as a premise, from the same certificates.

**The iff** (`LiveSilentSource.compiledRegionValidity_iff_choiceObsLive`).
Compiled region validity of the two live-out tables at the exposed exit
signature `liveD exits D fields` holds iff `choiceObsLive` is equal:
- for every total choice, every value of the finite entry argument, every
  initial register packet, and matching stores;
- `choiceObsLive` is the typed weak observation of the original mutable runs,
  in which each exit carries its original payload and exactly the final
  values of the registers that exit selects. The final store is otherwise
  dropped.

**Not covered.** Unranked silent cycles, register supports that the live-out
reads reorder or extend (`hsupp`), and native RTL refinement.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach attachBody)
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

section Transport

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {F : Type}

omit [DecidableEq V] [DecidableEq K] in
/-- **The live-out reads keep every jump target.** -/
theorem targets_attachBody' (isExit : K → Bool) (names : K → List V) (b : CFG.Body V K F) :
    (attachBody isExit names b).targets = b.targets :=
  targets_attachBody isExit names b

variable {α : Type} {source : CFG V K F} {regs : List (V × Ty α)} {p : V} {rank : K → Nat} {E : K → Bool}
  {names : K → List V}

/-- **The live-out table is in #8357's fragment.** -/
noncomputable def LiveSilentSource.toAttach' (S : LiveSilentSource V K F source regs p rank E names) :
    SilentExitSource V K F (attach names source) regs p rank E :=
  S.toAttach

/-- **The same-layout case.** -/
noncomputable def SilentExitSource.toLive' (S : SilentExitSource V K F source regs p rank E)
    (hA : (CFG.Cyclic.Versioning.registers (attach names source)).filter (fun reg => decide (reg ≠ p)) =
      regs.map Prod.fst) :
    LiveSilentSource V K F source regs p rank E names :=
  S.toLive hA

/-- **The silent ranking survives the attachment.** -/
theorem LiveSilentSource.attach_rank' (S : LiveSilentSource V K F source regs p rank E names) :
    ∀ item ∈ (attach names source).blocks, item.2.body.callFree = true → ∀ ℓ ∈ item.2.body.targets,
      ∀ item' ∈ (attach names source).blocks, item'.1 = ℓ → item'.2.body.callFree = true →
        rank ℓ < rank item.1 :=
  S.toAttach.hrank

/-- **Pure-entry admissibility survives the attachment.** -/
theorem LiveSilentSource.attach_entryRows' (S : LiveSilentSource V K F source regs p rank E names) :
    (∀ item ∈ (attach names source).blocks, E item.1 = true → item.2.body.callFree = true ∧
      ∀ ℓ ∈ item.2.body.targets, ∀ item' ∈ (attach names source).blocks, item'.1 = ℓ →
        item'.2.body.callFree = true → E ℓ = true) ∧
    (attach names source).entry = .term (.br S.entryLabel (.var p)) :=
  ⟨S.toAttach.hE, S.toAttach.hentry⟩

end Transport

section Cert

variable {α Φ : Type} [HasTy Φ (Ty α)] {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

omit [HasTy Φ (Ty α)] in
/-- **The prefix certificate on the compiled live-out table.** -/
theorem LiveSilentSource.attach_entry_cert' {source : CFG V K Φ} {p : V} {rank : K → Nat} {E : K → Bool}
    {names : K → List V} {exits : List K} {P : Ty α} (S : LiveSilentSource V K Φ source regs p rank E names)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile (attach names source)).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile (attach names source) exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g) :
    Flat.valCode g.entry = true ∧
      ∀ t ∈ targets g.entry, Flat.opFree (g.block t) = true →
        E ((CFG.Cyclic.Versioning.compile (attach names source)).blocks[t]).1 = true :=
  S.toAttach.entry_cert' accepted

variable [DecidableEq α]

/-- **The live-out table's typing from the source**, under the same-layout
premise `hsupp`. -/
theorem attach_typed_of' {source : CFG V K Φ} {p : V} {exits : List K} {D : Fin exits.length → Ty α}
    {fields : K → List (V × Ty α)} {ptys : K → Ty α} {ann : V → Option (Ty α)}
    (hparam : ∀ item ∈ source.blocks, item.2.param = p)
    (hregsA : (CFG.Cyclic.Versioning.registers (attach (liveNames fields) source)).filter
      (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hsupp : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hty : argsTypedD source exits regs ptys D ann = true) (hinv : liveInvD source regs ptys fields ann = true) :
    argsTypedD (attach (liveNames fields) source) exits regs ptys (liveD exits D fields) ann = true :=
  attach_typed_of hparam hregsA hsupp hty hinv

theorem LiveSilentSource.attach_typed' {source : CFG V K Φ} {p : V} {rank : K → Nat} {E : K → Bool}
    {exits : List K} {D : Fin exits.length → Ty α} {fields : K → List (V × Ty α)} {ptys : K → Ty α}
    {ann : V → Option (Ty α)} (S : LiveSilentSource V K Φ source regs p rank E (liveNames fields))
    (hsupp : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hty : argsTypedD source exits regs ptys D ann = true) (hinv : liveInvD source regs ptys fields ann = true) :
    argsTypedD (attach (liveNames fields) source) exits regs ptys (liveD exits D fields) ann = true :=
  attach_typed_of S.hparam S.hregs hsupp hty hinv

/-- **The compiled live-out table is typed** at the exposed signature, from
the source certificates. -/
theorem LiveSilentSource.compiled_hasType' {source : CFG V K Φ} {p : V} {rank : K → Nat} {E : K → Bool}
    {exits : List K} {D : Fin exits.length → Ty α} {fields : K → List (V × Ty α)} {ptys : K → Ty α}
    {ann : V → Option (Ty α)} {P : Ty α} (S : LiveSilentSource V K Φ source regs p rank E (liveNames fields))
    (hsupp : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (he : ptys S.entryLabel = P) (hty : argsTypedD source exits regs ptys D ann = true)
    (hinv : liveInvD source regs ptys fields ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile (attach (liveNames fields) source)).blocks.length
      exits.length ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) source) exits
      (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g) :
    LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g.erase (List.ofFn (liveD exits D fields)) :=
  S.toAttach.compiled_hasType' he (attach_typed_of S.hparam S.hregs hsupp hty hinv) accepted

end Cert

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

/-- **Compiled validity with selected live-outs and ranked silent rows.** -/
theorem LiveSilentSource.compiledRegionValidity_iff_choiceObsLive (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    {exits : List K} {D : Fin exits.length → Ty α} (fields : K → List (V × Ty α))
    (S : LiveSilentSource V K Φ source regs p rank E (liveNames fields))
    (S' : LiveSilentSource V K Φ source' regs p rank' E' (liveNames fields))
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (ann ann' : V → Option (Ty α))
    (hsupp : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hsupp' : (CFG.Cyclic.Versioning.registers source').filter (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hty : argsTypedD source exits regs ptys D ann = true) (hty' : argsTypedD source' exits regs ptys D ann' = true)
    (hinv : liveInvD source regs ptys fields ann = true) (hinv' : liveInvD source' regs ptys fields ann' = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile (attach (liveNames fields) source)).blocks.length
      exits.length ((entryIns p P regs).map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile (attach (liveNames fields) source')).blocks.length
      exits.length ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) source) exits
      (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) source') exits
      (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g.erase (List.ofFn (liveD exits D fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g'.erase (List.ofFn (liveD exits D fields))) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regs)),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
          (encEnv ρ i.val).map ULift.up = store ((entryIns p P regs).map Prod.fst)[i]) →
        (∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
          (encEnv ρ i.val).map ULift.up = store' ((entryIns p P regs).map Prod.fst)[i]) →
        choiceObsLive pe ch source exits (liveNames fields) store (packedExitType (List.ofFn (liveD exits D fields))) =
          choiceObsLive pe ch source' exits (liveNames fields) store'
            (packedExitType (List.ofFn (liveD exits D fields))) :=
  LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_proof hvis fields S S' hT hP hP' P he he' ann ann'
    hsupp hsupp' hty hty' hinv hinv' accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
