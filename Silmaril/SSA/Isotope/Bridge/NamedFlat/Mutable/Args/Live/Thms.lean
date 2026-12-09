module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live

/-! # Compiled validity with selected live-outs

This composes #8209's live-out exit payloads (`LiveOut.attach`,
`LiveOut.project`, `LiveOut.run_project`) with #8306's typed finite-packet
iff for an external entry argument and several registers.

**Transport from the source** (`LiveSource.toEntry`). The live-out table
`attach names source` satisfies the external-entry layout:
- its rows are one-request rows (`oneRequestBlocks_attach'`): the live-out
  reads are values, so they add no requests;
- it has the same rows, labels and formals (`mem_attach'`);
- its entry is the source's `br L p`, since `L` is a block label.

**Observations** (`choiceObs_attach'`). The typed weak observations of the
live-out table's actual run are `choiceObsLive`: the original mutable run,
with each exit's payload replaced by the original payload and the selected
final values (`LiveOut.run_project`). `obs` drops the final store. By
`obs_project_congr'`, the observed exit depends only on its label, its
original payload and the selected final values, so unselected registers are
not observed.

**The iff** (`LiveSource.compiledRegionValidity_iff_choiceObsLive`). Take two
sources with the same layout, selection and exposed exit signature
`liveD exits D fields`. Exit `i` keeps its index and has type
`D i × (T₁ × (… × (Tₘ × unit)))`, with the original payload and the register
tuple as separate components. Compiled region validity of the live-out
tables holds iff, for every total choice, every entry value and initial
register values, and stores holding them, the live-out observations of the
actual mutable runs are equal.

**The typing certificate** (`LiveSource.attach_typed'`). The live-out
table's typing at the exposed signature is derived, without rechecking the
transformed table, from:
- a typed source, `argsTypedD` at the original signature;
- the exit invariant `liveInvD`: in the path environment threaded through
  `let`, `let₂` and `case`, every selected register is definitely initialized
  with its declared exposed type at each external exit;
- `hsupp`: the source's own register support without `p` is already `regs`,
  in the same order as the live-out table's (`LiveSource.hregs`). The
  live-out reads add no register and do not reorder the support. This is the
  layout the typed source's internal packets already use.

The derivation has three parts:
- typed packing: `valTy_reads'` says the record `reads xs` has the packet
  type `packTyOf Γ xs`;
- `bodyTypedD_attach'`: typing an attached body is exactly typing the source
  body with the exit check lifted to `A × R`;
- `argsLabelTy_eq'`: label types depend only on labels, which `attach`
  keeps.

A register rebound to another type fails the invariant only at exits that
select it. `LiveSource.compiledRegionValidity_iff_choiceObsLive_src` is the
iff with these source certificates. The directly checked form
(`LiveSource.compiledRegionValidity_iff_choiceObsLive`) is kept.

`attach_typed_of` (in the proof module, restated as `attach_typed_of'` in
`LiveSilent/Thms`) is the same derivation from just the shared formal and the
two support equations. `LiveSilent/Thms` uses it with ranked silent rows.

**Not covered here.** Silent forwarding (see `LiveSilent/Thms`), aliases and
native RTL refinement.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach project)
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

section Transport

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {F : Type}

omit [DecidableEq V] in
/-- **One-request rows survive the live-out reads.** -/
theorem oneRequestBlocks_attach' (names : K → List V) (g : CFG V K F) :
    (attach names g).oneRequestBlocks = g.oneRequestBlocks :=
  oneRequestBlocks_attach names g

omit [DecidableEq V] in
/-- Every row of the live-out table is a source row with the same label and
formal. -/
theorem mem_attach' (names : K → List V) (g : CFG V K F) {item : K × CFG.Block V K F}
    (h : item ∈ (attach names g).blocks) : ∃ item' ∈ g.blocks, item'.1 = item.1 ∧ item'.2.param = item.2.param :=
  mem_attach names g h

omit [DecidableEq V] [DecidableEq K] in
/-- **Unselected registers are not observed.** -/
theorem obs_project_congr' {M : Type w → Type w} {α : Type w} (m : Model F M α)
    (names : K → List V) {t t' : CFG.Cyclic.Transfer V K α} (h₁ : t.1 = t'.1) (h₂ : t.2.1 = t'.2.1)
    (h₃ : ∀ x ∈ names t.1, t.2.2 x = t'.2.2 x) :
    Silmaril.SSA.LambdaRTL.obs (project m names t) = Silmaril.SSA.LambdaRTL.obs (project m names t') :=
  obs_project_congr m names h₁ h₂ h₃

end Transport

section Typing

open CFG.Cyclic.LiveOut (reads attachBody)

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

omit [DecidableEq V] [DecidableEq K] [DecidableEq α] in
/-- **Typed packing.** -/
theorem valTy_reads' (Γ : TyCtx V α) (xs : List V) : valTy Γ (reads xs) = packTyOf Γ xs :=
  valTy_reads Γ xs

omit [DecidableEq K] in
/-- **The live-out reads preserve typing exactly.** -/
theorem bodyTypedD_attach' (isExit : K → Bool) (names : K → List V) (J : TyCtx V α → K → Ty α → Bool)
    (decl : V → Option (Ty α)) (Γ : TyCtx V α) (b : CFG.Body V K Φ) :
    bodyTypedD decl J Γ (attachBody isExit names b) = bodyTypedD decl (attachJump isExit names J) Γ b :=
  bodyTypedD_attach isExit names J decl Γ b

omit [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **Label types, by labels.** -/
theorem argsLabelTy_eq' (g : CFG V K Φ) (exits : List K) (regs : List (V × Ty α)) (ptys : K → Ty α)
    (D : Fin exits.length → Ty α) (ℓ : K) :
    argsLabelTy g exits regs ptys D ℓ =
      if (g.blocks.lookup ℓ).isSome then some (argRowTy (ptys ℓ) (regs.map Prod.snd))
      else (exits.findFinIdx? fun e => ℓ == e).map D :=
  argsLabelTy_eq g exits regs ptys D ℓ

/-- **The live-out table's typing from a typed source and the exit
invariant**, without rechecking the transformed table. -/
theorem LiveSource.attach_typed' {source : CFG V K Φ} {regs : List (V × Ty α)} {p : V} {exits : List K}
    {D : Fin exits.length → Ty α} {fields : K → List (V × Ty α)} {ptys : K → Ty α} {ann : V → Option (Ty α)}
    (S : LiveSource V K Φ source regs p (liveNames fields))
    (hsupp : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hty : argsTypedD source exits regs ptys D ann = true) (hinv : liveInvD source regs ptys fields ann = true) :
    argsTypedD (attach (liveNames fields) source) exits regs ptys (liveD exits D fields) ann = true :=
  S.attach_typed hsupp hty hinv

end Typing

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- **The live-out table's observations are the live-out observations of the
original run.** -/
theorem choiceObs_attach' (ch : Choice α Φ) (graph : CFG V K Φ) (exits : List K) (names : K → List V)
    (store : V → Value (ULift.{1} (RAtom α Φ))) (D : Ty α) :
    choiceObs pe ch (attach names graph) exits store D = choiceObsLive pe ch graph exits names store D :=
  choiceObs_attach pe ch graph exits names store D

variable [DecidableEq α] {regs : List (V × Ty α)}

/-- **Compiled validity with selected live-outs.** -/
theorem LiveSource.compiledRegionValidity_iff_choiceObsLive (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {exits : List K} {D : Fin exits.length → Ty α}
    (fields : K → List (V × Ty α))
    (S : LiveSource V K Φ source regs p (liveNames fields)) (S' : LiveSource V K Φ source' regs p (liveNames fields))
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (ann ann' : V → Option (Ty α))
    (hty : argsTypedD (attach (liveNames fields) source) exits regs ptys (liveD exits D fields) ann = true)
    (hty' : argsTypedD (attach (liveNames fields) source') exits regs ptys (liveD exits D fields) ann' = true)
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
  LiveSource.compiledRegionValidity_iff_choiceObsLive_proof hvis fields S S' hT hP hP' P he he' ann ann' hty hty'
    accepted accepted' hg hg'

/-- **Compiled validity with selected live-outs, from source certificates**:
typed sources at the original signature and the exit invariant. -/
theorem LiveSource.compiledRegionValidity_iff_choiceObsLive_src (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {exits : List K} {D : Fin exits.length → Ty α}
    (fields : K → List (V × Ty α))
    (S : LiveSource V K Φ source regs p (liveNames fields)) (S' : LiveSource V K Φ source' regs p (liveNames fields))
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
  LiveSource.compiledRegionValidity_iff_choiceObsLive hvis fields S S' hT hP hP' P he he' ann ann'
    (S.attach_typed hsupp hty hinv) (S'.attach_typed hsupp' hty' hinv') accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
