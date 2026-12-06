module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Silent.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Silent.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Silent

/-! # Compiled validity with ranked silent forwarding rows

**Fragment** (`SilentSource source regs p rank`).
- #8306's shape: one shared formal `p`, and the ordered, duplicate-free
  register layout `regs` as the register support without `p`.
- Each block is visible (one request, then a call-free rest) or silent
  (call-free). Silent blocks forward their argument and, through the
  versioner's packets, every current register value. They may unpack and
  compute with pure operands, and they may write registers.
- **Termination certificate**: a silent block jumps only to visible blocks,
  exits, and silent blocks of strictly smaller `rank`. A silent cycle has no
  rank, so it is never treated as terminating.
- The external entry `br L p` jumps to a visible block, so every finite entry
  value is covered. The final store is dropped.

**Transport to the compiled graph.**
- Versioned rows keep their jump labels (`compileBlock_targets'`). Elaborated
  targets come from source jump labels (`body_targets'`).
- A versioned silent row is call-free (`compileBlock_callFree'`), so its
  elaboration is operation-free. Visible rows are prefixed one-request, as
  in #8237. So every compiled row is silent or prefixed one-request
  (`compile_rows'`).
- The ranking is read off each row's source label (`compile_rank'`).

**Derivable contraction** (`SilentSource.contract_equiv`). For each capture
valuation, the specialized compiled graph's silent rows inline away, highest
rank first, by a LetIter derivation (the flat `silent_contract_equiv'`).

**Observation preservation** (`SilentSource.choiceObs_contract`). For each
valuation, matching store and total choice, the typed weak observations of
the actual mutable RTL run are those of the contracted graph.

**The iff** (`SilentSource.compiledRegionValidity_iff_choiceObs`). The flat
open converse with ranked silent rows
(`Witness.regionValidity_iff_obs_reparam_silent`) is applied with #8306's
typing witness and per-row packet retractions. Compiled validity holds iff
the actual mutable runs have equal typed weak observations, for every entry
value and initial register values.

**Not covered.**
- Silent cycles, which have no ranking.
- A silent entry: the entry must jump to a visible block.
- Combination with live-outs. The live-out layout-order limitation of #8322
  is unchanged.
- Native RTL refinement.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Region (packedExitType packedExitValue)
open LambdaSSA.Semantics.Interaction (Event region)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive obs)

section Transport

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {Φ : Type}

/-- **A versioned row keeps its block's jump labels.** -/
theorem compileBlock_targets' (graph : CFG V K Φ) (b : CFG.Block V K Φ) :
    (CFG.Cyclic.Versioning.compileBlock graph b).body.targets = b.body.targets :=
  compileBlock_targets graph b

/-- **A versioned silent row is call-free.** -/
theorem compileBlock_callFree' (graph : CFG V K Φ) (b : CFG.Block V K Φ) (h : b.body.callFree = true) :
    (CFG.Cyclic.Versioning.compileBlock graph b).body.callFree = true :=
  compileBlock_callFree graph b h

omit [DecidableEq K] in
/-- **Elaborated jump targets come from source jump labels.** -/
theorem body_targets' {nb ne : Nat} (index : K → Option (Fin (nb + ne))) {n : Nat} (names : Names V n)
    (β : CFG.Body V K Φ) {f : LambdaSSA.Flat Φ (nb + ne) n} (h : body index names β = some f) :
    ∀ t ∈ targets f, ∃ ℓ ∈ β.targets, ∃ i, index ℓ = some i ∧ i.val = t.val :=
  body_targets index names β h

variable {source : CFG V K Φ} {exits : List K} {n : Nat} {names : Fin n → V}
  {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}

/-- **Every compiled row is silent or prefixed one-request.** -/
theorem compile_rows' (hrow : ∀ item ∈ source.blocks, item.2.body.oneRequest = true ∨ item.2.body.callFree = true)
    (accepted : compile source exits names = some g) (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    Flat.opFree (g.block j) = true ∨ prefixOneRequest (g.block j) = true :=
  (compile_rows hrow accepted j).imp And.left And.left

/-- **The source ranking transports to the compiled rows.** -/
theorem compile_rank' (rank : K → Nat)
    (hrow : ∀ item ∈ source.blocks, item.2.body.oneRequest = true ∨ item.2.body.callFree = true)
    (hrank : ∀ item ∈ source.blocks, item.2.body.callFree = true → ∀ ℓ ∈ item.2.body.targets,
      ∀ item' ∈ source.blocks, item'.1 = ℓ → item'.2.body.callFree = true → rank ℓ < rank item.1)
    (accepted : compile source exits names = some g) :
    ∀ j, Flat.opFree (g.block j) = true → ∀ t ∈ targets (g.block j), Flat.opFree (g.block t) = true →
      rank ((CFG.Cyclic.Versioning.compile source).blocks[t]).1 < rank ((CFG.Cyclic.Versioning.compile source).blocks[j]).1 :=
  compile_rank rank hrow hrank accepted

end Transport

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

section Contract

variable {source : CFG V K Φ} {p : V} {rank : K → Nat} {exits : List K} {ptys : K → Ty α} {P : Ty α}
  {D : Fin exits.length → Ty α} {ann : V → Option (Ty α)}

/-- **The derivable contraction of the compiled graph**, per valuation. -/
theorem SilentSource.contract_equiv (S : SilentSource V K Φ source regs p rank)
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true) (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (he : ptys S.entryLabel = P) (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regs))) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (graphTm (g.bsubst (valσ (regsβ (entryIns p P regs)) ρ)) (argsR source regs ptys))
      (graphTm ((g.bsubst (valσ (regsβ (entryIns p P regs)) ρ)).inlineRowsAll
        (silentOrder (g.bsubst (valσ (regsβ (entryIns p P regs)) ρ))
          fun j => rank ((CFG.Cyclic.Versioning.compile source).blocks[j]).1)) (argsR source regs ptys))
      (packedExitType (List.ofFn D)) :=
  S.contract_equiv_proof hT hP he hty accepted ρ

/-- **Contraction preserves the actual mutable observations.** -/
theorem SilentSource.choiceObs_contract (S : SilentSource V K Φ source regs p rank)
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true) (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (he : ptys S.entryLabel = P) (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regs))) {ch : Choice α Φ} (htot : ChoiceTotal pe ch)
    (store : V → Value (ULift.{1} (RAtom α Φ)))
    (hs : ∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
      (encEnv ρ i.val).map ULift.up = store ((entryIns p P regs).map Prod.fst)[i]) :
    choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv (LambdaSSA.Acyclic.FlatLetCase.env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
          ((g.bsubst (valσ (regsβ (entryIns p P regs)) ρ)).inlineRowsAll
            (silentOrder (g.bsubst (valσ (regsβ (entryIns p P regs)) ρ))
              fun j => rank ((CFG.Cyclic.Versioning.compile source).blocks[j]).1)).erase >>=
          fun out => pure (packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ)))) :=
  S.choiceObs_contract_proof hT hP he hty accepted ρ htot store hs

end Contract

/-- **Compiled validity with ranked silent forwarding rows.** -/
theorem SilentSource.compiledRegionValidity_iff_choiceObs (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} (S : SilentSource V K Φ source regs p rank)
    (S' : SilentSource V K Φ source' regs p rank') {exits : List K} (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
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
  SilentSource.compiledRegionValidity_iff_choiceObs_proof hvis S S' hT hP hP' P he he' ann ann' hty hty' accepted
    accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
