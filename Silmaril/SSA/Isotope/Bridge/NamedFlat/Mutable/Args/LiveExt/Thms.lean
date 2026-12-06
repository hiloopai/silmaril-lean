module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveExt.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveExt

/-! # Live-out selections that add new registers

#8390 allows the live-out table's layout `regs` to be a permutation of the
source's layout `regsS`. Here `regs` is a permutation of `regsS ++ extra`.
The new registers `extra` are:
- selected at some exit;
- **untouched** by the source (`Untouched`): no read, write or binder
  anywhere, and not a formal;
- declared with a finite type;
- each given its own universally quantified initial input slot. No default
  value is invented.

**Typing by weakening.**
- `bodyTypedD_ext'`: extending the path environment with registers a body
  never mentions (`extCtx`) preserves its typing. Every jump check is
  transported along the extension.
- `attach_typed_ext'`: the live-out table's typing in layout `regs` is
  derived, without rechecking, from:
  - the source typed in its own layout `regsS`;
  - #8322's exit invariant for the **residual** selection
    (`oldFields extra fields`, the selection without the new registers);
  - each selected new register declared with its type (`hfx`).

  The side conditions for the new registers at the selected exits follow:
  since the source never touches them, they keep their declared types on
  every path. The formal is never new (`LiveSilentSource.formal_not_extra'`).

**Values by framing.**
- `run_frame'`: a run from a store with `x := c` is the run from the store
  with `x := c` in its result, for untouched `x`. This combines
  `bodyExec_frame'`, `step_frame'` and `iter_frame'` (ITree naturality and
  uniformity).
- `run_keeps'`, `choiceRunLive_keeps'`: every exit reads each new register
  from a final store that still holds its supplied initial value. So the
  new exit fields observe the supplied values.
- `storeMatches_sub'`: projecting the expanded entry packet back to the
  source layout recovers the old initial state.

**The iff** (`LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_ext`).
#8390's iff, with ranked silent entry rows, immediate exits, per-exit
live-outs and layout permutation, now also with new registers. `…_extS`
states it with entry packets in the expanded source layout
`regsS ++ extra`: the old inputs, then one input per new register.

**Not covered.** New registers that the source reads or writes (their
initial values would flow into the source), unranked silent cycles, and
native RTL refinement.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity isUC)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive)
open LambdaSSA.Semantics.Interaction (mapTree mapTransfer liftPrim)

universe w u v

section Typing

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

omit [DecidableEq K] in
/-- **Weakening a body's typing** with registers it never mentions. -/
theorem bodyTypedD_ext' {extra : List (V × Ty α)} {decl decl' : V → Option (Ty α)}
    (hD : ∀ x, extra.lookup x = none → decl' x = decl x) {J J' : TyCtx V α → K → Ty α → Bool}
    (hJ : ∀ Γ ℓ A, J Γ ℓ A = true → J' (extCtx extra Γ) ℓ A = true) (Γ : TyCtx V α) (b : CFG.Body V K Φ)
    (hN : ∀ x ∈ bodyNames b, extra.lookup x = none) (h : bodyTypedD decl J Γ b = true) :
    bodyTypedD decl' J' (extCtx extra Γ) b = true :=
  bodyTypedD_ext hD hJ Γ b hN h

omit [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
/-- An untouched register occurs nowhere in the source. -/
theorem untouched_spec' {g : CFG V K Φ} {x : V} (h : Untouched g x = true) :
    x ∉ bodyNames g.entry ∧ ∀ item ∈ g.blocks, item.2.param ≠ x ∧ x ∉ bodyNames item.2.body :=
  untouched_spec h

/-- **The live-out table's typing with new registers**, from the source
typing and the residual exit invariant. -/
theorem attach_typed_ext' {source : CFG V K Φ} {regs regsS extra : List (V × Ty α)} {p : V} {exits : List K}
    {D : Fin exits.length → Ty α} {fields : K → List (V × Ty α)} {ptys : K → Ty α} {ann : V → Option (Ty α)}
    (hparam : ∀ item ∈ source.blocks, item.2.param = p)
    (hregsA : (CFG.Cyclic.Versioning.registers (attach (liveNames fields) source)).filter
      (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hsuppS : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regsS.map Prod.fst)
    (hp : (regsS ++ extra).Perm regs) (hn : (regs.map Prod.fst).Nodup)
    (hU : ∀ x ∈ extra.map Prod.fst, Untouched source x = true)
    (hpx : extra.lookup p = none)
    (hfx : ∀ ℓ, ∀ e ∈ fields ℓ, e.1 ∈ extra.map Prod.fst → e ∈ extra)
    (hty : argsTypedD source exits regsS ptys D ann = true)
    (hinv : liveInvD source regsS ptys (oldFields extra fields) ann = true) :
    argsTypedD (attach (liveNames fields) source) exits regs ptys (liveD exits D fields) ann = true :=
  attach_typed_ext hparam hregsA hsuppS hp hn hU hpx hfx hty hinv

end Typing

section Frame

variable {V K : Type w} {F : Type} {M : Type w → Type u} {α : Type w} [Monad M] [DecidableEq V]

/-- **Framing a body**: a body that never mentions `x` runs the same with
`x := c`, and leaves it set. -/
theorem bodyExec_frame' (m : Model F M α) {R : Type w} (x : V) (c : α) (b : CFG.Body V K F)
    (j : K → α → (V → α) → M R) (σ : V → α) (h : x ∉ bodyNames b) :
    b.exec m j (upd σ x c) = b.exec m (fun ℓ a σ' => j ℓ a (upd σ' x c)) σ :=
  bodyExec_frame m x c b j σ h

/-- **Framing one table step.** -/
theorem step_frame' [LawfulMonad M] [DecidableEq K] (m : Model F M α) (blocks : List (K × CFG.Block V K F))
    (x : V) (c : α) (hB : ∀ item ∈ blocks, item.2.param ≠ x ∧ x ∉ bodyNames item.2.body)
    (t : CFG.Cyclic.Transfer V K α) :
    CFG.Cyclic.step m blocks (frameT x c t) = Sum.map (frameT x c) (frameT x c) <$> CFG.Cyclic.step m blocks t :=
  step_frame m blocks x c hB t

end Frame

/-- **Framing an iteration** (ITree naturality and uniformity). -/
theorem iter_frame' {E : Type u → Type u} {T : Type v} (f : T → Silmaril.Elgot.ITree.Tree E (T ⊕ T)) (h : T → T)
    (hf : ∀ t, f (h t) = Sum.map h h <$> f t) (t : T) :
    Silmaril.Elgot.iter f (h t) = h <$> Silmaril.Elgot.iter f t :=
  iter_frame f h hf t

section Run

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {F : Type} {E : Type u → Type u} {α : Type w}

/-- **Framing a whole run** at an untouched register. -/
theorem run_frame' (m : Model F (Silmaril.Elgot.ITree.Tree E) α) (g : CFG V K F) {x : V}
    (hU : Untouched g x = true) (c : α) (σ : V → α) :
    CFG.Cyclic.run m g (upd σ x c) = frameT x c <$> CFG.Cyclic.run m g σ :=
  run_frame m g hU c σ

/-- **Untouched registers keep their supplied values to every result.** -/
theorem run_keeps' (m : Model F (Silmaril.Elgot.ITree.Tree E) α) (g : CFG V K F) {x : V}
    (hU : Untouched g x = true) (σ : V → α) :
    CFG.Cyclic.run m g σ = frameT x (σ x) <$> CFG.Cyclic.run m g σ :=
  run_keeps m g hU σ

end Run

section Observe

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- **The new exit fields observe the supplied values.** -/
theorem choiceRunLive_keeps' (pe : ε) (ch : Choice α Φ) (g : CFG V K Φ) (exits : List K) (names : K → List V)
    {x : V} (hU : Untouched g x = true) (store : V → Value (ULift.{1} (RAtom α Φ))) :
    choiceRunLive pe ch g exits names store =
      mapTree (mapTransfer ULift.down)
        (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down (choicePrimitive pe ch))) g store >>= fun t =>
          pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs
            (CFG.Cyclic.LiveOut.project (treeModel (liftPrim ULift.up ULift.down (choicePrimitive pe ch))) names
              (frameT x (store x) t))))) :=
  choiceRunLive_keeps pe ch g exits names hU store

end Observe

section Packets

variable {V : Type 1} [DecidableEq V] {α Φ : Type} [DecidableEq α] [HasTy Φ (Ty α)]

omit [HasTy Φ (Ty α)] in
/-- **Projecting the expanded packet back recovers the old initial state.** -/
theorem storeMatches_sub' {L L' : List (V × Ty α)} (h : ∀ x ∈ L', x ∈ L) (ρ : BoundEnv (CVal α Φ) (regsβ L))
    (store : V → Value (ULift.{1} (RAtom α Φ))) (hm : StoreMatches L ρ store) :
    StoreMatches L' (permEnv L L' h ρ) store :=
  storeMatches_sub h ρ store hm

end Packets

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs regsS regsS' extra extra' : List (V × Ty α)}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] [DecidableEq α] in
/-- The shared formal is never a new register. -/
theorem LiveSilentSource.formal_not_extra' {source : CFG V K Φ} {p : V} {rank : K → Nat} {E : K → Bool}
    {names : K → List V} (S : LiveSilentSource V K Φ source regs p rank E names)
    (hU : ∀ x ∈ extra.map Prod.fst, Untouched source x = true) : extra.lookup p = none :=
  S.formal_not_extra hU

/-- **Compiled validity with new live-out registers**, in the live-out
table's layout. -/
theorem LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_ext (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    {exits : List K} {D : Fin exits.length → Ty α} (fields : K → List (V × Ty α))
    (S : LiveSilentSource V K Φ source regs p rank E (liveNames fields))
    (S' : LiveSilentSource V K Φ source' regs p rank' E' (liveNames fields))
    (hp : (regsS ++ extra).Perm regs) (hp' : (regsS' ++ extra').Perm regs)
    (hU : ∀ x ∈ extra.map Prod.fst, Untouched source x = true)
    (hU' : ∀ x ∈ extra'.map Prod.fst, Untouched source' x = true)
    (hfx : ∀ ℓ, ∀ e ∈ fields ℓ, e.1 ∈ extra.map Prod.fst → e ∈ extra)
    (hfx' : ∀ ℓ, ∀ e ∈ fields ℓ, e.1 ∈ extra'.map Prod.fst → e ∈ extra')
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (ann ann' : V → Option (Ty α))
    (hsuppS : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regsS.map Prod.fst)
    (hsuppS' : (CFG.Cyclic.Versioning.registers source').filter (fun reg => decide (reg ≠ p)) = regsS'.map Prod.fst)
    (hty : argsTypedD source exits regsS ptys D ann = true) (hty' : argsTypedD source' exits regsS' ptys D ann' = true)
    (hinv : liveInvD source regsS ptys (oldFields extra fields) ann = true)
    (hinv' : liveInvD source' regsS' ptys (oldFields extra' fields) ann' = true)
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
        StoreMatches (entryIns p P regs) ρ store → StoreMatches (entryIns p P regs) ρ store' →
        choiceObsLive pe ch source exits (liveNames fields) store (packedExitType (List.ofFn (liveD exits D fields))) =
          choiceObsLive pe ch source' exits (liveNames fields) store'
            (packedExitType (List.ofFn (liveD exits D fields))) :=
  LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_ext_proof hvis fields S S' hp hp' hU hU' hfx hfx' hT
    hP hP' P he he' ann ann' hsuppS hsuppS' hty hty' hinv hinv' accepted accepted' hg hg'

/-- **The same iff, with entry packets in the expanded source layout.** -/
theorem LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_extS (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    {exits : List K} {D : Fin exits.length → Ty α} (fields : K → List (V × Ty α))
    (S : LiveSilentSource V K Φ source regs p rank E (liveNames fields))
    (S' : LiveSilentSource V K Φ source' regs p rank' E' (liveNames fields))
    (hp : (regsS ++ extra).Perm regs) (hp' : (regsS' ++ extra').Perm regs)
    (hU : ∀ x ∈ extra.map Prod.fst, Untouched source x = true)
    (hU' : ∀ x ∈ extra'.map Prod.fst, Untouched source' x = true)
    (hfx : ∀ ℓ, ∀ e ∈ fields ℓ, e.1 ∈ extra.map Prod.fst → e ∈ extra)
    (hfx' : ∀ ℓ, ∀ e ∈ fields ℓ, e.1 ∈ extra'.map Prod.fst → e ∈ extra')
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (ann ann' : V → Option (Ty α))
    (hsuppS : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regsS.map Prod.fst)
    (hsuppS' : (CFG.Cyclic.Versioning.registers source').filter (fun reg => decide (reg ≠ p)) = regsS'.map Prod.fst)
    (hty : argsTypedD source exits regsS ptys D ann = true) (hty' : argsTypedD source' exits regsS' ptys D ann' = true)
    (hinv : liveInvD source regsS ptys (oldFields extra fields) ann = true)
    (hinv' : liveInvD source' regsS' ptys (oldFields extra' fields) ann' = true)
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
      ∀ ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P (regsS ++ extra))),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        StoreMatches (entryIns p P (regsS ++ extra)) ρ store →
        StoreMatches (entryIns p P (regsS ++ extra)) ρ store' →
        choiceObsLive pe ch source exits (liveNames fields) store (packedExitType (List.ofFn (liveD exits D fields))) =
          choiceObsLive pe ch source' exits (liveNames fields) store'
            (packedExitType (List.ofFn (liveD exits D fields))) :=
  LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_extS_proof hvis fields S S' hp hp' hU hU' hfx hfx' hT
    hP hP' P he he' ann ann' hsuppS hsuppS' hty hty' hinv hinv' accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
