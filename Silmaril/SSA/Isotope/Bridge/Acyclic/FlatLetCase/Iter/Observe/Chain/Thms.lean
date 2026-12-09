module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Thms
public import Silmaril.SSA.Isotope.LetIter.Regroup.Chain.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain

/-! # Batched one-request phase chains: reflection from whole-run observations

This file composes phase splitting (#7888) with the constructed quotient
(#7831).

**Fragment.** Every assumption is explicit:
- *Visible signature*: no declared-pure primitives at `pe` (`hvis`), so
  every primitive call is a visible request. Pure primitives stay
  excluded.
- *Closed programs*: no free variables (`Ctx.nil`, names `Empty`), and
  each phase reads only its own input. Captures stay excluded; captured
  data must be carried in the intermediate types.
- *Enumeration states*: the loop state `S` (`hS`) and every intermediate
  type `Mᵢ` (`PChain.Enum`) are enumeration types. Exit values may be of
  any type.
- *Phase witnesses*: each phase is loop-free LetCase code with an exact
  derivation. Every run of it, from every input and in every choice
  model, is one visible request followed by a pure exit-or-next result
  (`PhaseOneStep`, `PChain.Steps`). So every phase makes exactly one
  request. A silent phase or transition (zero requests) is excluded, as
  is a phase with two requests; such code must first be cut into
  one-request phases.
- *Start*: the start term denotes a fixed state value.
- The batched body is the embedded chain's `batch` (#7888). It runs all
  phases of one iteration; any phase may exit. Chains of different
  lengths may be compared.

**Theorems.**
- `split_oneStep`: the phase-split body is the embedding of explicit
  LetCase code (`embed b = (pc.toChain q).split`). Its run is
  `oneStep req K` on the split state `pc.state S`. The proof is
  compositional: the split body is built from per-phase pieces that
  re-tag the continuation (`inl`/`inr`) and dispatch on the state's tag
  (a pure case on the newest slot). Their runs are computed from the phase
  witnesses alone; `OneStep` of the whole split body is not assumed.
- `batched_abortEquiv_iff_obsRuns`: two batched loops are LetIter
  `AbortEquiv` iff their raw whole-run observations agree (`ObsRuns`). No
  state maps or dispatcher are supplied.
  - `→` is soundness (#7708).
  - `←` moves the observations across phase splitting
    (`Chain.regroup_abortEquiv` with soundness on each side), applies
    #7831's constructed quotient to the split loops, and composes back.

**Not claimed.**
- Arbitrary finite-state cyclic CFGs.
- Bodies whose request structure is not a chain of one-request phases
  (branching between phases is limited to the exit-or-next tag).
- Pure tests via declared-pure primitives, silent cycles, captures and
  non-enumeration states.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PChain

open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent choiceModel mrun)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {B : Ty α}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- **The split body is a one-request step**, derived from the phase witnesses. -/
theorem split_oneStep {S L : Ty α} {q : LTm 1} (pc : PChain α Φ B S L)
    (dq : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L) q (.coprod B S)) (hs : pc.Steps pe)
    (hq : PhaseOneStep pe dq) :
    ∃ (b : LTm 1) (db : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (pc.state S)) b (.coprod B (pc.state S)))
      (req : CVal α Φ (pc.state S) → CCall α Φ)
      (K : CVal α Φ (pc.state S) → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ (pc.state S)),
      Morphism.CaseIter.embed b = (pc.toChain q).split (.bv 0) ∧
        ∀ ch s, mrun (choiceModel pe ch) db (env₀.snoc s) = oneStep req K s :=
  split_oneStep_proof pc dq hs hq

/-- The split state of an enumeration chain is an enumeration type. -/
theorem state_isEnum {A L : Ty α} (pc : PChain α Φ B A L) (hE : pc.Enum) {X : Ty α} (hX : IsEnum X) :
    IsEnum (pc.state X) :=
  enum_state pc hE hX

/-- **Reflection for batched one-request phase chains.** -/
theorem batched_abortEquiv_iff_obsRuns [DecidableEq α] (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {S S' L L' : Ty α} (hS : IsEnum S) (hS' : IsEnum S')
    (pc : PChain α Φ B S L) (pc' : PChain α Φ B S' L') (hE : pc.Enum) (hE' : pc'.Enum)
    {q q' : LTm 1} (dq : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L) q (.coprod B S))
    (dq' : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L') q' (.coprod B S'))
    (hs : pc.Steps pe) (hq : PhaseOneStep pe dq) (hs' : pc'.Steps pe) (hq' : PhaseOneStep pe dq')
    {a a' : LTm 0} (da : LDer BoundCtx.nil a S) (da' : LDer BoundCtx.nil a' S')
    {s₀ : CVal α Φ S} {s₀' : CVal α Φ S'}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure s₀) (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure s₀') :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed a) ((pc.toChain q).batch (.bv 0)))
      (.iter (Morphism.CaseIter.embed a') ((pc'.toChain q').batch (.bv 0))) B ↔
    ObsRuns pe BoundCtx.nil
      (.iter (Morphism.CaseIter.embed a) ((pc.toChain q).batch (.bv 0)))
      (.iter (Morphism.CaseIter.embed a') ((pc'.toChain q').batch (.bv 0))) B :=
  batched_abortEquiv_iff_obsRuns_proof hvis hS hS' pc pc' hE hE' dq dq' hs hq hs' hq' da da' ha ha'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PChain
