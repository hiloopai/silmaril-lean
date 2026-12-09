module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe

/-! # A scoped observational converse for named RTL tables

**Observations.** `choiceObs` reads the actual mutable named RTL run
(`CFG.Cyclic.run`) under each choice primitive, lifted to the RTL universe
and lowered back. It records typed weak histories (`RawChoice.obs`) with a
packed exit. `choiceRun_eq'` shows the lowered run is the elaborated graph's
region run, which composes `run_lower'` with `run_tree`.

**Validity.** The validity notion is *compiled region validity*: repaired
validity (`RepairedRegionValidity`, #7686) of the `.cfg` regions produced
by `NamedFlat.elaborate`. No independent native RTL validity or
categorical RTL model is used or claimed.

**Theorem** (`compiledRegionValidity_iff_choiceObs`). Two named RTL tables
over registers and labels in `Type 1` satisfy the following:
- the opcodes form a fully visible signature;
- both are accepted by `elaborate` with a shared exit list and no captures;
- both are packet-closed;
- every block is `x := f(a); β` with a call-free rest (`oneRequestBlocks`,
  #7939);
- the elaborated graphs are typed (`Witness`) with enumeration block
  parameters;
- each entry jumps to a block with a fixed-value argument.

Then their compiled regions are valid iff their actual RTL runs have equal
typed weak observations under every total choice, from any initial
register stores. The proof uses #7939's source block certificate, the
syntactic per-block witness and #7926's converse.

**With captures** (`compiledRegionValidity_iff_choiceObs_open`). Take
tables elaborated with injective capture registers whose types are
enumerations. Compiled region validity holds iff, for every total choice
and every valuation of the captures, the actual RTL runs from any initial
stores holding that valuation (encoded and lifted) at the captured
registers have equal typed weak observations. This composes
`run_lower_inputs'` with the open SSA converse
`Witness.regionValidity_iff_obs_open`. Packet closure means only the entry
reads captured registers; blocks read only their parameter.

**Excluded.**
- Non-enumeration captures and non-injective capture names.
- Tables whose blocks are not one-request.
- Mixed pure signatures.
- Non-enumeration block parameters.
- RTL equivalence or refinement beyond this compiled validity.
- Unrestricted CFGs.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Semantics.Interaction (region)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- The lowered actual RTL run is the elaborated graph's region run. -/
theorem choiceRun_eq' (ch : Choice α Φ) (graph : CFG V K Φ) (exits : List K)
    {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length 0}
    (accepted : elaborate graph exits Fin.elim0 = some g) (closed : CFG.Cyclic.RoundTrip.PacketClosed graph)
    (store : V → Value (ULift.{1} (RAtom α Φ))) (env : LambdaSSA.Semantics.Env (RAtom α Φ)) :
    choiceRun pe ch graph exits store = region (choicePrimitive pe ch) env g.erase :=
  choiceRun_eq ch graph exits accepted closed store env

variable [DecidableEq α]

/-- **Compiled region validity of one-request RTL tables is equality of
their actual runs' typed weak observations.** -/
theorem compiledRegionValidity_iff_choiceObs (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (graph graph' : CFG V K Φ) (exits : List K)
    {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length 0}
    {g' : LambdaSSA.FiniteCFG Φ graph'.blocks.length exits.length 0}
    (accepted : elaborate graph exits Fin.elim0 = some g) (accepted' : elaborate graph' exits Fin.elim0 = some g')
    (closed : CFG.Cyclic.RoundTrip.PacketClosed graph) (closed' : CFG.Cyclic.RoundTrip.PacketClosed graph')
    (hone : graph.oneRequestBlocks = true) (hone' : graph'.oneRequestBlocks = true)
    {R : Fin graph.blocks.length → Ty α} {R' : Fin graph'.blocks.length → Ty α} {D : Fin exits.length → Ty α}
    (w : Witness g BoundCtx.nil R D) (w' : Witness g' BoundCtx.nil R' D)
    (hg : LambdaSSA.Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D))
    (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {i : Fin (graph.blocks.length + exits.length)} {a : LetCase.LocallyNameless.Tm Empty Φ 0}
    (hentry : g.entry = .br i a) (hi : i.val < graph.blocks.length)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil a (R ⟨i.val, hi⟩))
    {v : CVal α Φ (R ⟨i.val, hi⟩)} (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {i' : Fin (graph'.blocks.length + exits.length)} {a' : LetCase.LocallyNameless.Tm Empty Φ 0}
    (hentry' : g'.entry = .br i' a') (hi' : i'.val < graph'.blocks.length)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil a' (R' ⟨i'.val, hi'⟩))
    {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)} (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v')
    (store store' : V → Value (ULift.{1} (RAtom α Φ))) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      choiceObs pe ch graph exits store (packedExitType (List.ofFn D)) =
        choiceObs pe ch graph' exits store' (packedExitType (List.ofFn D)) :=
  compiledRegionValidity_iff_choiceObs_proof hvis graph graph' exits accepted accepted' closed closed' hone hone'
    w w' hg hg' hR hR' hentry hi da ha hentry' hi' da' ha' store store'

omit [DecidableEq α] in
/-- With captures: the lowered actual RTL run is the elaborated run at any
environment the store holds at the captured registers. -/
theorem choiceRun_eq_inputs' {c : Nat} (ch : Choice α Φ) (graph : CFG V K Φ) (exits : List K) (captures : Fin c → V)
    {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length c}
    (accepted : elaborate graph exits captures = some g) (closed : CFG.Cyclic.RoundTrip.PacketClosed graph)
    (store : V → Value (ULift.{1} (RAtom α Φ))) (env : LambdaSSA.Semantics.Env (RAtom α Φ))
    (inputs : ∀ i : Fin c, (env i.val).map ULift.up = store (captures i)) :
    choiceRun pe ch graph exits store = region (choicePrimitive pe ch) env g.erase :=
  choiceRun_eq_inputs ch graph exits captures accepted closed store env inputs

/-- **The scoped RTL converse with finite enumeration captures.** -/
theorem compiledRegionValidity_iff_choiceObs_open (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (graph graph' : CFG V K Φ) (exits : List K) {c : Nat} (captures : Fin c → V)
    (hinj : Function.Injective captures)
    {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length c}
    {g' : LambdaSSA.FiniteCFG Φ graph'.blocks.length exits.length c}
    (accepted : elaborate graph exits captures = some g) (accepted' : elaborate graph' exits captures = some g')
    (closed : CFG.Cyclic.RoundTrip.PacketClosed graph) (closed' : CFG.Cyclic.RoundTrip.PacketClosed graph')
    (hone : graph.oneRequestBlocks = true) (hone' : graph'.oneRequestBlocks = true)
    {β : BoundCtx (Ty α) c}
    {R : Fin graph.blocks.length → Ty α} {R' : Fin graph'.blocks.length → Ty α} {D : Fin exits.length → Ty α}
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : LambdaSSA.Region.HasType β.toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {i : Fin (graph.blocks.length + exits.length)} {a : LetCase.LocallyNameless.Tm Empty Φ c}
    (hentry : g.entry = .br i a) (hi : i.val < graph.blocks.length) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a (R ⟨i.val, hi⟩))
    {i' : Fin (graph'.blocks.length + exits.length)} {a' : LetCase.LocallyNameless.Tm Empty Φ c}
    (hentry' : g'.entry = .br i' a') (hi' : i'.val < graph'.blocks.length) (hfa' : opFree a' = true)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a' (R' ⟨i'.val, hi'⟩)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : Isotope.Semantics.BoundEnv (CVal α Φ) β,
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin c, (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.encEnv ρ i.val).map ULift.up =
          store (captures i)) →
        (∀ i : Fin c, (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.encEnv ρ i.val).map ULift.up =
          store' (captures i)) →
        choiceObs pe ch graph exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch graph' exits store' (packedExitType (List.ofFn D)) :=
  compiledRegionValidity_iff_choiceObs_open_proof hvis graph graph' exits captures hinj accepted accepted' closed
    closed' hone hone' w w' hg hg' hβ hR hR' hentry hi hfa da hentry' hi' hfa' da'

end Silmaril.Isotope.Bridge.NamedFlat
