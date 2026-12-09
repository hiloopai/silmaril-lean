module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Lift.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Captures.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Rows.Observe
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Rows.Cert

/-! # Capture-exposing elaboration and its compiled validity iff

**Elaboration modes.** `elaborateWith rows` shares `elaborate`'s code with
the block row names as a parameter.
- `elaborate_eq_elaborateWith'`: the default mode, by `rfl`.
- `elaborateCaptures` (`rows := captureNames`): the block parameter is the
  newest binder (slot `0`) and capture `i` is slot `i + 1`, the
  `FiniteCFG` row layout.
- `elaborateCaptures_nil'`: with no captures, the two modes agree.

**Runs.**
- `runSSA_tree_captures'`: *lexical simulation*. The lexical RTL run is
  the elaborated graph's weak-tree run whenever the environment holds the
  store at every capture. This generalizes `run_tree` by a row-agreement
  invariant (`run_erasedW`).
- `run_lower_captures'`: *actual mutable runs*. For tables with read-only
  captures (`ReadOnly`: nothing writes a capture and no block parameter
  is one), the lowered mutable run under the lifted primitive is the
  elaborated run under the small primitive. This combines
  `run_readOnly_obs` (#7996) with the universe lift (#7950).

**Compiled validity iff** (`compiledRegionValidity_iff_choiceObs_blockRead`).
Consider one-request RTL tables whose blocks may read captured registers,
with:
- injective, enumeration-typed, read-only captures;
- enumeration block parameters;
- entries that jump to a block with an operation-free argument;
- a fully visible signature.

Compiled region validity of their capture-exposing elaborations holds iff,
for every total choice and every valuation, the actual RTL runs from stores
holding it have equal typed weak observations. The certificate is
`elaborateWith_oneRequest'`; the converse is the open SSA converse
(#7975).

**Multi-request blocks** (`compiledRegionValidity_iff_choiceObs_certified`).
The one-request hypothesis can be replaced by a certificate on the
elaborated SSA: an open certified graph (#8104) whose region is the
elaboration's (`O.g.erase = g.erase`). Its rows may inline several requests,
and its later segments may read captures directly. The conditions on the
source are:
- distinct captures;
- read-only captures (`ReadOnly`);
- per-valuation matching stores;
- enumeration captures and states;
- a fully visible signature.

The certificate supplies the entry's shape, row types and segment
structure. Compiled region validity holds iff the actual mutable RTL runs
have equal typed weak observations. The converse is
`ocertified_regionValidity_iff_obs`. The RTL source is not required to be
one-request.

**Not claimed.**
- Writable captures.
- Native RTL validity or refinement.
- Non-enumeration captures.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive region mapTree mapTransfer liftPrim)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

section Default

universe v w

variable {V K : Type w} {F : Type v} {n : Nat} [DecidableEq V] [DecidableEq K]

theorem elaborate_eq_elaborateWith' (graph : CFG V K F) (exits : List K) (captures : Fin n → V) :
    elaborate graph exits captures = elaborateWith (fun p => blockNames p) graph exits captures :=
  elaborate_eq_elaborateWith graph exits captures

theorem elaborateCaptures_nil' (graph : CFG V K F) (exits : List K) :
    elaborateCaptures graph exits (Fin.elim0 : Fin 0 → V) = elaborate graph exits Fin.elim0 :=
  elaborateCaptures_nil graph exits

theorem elaborateWith_oneRequest' (rows : V → Names V (n + 1)) (graph : CFG V K F) (exits : List K)
    (captures : Fin n → V) {g : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborateWith rows graph exits captures = some g)
    (hone : graph.oneRequestBlocks = true) (j : Fin graph.blocks.length) : oneRequestBlock (g.block j) = true :=
  elaborateWith_oneRequest rows graph exits captures accepted hone j

end Default

section Runs

universe u v

variable {E : Type u → Type u} {F : Type v} {α : Type u} {V K : Type (u + 1)} [DecidableEq V] [DecidableEq K]

/-- **Lexical simulation**, capture-exposing mode. -/
theorem runSSA_tree_captures' {n : Nat} (instr : Primitive E F (ULift.{u + 1} α)) (graph : CFG V K F)
    (exits : List K) (captures : Fin n → V) {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborateCaptures graph exits captures = some target)
    (store : V → Value (ULift.{u + 1} α)) (env : Env (ULift.{u + 1} α))
    (inputs : ∀ i : Fin n, env i.val = store (captures i)) :
    (CFG.Cyclic.runSSA (treeModel instr) graph store >>= fun p => pure (treeExitNumber exits p)) =
      region instr env target.erase :=
  runSSA_tree_captures instr graph exits captures accepted store env inputs

/-- **Actual mutable runs**, read-only captures read by blocks. -/
theorem run_lower_captures' {n : Nat} (instr : Primitive E F α) (graph : CFG V K F) (exits : List K)
    (captures : Fin n → V) {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborateCaptures graph exits captures = some target)
    (hro : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) graph)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α)
    (inputs : ∀ i : Fin n, (env i.val).map ULift.up = store (captures i)) :
    mapTree (mapTransfer ULift.down)
        (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
          fun t => pure (treeExitNumber exits (obs t))) =
      region instr env target.erase :=
  run_lower_captures instr graph exits captures accepted hro store env inputs

end Runs

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {V K : Type 1} [DecidableEq V] [DecidableEq K]
  [DecidableEq α]

/-- **Compiled validity iff, blocks reading read-only captures.** -/
theorem compiledRegionValidity_iff_choiceObs_blockRead (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (graph graph' : CFG V K Φ) (exits : List K) {c : Nat} (captures : Fin c → V)
    (hinj : Function.Injective captures)
    {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length c}
    {g' : LambdaSSA.FiniteCFG Φ graph'.blocks.length exits.length c}
    (accepted : elaborateCaptures graph exits captures = some g)
    (accepted' : elaborateCaptures graph' exits captures = some g')
    (hro : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) graph)
    (hro' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) graph')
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
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store (captures i)) →
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store' (captures i)) →
        choiceObs pe ch graph exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch graph' exits store' (packedExitType (List.ofFn D)) :=
  compiledRegionValidity_iff_choiceObs_blockRead_proof hvis graph graph' exits captures hinj accepted accepted'
    hro hro' hone hone' w w' hg hg' hβ hR hR' hentry hi hfa da hentry' hi' hfa' da'

/-- **Compiled validity iff for certified multi-request RTL tables.** The
elaborations carry open SSA certificates (#8104); blocks may make several
requests and read read-only captures directly. -/
theorem compiledRegionValidity_iff_choiceObs_certified (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (graph graph' : CFG V K Φ) (exits : List K) {c : Nat} (captures : Fin c → V)
    (hinj : Function.Injective captures)
    {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length c}
    {g' : LambdaSSA.FiniteCFG Φ graph'.blocks.length exits.length c}
    (accepted : elaborateCaptures graph exits captures = some g)
    (accepted' : elaborateCaptures graph' exits captures = some g')
    (hro : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) graph)
    (hro' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) graph')
    {β : BoundCtx (Ty α) c} (hβ : ∀ i, IsEnum (β.get i)) {D : Fin exits.length → Ty α}
    (O O' : OCertGraph α Φ β D) (hO : O.g.erase = g.erase) (hO' : O'.g.erase = g'.erase)
    (hg : LambdaSSA.Region.HasType β.toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType β.toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store (captures i)) →
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store' (captures i)) →
        choiceObs pe ch graph exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch graph' exits store' (packedExitType (List.ofFn D)) :=
  compiledRegionValidity_iff_choiceObs_certified_proof hvis graph graph' exits captures hinj accepted accepted'
    hro hro' hβ O O' hO hO' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
