module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Lift.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid

/-! # Compiled validity iff actual mutable RTL observations, one writable register

**Fragment.**
- One internal writable register `r` of finite enumeration type `T`. It is
  a single name, so it is nonaliasing.
- Block arguments are `unit`.
- Each versioned row unpacks its packet with operation-free bindings, then
  makes one visible request, then exits or jumps purely.
- A fully visible signature.
- The final store is dropped: returns expose only the exit label and
  payload, as in #8202. Exposed live-outs (`LiveOut`) and silent forwarding
  rows are left for later.

**Runs.** `choiceRun_eq_versioned'` lowers the actual mutable RTL run under
a choice primitive to the run of the versioned elaboration. It composes
#8209's `mutable_run_tree` with the universe lift (#7950). The register is
initialized from the store, carried as a block-parameter field on every
internal jump, and read and written at its current version.

**The iff** (`compiledRegionValidity_iff_choiceObs_register`,
`RegTable.compiledRegionValidity_iff_choiceObs`). Compiled region validity of
the two versioned elaborations holds iff, for every total choice, every
initial value of `r`, and any stores holding that value at `r`, the actual
mutable RTL runs have equal typed weak observations. The proof:
- the row type `unit × (T × unit)` retracts onto `T` (`packRet'`). Each row
  is reparameterized to `T` by a typed retraction (`reparam_equiv'`), so the
  packet product is not read as a sum;
- the decoded rows are prefixed one-request blocks, which gives the per-row
  one-exchange witness;
- the open converse (`Witness.regionValidity_iff_obs_reparam`) is then
  applied, with the initial value of `r` as the one capture.

`RegTable` supplies every SSA hypothesis by decidable checks on the
compiler's output: acceptance, `Body.check?` typing, prefixed one-request
rows, and the entry jump.

**Not covered.** The checks are on the compiled table, not derived for every
source in the fragment (that is the versioned-source certificate transport).
Also not covered: several registers, non-`unit` block arguments, silent
forwarding rows, exposed live-outs, general aliasing, arbitrary graph
extraction, and native RTL refinement.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive region mapTree mapTransfer liftPrim)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive)

section Lower

universe u v

variable {E : Type u → Type u} {F : Type v} {α : Type u} {V K : Type (u + 1)} [DecidableEq V] [DecidableEq K]
  {n : Nat}

/-- **Lowering the actual mutable run of a versioned table.** -/
theorem mutable_run_lower' (instr : Primitive E F α) (source : CFG V K F) (exits : List K) (names : Fin n → V)
    {target : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    (accepted : compile source exits names = some target)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α)
    (inputs : ∀ i : Fin n, (env i.val).map ULift.up = store (names i)) :
    mapTree (mapTransfer ULift.down)
        (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down instr)) source store >>=
          fun t => pure (treeExitNumber exits (obs t))) =
      region instr env target.erase :=
  mutable_run_lower_proof instr source exits names accepted store env inputs

end Lower

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- **The actual mutable choice run is the versioned elaboration's run.** -/
theorem choiceRun_eq_versioned' {n : Nat} (ch : Choice α Φ) (source : CFG V K Φ) (exits : List K)
    (names : Fin n → V)
    {target : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    (accepted : compile source exits names = some target)
    (store : V → Value (ULift.{1} (RAtom α Φ))) (env : LambdaSSA.Semantics.Env (RAtom α Φ))
    (inputs : ∀ i : Fin n, (env i.val).map ULift.up = store (names i)) :
    choiceRun pe ch source exits store = region (choicePrimitive pe ch) env target.erase :=
  choiceRun_eq_versioned ch source exits names accepted store env inputs

variable [DecidableEq α]

/-- **Compiled validity of one internal writable register.** -/
theorem compiledRegionValidity_iff_choiceObs_register (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (source source' : CFG V K Φ) (exits : List K) (r : V)
    {target : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    {target' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source').blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some target)
    (accepted' : compile source' exits (fun _ => r) = some target')
    {T : Ty α} (hT : IsEnum T) {D : Fin exits.length → Ty α}
    (w : Witness target ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) (fun _ => packTy T) D)
    (w' : Witness target' ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) (fun _ => packTy T) D)
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).toList target.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).toList target'.erase
      (List.ofFn D))
    (hpre : ∀ j, prefixOneRequest (target.block j) = true) (hpre' : ∀ j, prefixOneRequest (target'.block j) = true)
    {i : Fin ((CFG.Cyclic.Versioning.compile source).blocks.length + exits.length)}
    {a : LetCase.LocallyNameless.Tm Empty Φ 1} (hentry : target.entry = .br i a)
    (hi : i.val < (CFG.Cyclic.Versioning.compile source).blocks.length) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
      ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) a (packTy T))
    {i' : Fin ((CFG.Cyclic.Versioning.compile source').blocks.length + exits.length)}
    {a' : LetCase.LocallyNameless.Tm Empty Φ 1} (hentry' : target'.entry = .br i' a')
    (hi' : i'.val < (CFG.Cyclic.Versioning.compile source').blocks.length) (hfa' : opFree a' = true)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
      ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) a' (packTy T)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (encEnv ρ 0).map ULift.up = store r → (encEnv ρ 0).map ULift.up = store' r →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) :=
  compiledRegionValidity_iff_choiceObs_register_proof hvis source source' exits r accepted accepted' hT w w' hg hg'
    hpre hpre' hentry hi hfa da hentry' hi' hfa' da'

/-- **Compiled validity of source-checked one-register tables.** -/
theorem RegTable.compiledRegionValidity_iff_choiceObs (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {exits : List K} {r : V} {T : Ty α} (hT : IsEnum T) {D : Fin exits.length → Ty α}
    (A : RegTable V K α Φ source exits r T D) (B : RegTable V K α Φ source' exits r T D) :
    RepairedRegionValidity pe (LambdaSSA.FiniteCFG.HasType.erase A.w.typed)
        (LambdaSSA.FiniteCFG.HasType.erase B.w.typed) ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (encEnv ρ 0).map ULift.up = store r → (encEnv ρ 0).map ULift.up = store' r →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) :=
  RegTable.compiledRegionValidity_iff_choiceObs_proof hvis hT A B

end Silmaril.Isotope.Bridge.NamedFlat
