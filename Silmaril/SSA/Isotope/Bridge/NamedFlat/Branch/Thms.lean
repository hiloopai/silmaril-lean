module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Branch.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Branch.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Branch

/-! # Compiled validity iff for RTL tables with capture-branch forwarding rows

**Source certificates** (`BranchTable`). A written RTL table is certified
from:
- its source syntax: forwarding terminators (`fwdSrc`), and parameters that
  are not captures;
- its computed elaboration: one-request visible rows, the `Body.check?`
  typing, and the entry.

Then:
- `fwdTree_term'`: elaboration carries the source check to open
  capture-branch code. A capture is always older than the row parameter and
  every arm binder (`captureNames_capture'`).
- `BranchTable.w`: the witness is the output of the typing check, not
  written by hand.
- #8195's per-valuation certificates and derivations are then constructed
  by `cert_of_branch'`: specialize, normalize each forwarding row to its
  selected unit jump, and classify.

**The iff** (`compiledRegionValidity_iff_choiceObs_branch`). Take two branch
tables with:
- distinct captures, of sum types;
- read-only capture registers (`ReadOnly`);
- a fully visible signature.

Compiled region validity holds iff, for every total choice, every capture
valuation and any initial stores holding it at the captures, the actual
mutable RTL runs have equal typed weak observations.

**Audit of #8115's run bridge.** `choiceRun_eq_captures` equates the whole
interaction trees: the lowered mutable RTL run, and the elaborated region
run at the encoded valuation. So the bridge does not depend on termination:
- pending requests (a request awaiting its reply, with its operand);
- silent divergence (a tree that never emits);
- returns

all transfer unchanged. Stores are arbitrary outside the captures. Read-only
captures keep the matched values for the whole run, which is why the stores
need to agree only there. Raw observations record exactly the pending
request, the return and the absence of outcomes. #8177 showed that they keep
these three apart.

**Not covered.**
- Writable captures.
- Extracting row classifications from arbitrary RTL source.
- Native RTL validity or refinement.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

universe w

section Source

variable {V K : Type w} {F : Type} [DecidableEq V]

/-- **Elaboration transports the forwarding check.** -/
theorem fwdTree_term' {labels : Nat} (index : K → Option (Fin labels)) (C : Finset V) (τ : CFG.Term V K F)
    {m : Nat} (d : Nat) (names : Names V m) (f : LambdaSSA.Flat F labels m)
    (hn : ∀ κ ∈ C, ∃ k : Fin m, names κ = some k ∧ d < k.val) (hs : fwdSrc C τ = true)
    (ht : term index names τ = some f) : fwdTree d f = true :=
  fwdTree_term index C τ d names f hn hs ht

theorem captureNames_capture' {c : Nat} (captures : Fin c → V) (param : V)
    (hp : param ∉ Finset.univ.image captures) :
    ∀ κ ∈ Finset.univ.image captures, ∃ k : Fin (c + 1), captureNames captures param κ = some k ∧ 0 < k.val :=
  captureNames_capture captures param hp

end Source

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {V K : Type 1} [DecidableEq V] [DecidableEq K]
  [DecidableEq α]

/-- The elaborated forwarding rows are open capture-branch code. -/
theorem BranchTable.fwd' {e : CFG.Body V K Φ} {b : K × CFG.Block V K Φ} {bs : List (K × CFG.Block V K Φ)}
    {exits : List K} {c : Nat} {captures : Fin c → V} {β : BoundCtx (Ty α) c} {D : Fin exits.length → Ty α}
    (T : BranchTable V K α Φ e b bs exits captures β D) (s : Fin (bs.length + 1)) (hs : T.silent s = true) :
    fwdTree 0 (T.g.block s) = true :=
  T.fwd s hs

/-- **Compiled validity iff for RTL tables with capture-branch forwarding rows.** -/
theorem compiledRegionValidity_iff_choiceObs_branch (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {e e' : CFG.Body V K Φ} {b b' : K × CFG.Block V K Φ} {bs bs' : List (K × CFG.Block V K Φ)} {exits : List K}
    {c : Nat} {captures : Fin c → V} (hinj : Function.Injective captures)
    {β : BoundCtx (Ty α) c} (hβ : ∀ i, IsEnum (β.get i)) (hβc : ∀ i, ∃ A B, β.get i = .coprod A B)
    {D : Fin exits.length → Ty α}
    (T : BranchTable V K α Φ e b bs exits captures β D) (T' : BranchTable V K α Φ e' b' bs' exits captures β D)
    (hro : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) ⟨e, b :: bs⟩)
    (hro' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) ⟨e', b' :: bs'⟩)
    (hg : LambdaSSA.Region.HasType β.toList T.g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType β.toList T'.g.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store (captures i)) →
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store' (captures i)) →
        choiceObs pe ch ⟨e, b :: bs⟩ exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch ⟨e', b' :: bs'⟩ exits store' (packedExitType (List.ofFn D)) :=
  compiledRegionValidity_iff_choiceObs_branch_proof hvis hinj hβ hβc T T' hro hro' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
