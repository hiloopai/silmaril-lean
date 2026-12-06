module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Local.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Local

/-! # Local extraction from the observation order, and the paired machine

The trees are the states of fully visible deterministic request machines.
Their weak observations are finitary: every finite history, under every
reply. Over a fully visible signature the choice is never consulted
(`choiceObs_irrelevant'`, #8435). So these laws use no choice, and repeated
identical requests are answered independently.

**Local extraction** from `ObsLe le (obs A t) (obs A t')`, at arbitrary
states:
- `obsLe_request'`: if `t` requests `f` at an operand, then `t'` requests
  some `g` with `le f g` at the same operand. The pending observation at
  empty history forces this (`mem_error_one'`).
- `not_obsLe_request_exit'`: a request is never below an exit.
- `obsLe_exit'`: if `t` returns `v`, so does `t'` (`mem_ok_one'`).
- `obsLe_succ'`: the successors at every typed reply are ordered. The proof
  prefixes the reply, matches the exchange and cancels it. The reply's
  encoding is equal on both sides, and the casts along the label's type
  equations are carried by `LabelSig`.
- `obsLe_vis'`: local soundness, the converse step.

**The canonical paired machine.**
- `obsLe_iff_typedSim'`: `ObsLe` holds iff some typed label-lowering
  simulation relates the trees. Its canonical instance is the relation
  `ObsLe ∘ obs` itself (`typedSim_obsLe'`).
- Reachability (`PReach`): from an observation-ordered pair, the paired
  machine requests related labels at the same operand and takes the same
  reply.
  - `preach_obsLe'`: every reachable pair is again ordered (successor
    closure).
  - `preach_left'`, `preach_right'`: the projections are reachable on each
    side. The right one carries the casts.
  - `reach_lift'`: every left-reachable state is the left projection of a
    reachable pair.
  - `preach_finite'`: the paired machine is finite when both sides are.
  - `preach_exit'`, `preach_request'`: paired exits share the payload, and
    paired requests pair a label with a label above it at the same operand.
- `choiceObs_obsLe_iff_typedSim`: the same characterization for the actual
  mutable observations.

**Not done.** Reifying the finite paired machine as a compiled table over
related label pairs, then closing a complete iff with the equality converse
and #8435's paired validity theorem. The literal `RTLRefines` stays
separate.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree RAtom obs choicePrimitive)
open LambdaSSA.Semantics.Interaction (Event)
open LambdaSSA.Region (packedExitValue)
open Silmaril.Elgot.ITree (Tree vis)
open Silmaril.Isotope.Semantics (encodeValue)

variable {α F : Type} [HasTy F (Ty α)] {le : F → F → Bool}

theorem mem_error_one' {A : Ty α} {t : RTree α F} {c : CCall α F}
    (h : ((.error c, 1) : Except (CCall α F) (CVal α F A) × FreeMonoid (CEvent α F)) ∈ obs A t) :
    ∃ k, t = vis (Event.call c.generator (encodeValue _ _ c.argument)) k :=
  mem_error_one h

theorem mem_ok_one' {A : Ty α} {t : RTree α F} {v : CVal α F A}
    (h : ((.ok v, 1) : Except (CCall α F) (CVal α F A) × FreeMonoid (CEvent α F)) ∈ obs A t) :
    t = (pure (encodeValue _ A v) : Tree (Event F (RAtom α F)) _) :=
  mem_ok_one h

/-- **Local extraction: a request.** -/
theorem obsLe_request' {A : Ty α} {t t' : RTree α F} {f : F} {a : CVal α F (instrSrc (τ := Ty α) f)}
    {k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F} (ht : t = vis (Event.call f (encodeValue _ _ a)) k)
    (h : ObsLe le (obs A t) (obs A t')) :
    ∃ (g : F) (k' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
      le f g = true ∧ t' = vis (Event.call g (encodeValue _ _ a)) k' :=
  obsLe_request ht h

/-- **Local extraction: an exit.** -/
theorem obsLe_exit' {A : Ty α} {t t' : RTree α F} {v : CVal α F A}
    (ht : t = (pure (encodeValue _ A v) : Tree (Event F (RAtom α F)) _)) (h : ObsLe le (obs A t) (obs A t')) :
    t' = pure (encodeValue _ A v) :=
  obsLe_exit ht h

/-- **A request is never below an exit.** -/
theorem not_obsLe_request_exit' {A : Ty α} {t t' : RTree α F} {f : F} {a : CVal α F (instrSrc (τ := Ty α) f)}
    {k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F} (ht : t = vis (Event.call f (encodeValue _ _ a)) k)
    (x : _root_.Silmaril.Isotope.Value (RAtom α F)) (ht' : t' = (pure x : Tree (Event F (RAtom α F)) _)) :
    ¬ ObsLe le (obs A t) (obs A t') :=
  not_obsLe_request_exit ht x ht'

/-- **Local extraction: the successors.** -/
theorem obsLe_succ' (hsig : LabelSig (α := α) le) {A : Ty α} {f g : F} {a : CVal α F (instrSrc (τ := Ty α) f)}
    {k k' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F} (hl : le f g = true)
    (h : ObsLe le (obs A (vis (Event.call f (encodeValue _ _ a)) k)) (obs A (vis (Event.call g (encodeValue _ _ a)) k')))
    (y : CVal α F (instrTrg (τ := Ty α) f)) :
    ObsLe le (obs A (k (encodeValue _ _ y))) (obs A (k' (encodeValue _ _ y))) :=
  obsLe_succ hsig hl h y

/-- **Local soundness**, the converse step. -/
theorem obsLe_vis' (hsig : LabelSig (α := α) le) {A : Ty α} {f g : F} {a : CVal α F (instrSrc (τ := Ty α) f)}
    {k k' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F} (hl : le f g = true)
    (hk : ∀ y : CVal α F (instrTrg (τ := Ty α) f),
      ObsLe le (obs A (k (encodeValue _ _ y))) (obs A (k' (encodeValue _ _ y)))) :
    ObsLe le (obs A (vis (Event.call f (encodeValue _ _ a)) k)) (obs A (vis (Event.call g (encodeValue _ _ a)) k')) :=
  obsLe_vis hsig hl hk

/-- **The canonical paired machine** is a typed simulation. -/
theorem typedSim_obsLe' (hsig : LabelSig (α := α) le) (A : Ty α) :
    TypedLowerSim le A fun u u' => ObsLe le (obs A u) (obs A u') :=
  typedSim_obsLe hsig A

/-- **The observation order is the largest typed simulation.** -/
theorem obsLe_iff_typedSim' (hsig : LabelSig (α := α) le) {A : Ty α} {t t' : RTree α F} :
    ObsLe le (obs A t) (obs A t') ↔ ∃ S, TypedLowerSim le A S ∧ S t t' :=
  obsLe_iff_typedSim hsig

/-- **Successor closure** of the paired machine. -/
theorem preach_obsLe' (hsig : LabelSig (α := α) le) {A : Ty α} {p q : RTree α F × RTree α F}
    (hp : PReach le p q) (h : ObsLe le (obs A p.1) (obs A p.2)) : ObsLe le (obs A q.1) (obs A q.2) :=
  preach_obsLe hsig hp h

theorem preach_left' {p q : RTree α F × RTree α F} (hp : PReach le p q) : Reach p.1 q.1 := preach_left hp

theorem preach_right' (hsig : LabelSig (α := α) le) {p q : RTree α F × RTree α F} (hp : PReach le p q) :
    Reach p.2 q.2 :=
  preach_right hsig hp

/-- **The left projection is onto** the left reachable states. -/
theorem reach_lift' (hsig : LabelSig (α := α) le) {A : Ty α} {t u : RTree α F} (hr : Reach t u) (t' : RTree α F)
    (h : ObsLe le (obs A t) (obs A t')) : ∃ u', PReach le (t, t') (u, u') :=
  reach_lift hsig hr t' h

/-- **The paired machine is finite** when both sides are. -/
theorem preach_finite' (hsig : LabelSig (α := α) le) {t t' : RTree α F} (hf : {u | Reach t u}.Finite)
    (hf' : {u | Reach t' u}.Finite) : {q | PReach le (t, t') q}.Finite :=
  preach_finite hsig hf hf'

theorem preach_exit' (hsig : LabelSig (α := α) le) {A : Ty α} {t t' u u' : RTree α F}
    (hp : PReach le (t, t') (u, u')) (h : ObsLe le (obs A t) (obs A t')) {v : CVal α F A}
    (hu : u = (pure (encodeValue _ A v) : Tree (Event F (RAtom α F)) _)) : u' = pure (encodeValue _ A v) :=
  preach_exit hsig hp h hu

theorem preach_request' (hsig : LabelSig (α := α) le) {A : Ty α} {t t' u u' : RTree α F}
    (hp : PReach le (t, t') (u, u')) (h : ObsLe le (obs A t) (obs A t')) {f : F}
    {a : CVal α F (instrSrc (τ := Ty α) f)} {k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F}
    (hu : u = vis (Event.call f (encodeValue _ _ a)) k) :
    ∃ (g : F) (k' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
      le f g = true ∧ u' = vis (Event.call g (encodeValue _ _ a)) k' :=
  preach_request hsig hp h hu

variable {ε : Type} [HasEff F ε] {pe : ε} {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- **The characterization for actual mutable observations.** -/
theorem choiceObs_obsLe_iff_typedSim (hsig : LabelSig (α := α) le) (ch : Choice α F) (P Q : CFG V K F)
    (exits : List K) (store store' : V → Value (ULift.{1} (RAtom α F))) (D : Ty α) :
    ObsLe le (choiceObs pe ch P exits store D) (choiceObs pe ch Q exits store' D) ↔
      ∃ S, TypedLowerSim le D S ∧
        S ((choiceRun pe ch P exits store >>= fun out => pure (packedExitValue out.1 out.2)) : Tree (Event F (RAtom α F)) (_root_.Silmaril.Isotope.Value (RAtom α F)))
          ((choiceRun pe ch Q exits store' >>= fun out => pure (packedExitValue out.1 out.2)) : Tree (Event F (RAtom α F)) (_root_.Silmaril.Isotope.Value (RAtom α F))) :=
  obsLe_iff_typedSim hsig

end Silmaril.Isotope.Bridge.NamedFlat
