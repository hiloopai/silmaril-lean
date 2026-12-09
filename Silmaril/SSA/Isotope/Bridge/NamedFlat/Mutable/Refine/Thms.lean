module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Soundness.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine

/-! # Native ordered refinement for mutable RTL: soundness

`RTLRefines le P Q` is a native, syntactic judgment on mutable RTL sources:
`P` is `Q` with some request labels lowered along a primitive label order
`le`. Everything else is unchanged: operands, register reads and writes,
binders, jumps, block labels and formals, and the entry. It is checked by
`decide` and mentions no semantics. Two independent soundness theorems
follow from it.

**1. Actual mutable observations** (`RTLRefines.choiceObs_le`). The
fragment:
- every block is a visible one-request row;
- the entry is one jump;
- the signature is fully visible.

For every choice, initial store and packed exit type, the weak observations
of the actual mutable run of `P` are below those of `Q` in the one-way order
`ObsLe le`. Each finite history of `P` (completed exchanges, then a return or
a pending request) is matched by a history of `Q` with:
- the same returned value;
- the same arguments and replies;
- labels related by `le`.

The final store is dropped. The proof is a lockstep simulation:
- `obsLe_of_sim'`: any label-lowering simulation (`LowerSim`) orders weak
  observations, by induction on finite histories;
- the two runs continue from the same transfer through the same silent
  prefix. Each visible row makes requests with the same argument and related
  labels, and runs the same call-free rest.

**2. Ordered compiled categorical validity**
(`RTLRefines.orderedRegionValidity`). The accepted, typed compilations
satisfy `OrderedRegionValidity pe (labelRel le)`: `denoteRegion P ≤
denoteRegion Q` in every ordered strong Elgot Freyd model where each
primitive step `f(a) ≤ g(a)` holds. The bridge to the existing ordered
LetIter soundness:
- `RTLRefines.zip'`: the two tables are one table over related label pairs
  (`LePair le`), read at the lower and upper labels;
- `compile_mapOp_erase'`: compilation commutes with relabelling (existing
  versioning and elaboration lemmas);
- `refine_lo_hi'`: the paired compiled term at the lower labels refines the
  one at the upper labels, by LetIter `Refinement` (congruence plus the
  primitive steps);
- `denoteRegion_le_of_refinement` (existing) then orders the native regions.

**Not covered here (completeness).** The converse directions:
- `ObsLe` or ordered validity implies `RTLRefines`;
- `ObsLe` implies ordered validity.

Ordered validity implies `ObsLe` is proved in `Refine/Extract/Thms`.

The native rules have no equational steps, so programs equal only up to
abort equivalence are not related. Silent rows, silent cycles and live-out
combinations are not treated either.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree RAtom obs)
open Morphism.SSAIter (encodeRegion OrderedRegionValidity)
open LetIter.LocallyNameless (Refinement)
open LetIter.LocallyNameless renaming Tm → ITm

universe w

section Bridge

variable {V K : Type w} {F : Type} [DecidableEq V] [DecidableEq K] {le : F → F → Bool}

/-- **The bridge**: a native refinement is one table over related label
pairs, read at the lower and upper labels. -/
theorem RTLRefines.zip' {P Q : CFG V K F} (h : RTLRefines le P Q = true) :
    ∃ PQ : CFG V K (LePair le), PQ.mapOp LePair.lo = P ∧ PQ.mapOp LePair.hi = Q :=
  RTLRefines.zip h

/-- **Compilation commutes with primitive relabelling**, after erasing the
block counts. -/
theorem compile_mapOp_erase' {G : Type} {n : Nat} (f : F → G) (g : CFG V K F) (exits : List K)
    (captures : Fin n → V) :
    (compile (g.mapOp f) exits captures).map LambdaSSA.FiniteCFG.erase =
      (compile g exits captures).map fun c => c.erase.mapInstr f :=
  compile_mapOp_erase f g exits captures

end Bridge

/-- Relabelling keeps scoping. -/
theorem region_scoped_mapInstr' {Φ Ψ : Type} (f : Φ → Ψ) (r : LambdaSSA.Region Φ) (labels vars : Nat) :
    (r.mapInstr f).Scoped labels vars ↔ r.Scoped labels vars :=
  region_scoped_mapInstr f r labels vars

section Compiled

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool}

/-- **The paired term refines along the label order.** -/
theorem refine_lo_hi' (hsig : LabelSig (α := α) le) {n : Nat} {β : BoundCtx (Ty α) n}
    (t : ITm Empty (LePair le) n) {A : Ty α}
    (h : LetIter.LocallyNameless.HasType F (Ctx.nil : Ctx Empty (Ty α)) β (t.mapInstr LePair.lo) A) :
    Refinement pe (Ctx.nil : Ctx Empty (Ty α)) (labelRel le) β (t.mapInstr LePair.lo) (t.mapInstr LePair.hi) A :=
  refine_lo_hi hsig t h

variable {V K : Type w} [DecidableEq V] [DecidableEq K]

/-- **Soundness for ordered compiled categorical validity.** -/
theorem RTLRefines.orderedRegionValidity (hsig : LabelSig (α := α) le) {P Q : CFG V K F}
    (hPQ : RTLRefines le P Q = true) {exits : List K} {n : Nat} {captures : Fin n → V}
    {gP : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile P).blocks.length exits.length n}
    {gQ : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile Q).blocks.length exits.length n}
    (accP : compile P exits captures = some gP) (accQ : compile Q exits captures = some gQ)
    {L : Fin exits.length → Ty α} {β : BoundCtx (Ty α) n}
    (hP : LambdaSSA.Region.HasType β.toList gP.erase (List.ofFn L))
    (hQ : LambdaSSA.Region.HasType β.toList gQ.erase (List.ofFn L)) :
    OrderedRegionValidity pe (labelRel le) hP hQ :=
  RTLRefines.orderedRegionValidity_proof hsig hPQ accP accQ hP hQ

end Compiled

section Observed

variable {α F : Type} [HasTy F (Ty α)] {le : F → F → Bool}

/-- **A label-lowering simulation orders the weak observations.** -/
theorem obsLe_of_sim' (hsig : LabelSig (α := α) le) {S : RTree α F → RTree α F → Prop} (hS : LowerSim le S)
    {A : Ty α} {t t' : RTree α F} (h : S t t') : ObsLe le (obs A t) (obs A t') :=
  obsLe_of_sim hsig hS h

variable {ε : Type} [HasEff F ε] {pe : ε} {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- **Soundness for actual mutable observations.** -/
theorem RTLRefines.choiceObs_le (hvis : ∀ f : F, ¬ IsPure pe f) (hsig : LabelSig (α := α) le) {P Q : CFG V K F}
    (hPQ : RTLRefines le P Q = true) (hone : P.oneRequestBlocks = true) {L : K} {a : Val V}
    (hentry : P.entry = .term (.br L a)) (ch : Choice α F) (exits : List K)
    (store : V → Value (ULift.{1} (RAtom α F))) (D : Ty α) :
    ObsLe le (choiceObs pe ch P exits store D) (choiceObs pe ch Q exits store D) :=
  RTLRefines.choiceObs_le_proof hvis hsig hPQ hone hentry ch exits store D

end Observed

end Silmaril.Isotope.Bridge.NamedFlat
