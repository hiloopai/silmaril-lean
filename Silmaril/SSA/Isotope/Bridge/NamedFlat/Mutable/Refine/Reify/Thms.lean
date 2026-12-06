module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Reify.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Local.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Paired.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Reify.Compose

/-! # Reifying the observation order as a paired table

**Fragment.**
- The signature is fully visible.
- The tables have no registers: the only input is the shared formal `p`,
  the entry argument, of a finite sum of units `Pt`. The final store is
  dropped.
- Operands, replies and exit payloads are finite sums of units (`IsSum`).
- Both tables are in the register-free fragment of the equality converse
  (`SilentExitSource`, typed, compiled).

**Projection** (`choiceObs_reify'`). Let `M` be a finite paired machine and
`τ` a family of trees that realizes it at a reading `rd` (`Realizes`). The
reading `rd` of the reified table (`reify`) has exactly the typed weak
observations of `τ (M.init v)`, for every choice and every store whose entry
argument is `v`. The proof runs the table:
- the dispatcher's case tree selects `prep (init v)`;
- the constants evaluate to their encodings;
- the request row asks `rd φ` at the operand;
- the reply's case tree selects `prep (s y)`.
It is a simulation for typed observations in both directions. The reply casts
along `rd φ`'s type equations are carried by `hrd`.

**Extraction** (`exists_machine'`). Consider an observation-ordered family of
trees indexed by the entry argument. Assume finitely many reachable states on
each side, and left states that are typed exits or typed requests. Then a
finite paired machine realizes the left family at `lo` and the right family
at `hi`, exactly. Its states are the observation-ordered reachable pairs. The
local extraction (#8445) gives each node: the related request id and the
typed operand, or the exit index and payload, and the successor pair at each
typed reply.

**Composition.**
- `orderedRegionValidity_of_machine'`: take a machine realizing the actual
  observations of `P` at `lo` and of `Q` at `hi`. Its reified readings pass
  the table checks. Then `P ⊑ Q` in ordered compiled validity. The proof uses
  the equality converse twice and #8435's paired-table theorem.
- `realized_of_obsLe'`: the canonical machine of two tables. Its premises are
  the observation order at each entry argument (at the canonical store and
  the empty choice), finite reachable states and total left states.
  Observations depend only on the entry argument (`choiceObs_entry'`), by
  the equality converse at reflexivity.
- `obsLe_of_ordered'`: the converse direction, from #8429.
- `ordered_iff_obsLe'`: **the iff on the scoped fragment**, assuming every
  machine's reified readings pass the decidable table checks
  (`ReifyChecked`).

**What is quantified how.** Ordered compiled validity is one statement over
all valuations. The reified table branches on the entry argument, so one
table serves every valuation: it is not a per-valuation witness. The
observation order is taken valuation-wise, at each entry argument.

**Not done.**
- `ReifyChecked` is a hypothesis about the reifier's syntax: source shape,
  typing and compiler acceptance of both readings. It is not proved for
  every machine. Concrete machines discharge it by `decide`.
- Finiteness and totality of the tables' reachable tree states are
  semantic premises.
- Registers and non-sum types are outside the fragment.

The literal `RTLRefines` stays separate.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open Morphism.SSAIter (OrderedRegionValidity)
open LambdaSSA.Acyclic.FlatLetCase (isUC)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (encodeValue)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree RAtom obs)
open LambdaSSA.Semantics.Interaction (Event)

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool}

theorem slot_code_injective' {m : Nat} : Function.Injective (Slot.code (m := m)) := slot_code_injective

section Project

variable {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- **The projection theorem.** -/
theorem choiceObs_reify' {p : V} {exits : List K} {D : Fin exits.length → Ty α} {P : Ty α} {M : PMachine le D P}
    {lab : Slot M.m → K} {tname : Ty α → V} {rd : LePair le → F} (H : ReifyHyps F pe exits D P lab)
    (hrd : ∀ φ : LePair le, instrTrg (τ := Ty α) (rd φ) = instrTrg (τ := Ty α) φ.lo)
    {τ : Fin M.m → RTree α F} (hτ : Realizes M rd τ) (ch : Choice α F)
    (store : V → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F))) (v : CVal α F P)
    (hv : store p = (encodeValue _ P v).map ULift.up) (A : Ty α) :
    choiceObs pe ch ((reify p exits M lab tname).mapOp rd) exits store A = obs A (τ (M.init v)) :=
  choiceObs_reify H hrd hτ ch store v hv A

end Project

/-- **Extraction of a finite paired machine.** -/
theorem exists_machine' {n : Nat} {D : Fin n → Ty α} {P : Ty α} (hsig : LabelSig (α := α) le) (hP : IsSum P)
    (t t' : CVal α F P → RTree α F)
    (hle : ∀ v, ObsLe le (obs (packedExitType (List.ofFn D)) (t v)) (obs (packedExitType (List.ofFn D)) (t' v)))
    (hfin : ∀ v, {u | Reach (t v) u}.Finite) (hfin' : ∀ v, {u | Reach (t' v) u}.Finite)
    (htot : ∀ v u, Reach (t v) u →
      (∃ x : CVal α F (packedExitType (List.ofFn D)), u = pure (encodeValue _ _ x)) ∨
      ∃ (f : F) (a : CVal α F (instrSrc (τ := Ty α) f)) (k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
        u = Silmaril.Elgot.ITree.vis (Event.call f (encodeValue _ _ a)) k) :
    ∃ (M : PMachine le D P) (τ τ' : Fin M.m → RTree α F), Realizes M LePair.lo τ ∧ Realizes M LePair.hi τ' ∧
      ∀ v, τ (M.init v) = t v ∧ τ' (M.init v) = t' v :=
  exists_machine hsig hP t t' hle hfin hfin' htot

section Compose

open Silmaril.Isotope.Semantics (BoundEnv)

variable [DecidableEq α] {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- **Ordered compiled validity from a reified machine.** -/
theorem orderedRegionValidity_of_machine' (hsig : LabelSig (α := α) le) {P Q : CFG V K F} {p : V}
    {exits : List K} {D : Fin exits.length → Ty α} {Pt : Ty α} (M : PMachine le D Pt) (lab : Slot M.m → K)
    (tname : Ty α → V) (H : ReifyHyps F pe exits D Pt lab)
    {rk rk' rkL rkH : K → Nat} {E E' EL EH : K → Bool}
    (S : SilentExitSource V K F P ([] : List (V × Ty α)) p rk E)
    (S' : SilentExitSource V K F Q ([] : List (V × Ty α)) p rk' E')
    (SL : SilentExitSource V K F ((reify p exits M lab tname).mapOp LePair.lo) ([] : List (V × Ty α)) p rkL EL)
    (SH : SilentExitSource V K F ((reify p exits M lab tname).mapOp LePair.hi) ([] : List (V × Ty α)) p rkH EH)
    {ptys : K → Ty α} (hP : ∀ item ∈ P.blocks, isUC (ptys item.1) = true)
    (hQ : ∀ item ∈ Q.blocks, isUC (ptys item.1) = true)
    (hL : ∀ item ∈ ((reify p exits M lab tname).mapOp LePair.lo).blocks, isUC (ptys item.1) = true)
    (hH : ∀ item ∈ ((reify p exits M lab tname).mapOp LePair.hi).blocks, isUC (ptys item.1) = true)
    (he : ptys S.entryLabel = Pt) (he' : ptys S'.entryLabel = Pt) (heL : ptys SL.entryLabel = Pt)
    (heH : ptys SH.entryLabel = Pt) {ann ann' annL annH : V → Option (Ty α)}
    (hty : argsTypedD P exits [] ptys D ann = true) (hty' : argsTypedD Q exits [] ptys D ann' = true)
    (htyL : argsTypedD ((reify p exits M lab tname).mapOp LePair.lo) exits [] ptys D annL = true)
    (htyH : argsTypedD ((reify p exits M lab tname).mapOp LePair.hi) exits [] ptys D annH = true)
    {gP : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile P).blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile Q).blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    {gL : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile ((reify p exits M lab tname).mapOp LePair.lo)).blocks.length
      exits.length ((entryIns p Pt []).map Prod.fst).length}
    {gH : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile ((reify p exits M lab tname).mapOp LePair.hi)).blocks.length
      exits.length ((entryIns p Pt []).map Prod.fst).length}
    (acc : compile P exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gP)
    (acc' : compile Q exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gQ)
    (accL : compile ((reify p exits M lab tname).mapOp LePair.lo) exits
      (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gL)
    (accH : compile ((reify p exits M lab tname).mapOp LePair.hi) exits
      (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gH)
    {τ τ' : Fin M.m → RTree α F} (hτ : Realizes M LePair.lo τ) (hτ' : Realizes M LePair.hi τ')
    (hRP : ∀ ch store v, store p = (encodeValue _ Pt v).map ULift.up →
      choiceObs pe ch P exits store (packedExitType (List.ofFn D)) = obs _ (τ (M.init v)))
    (hRQ : ∀ ch store v, store p = (encodeValue _ Pt v).map ULift.up →
      choiceObs pe ch Q exits store (packedExitType (List.ofFn D)) = obs _ (τ' (M.init v))) :
    OrderedRegionValidity pe (labelRel le) (S.compiled_hasType' he hty acc) (S'.compiled_hasType' he' hty' acc') :=
  orderedRegionValidity_of_machine hsig M lab tname H S S' SL SH hP hQ hL hH he he' heL heH hty hty' htyL htyH acc acc' accL accH hτ hτ' hRP hRQ

/-- Actual observations depend only on the entry argument, not on the choice. -/
theorem choiceObs_entry' (hvis : ∀ f : F, ¬ IsPure pe f) {P : CFG V K F} {p : V} {rk : K → Nat} {E : K → Bool}
    (S : SilentExitSource V K F P ([] : List (V × Ty α)) p rk E)
    {exits : List K} {ptys : K → Ty α} (hP : ∀ item ∈ P.blocks, isUC (ptys item.1) = true) (Pt : Ty α)
    (he : ptys S.entryLabel = Pt) {D : Fin exits.length → Ty α} (ann : V → Option (Ty α))
    (hty : argsTypedD P exits [] ptys D ann = true)
    {gP : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile P).blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    (acc : compile P exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gP)
    (ch : Choice α F) (store : V → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F))) (v : CVal α F Pt)
    (hv : store p = (encodeValue _ Pt v).map ULift.up) :
    choiceObs pe ch P exits store (packedExitType (List.ofFn D)) =
      choiceObs pe noChoice P exits (entryStore v) (packedExitType (List.ofFn D)) :=
  choiceObs_entry hvis S hP Pt he ann hty acc ch store v hv

/-- **The canonical machine of two tables.** -/
theorem realized_of_obsLe' (hvis : ∀ f : F, ¬ IsPure pe f) {P Q : CFG V K F} {p : V} {rk rk' : K → Nat} {E E' : K → Bool}
    (S : SilentExitSource V K F P ([] : List (V × Ty α)) p rk E)
    (S' : SilentExitSource V K F Q ([] : List (V × Ty α)) p rk' E')
    {exits : List K} {ptys : K → Ty α} (hP : ∀ item ∈ P.blocks, isUC (ptys item.1) = true)
    (hQ : ∀ item ∈ Q.blocks, isUC (ptys item.1) = true) (Pt : Ty α) (he : ptys S.entryLabel = Pt)
    (he' : ptys S'.entryLabel = Pt) {D : Fin exits.length → Ty α} (ann ann' : V → Option (Ty α))
    (hty : argsTypedD P exits [] ptys D ann = true) (hty' : argsTypedD Q exits [] ptys D ann' = true)
    {gP : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile P).blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile Q).blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    (acc : compile P exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gP)
    (acc' : compile Q exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gQ) (hsig : LabelSig (α := α) le) (hPt : IsSum Pt) 
    (hfin : ∀ v : CVal α F Pt, {u | Reach (choiceTree pe noChoice P exits (entryStore (V := V) v)) u}.Finite)
    (hfin' : ∀ v : CVal α F Pt, {u | Reach (choiceTree pe noChoice Q exits (entryStore (V := V) v)) u}.Finite)
    (htot : ∀ (v : CVal α F Pt) u, Reach (choiceTree pe noChoice P exits (entryStore (V := V) v)) u →
      (∃ x : CVal α F (packedExitType (List.ofFn D)), u = pure (encodeValue _ _ x)) ∨
      ∃ (f : F) (a : CVal α F (instrSrc (τ := Ty α) f)) (k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
        u = Silmaril.Elgot.ITree.vis (LambdaSSA.Semantics.Interaction.Event.call f (encodeValue _ _ a)) k)
    (hle : ∀ v : CVal α F Pt, ObsLe le (choiceObs pe noChoice P exits (entryStore v) (packedExitType (List.ofFn D)))
      (choiceObs pe noChoice Q exits (entryStore v) (packedExitType (List.ofFn D)))) :
    ∃ (M : PMachine le D Pt) (τ τ' : Fin M.m → RTree α F), Realizes M LePair.lo τ ∧ Realizes M LePair.hi τ' ∧
      (∀ ch store v, store p = (encodeValue _ Pt v).map ULift.up →
        choiceObs pe ch P exits store (packedExitType (List.ofFn D)) = obs _ (τ (M.init v))) ∧
      (∀ ch store v, store p = (encodeValue _ Pt v).map ULift.up →
        choiceObs pe ch Q exits store (packedExitType (List.ofFn D)) = obs _ (τ' (M.init v))) :=
  realized_of_obsLe hvis S S' hP hQ Pt he he' ann ann' hty hty' acc acc' hsig hPt hfin hfin' htot hle

/-- **The converse** (#8429). -/
theorem obsLe_of_ordered' (hvis : ∀ f : F, ¬ IsPure pe f) {P Q : CFG V K F} {p : V} {rk rk' : K → Nat} {E E' : K → Bool}
    (S : SilentExitSource V K F P ([] : List (V × Ty α)) p rk E)
    (S' : SilentExitSource V K F Q ([] : List (V × Ty α)) p rk' E')
    {exits : List K} {ptys : K → Ty α} (Pt : Ty α) (he : ptys S.entryLabel = Pt)
    (he' : ptys S'.entryLabel = Pt) {D : Fin exits.length → Ty α} (ann ann' : V → Option (Ty α))
    (hty : argsTypedD P exits [] ptys D ann = true) (hty' : argsTypedD Q exits [] ptys D ann' = true)
    {gP : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile P).blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile Q).blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    (acc : compile P exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gP)
    (acc' : compile Q exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gQ) (hrefl : ∀ f, le f f = true)
    (htrans : ∀ f g h, le f g = true → le g h = true → le f h = true) (hsig : LabelSig (α := α) le)
    (h : OrderedRegionValidity pe (labelRel le) (S.compiled_hasType' he hty acc) (S'.compiled_hasType' he' hty' acc')) :
    ∀ v : CVal α F Pt, ObsLe le (choiceObs pe noChoice P exits (entryStore v) (packedExitType (List.ofFn D)))
      (choiceObs pe noChoice Q exits (entryStore v) (packedExitType (List.ofFn D))) :=
  obsLe_of_ordered hvis S S' Pt he he' ann ann' hty hty' acc acc' hrefl htrans hsig h

/-- **Ordered compiled validity from the observation order**, given the checks. -/
theorem ordered_of_obsLe' (hvis : ∀ f : F, ¬ IsPure pe f) {P Q : CFG V K F} {p : V} {rk rk' : K → Nat} {E E' : K → Bool}
    (S : SilentExitSource V K F P ([] : List (V × Ty α)) p rk E)
    (S' : SilentExitSource V K F Q ([] : List (V × Ty α)) p rk' E')
    {exits : List K} {ptys : K → Ty α} (hP : ∀ item ∈ P.blocks, isUC (ptys item.1) = true)
    (hQ : ∀ item ∈ Q.blocks, isUC (ptys item.1) = true) (Pt : Ty α) (he : ptys S.entryLabel = Pt)
    (he' : ptys S'.entryLabel = Pt) {D : Fin exits.length → Ty α} (ann ann' : V → Option (Ty α))
    (hty : argsTypedD P exits [] ptys D ann = true) (hty' : argsTypedD Q exits [] ptys D ann' = true)
    {gP : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile P).blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile Q).blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    (acc : compile P exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gP)
    (acc' : compile Q exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gQ) (hsig : LabelSig (α := α) le) (hPt : IsSum Pt) 
    (hfin : ∀ v : CVal α F Pt, {u | Reach (choiceTree pe noChoice P exits (entryStore (V := V) v)) u}.Finite)
    (hfin' : ∀ v : CVal α F Pt, {u | Reach (choiceTree pe noChoice Q exits (entryStore (V := V) v)) u}.Finite)
    (htot : ∀ (v : CVal α F Pt) u, Reach (choiceTree pe noChoice P exits (entryStore (V := V) v)) u →
      (∃ x : CVal α F (packedExitType (List.ofFn D)), u = pure (encodeValue _ _ x)) ∨
      ∃ (f : F) (a : CVal α F (instrSrc (τ := Ty α) f)) (k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
        u = Silmaril.Elgot.ITree.vis (LambdaSSA.Semantics.Interaction.Event.call f (encodeValue _ _ a)) k)
    (hR : ∀ M : PMachine le D Pt, ReifyChecked pe p exits ptys M) (hle : ∀ v : CVal α F Pt, ObsLe le (choiceObs pe noChoice P exits (entryStore v) (packedExitType (List.ofFn D)))
      (choiceObs pe noChoice Q exits (entryStore v) (packedExitType (List.ofFn D)))) :
    OrderedRegionValidity pe (labelRel le) (S.compiled_hasType' he hty acc) (S'.compiled_hasType' he' hty' acc') :=
  ordered_of_obsLe hvis S S' hP hQ Pt he he' ann ann' hty hty' acc acc' hsig hPt hfin hfin' htot hR hle

/-- **Observation-order completeness on the scoped fragment**, given the checks. -/
theorem ordered_iff_obsLe' (hvis : ∀ f : F, ¬ IsPure pe f) {P Q : CFG V K F} {p : V} {rk rk' : K → Nat} {E E' : K → Bool}
    (S : SilentExitSource V K F P ([] : List (V × Ty α)) p rk E)
    (S' : SilentExitSource V K F Q ([] : List (V × Ty α)) p rk' E')
    {exits : List K} {ptys : K → Ty α} (hP : ∀ item ∈ P.blocks, isUC (ptys item.1) = true)
    (hQ : ∀ item ∈ Q.blocks, isUC (ptys item.1) = true) (Pt : Ty α) (he : ptys S.entryLabel = Pt)
    (he' : ptys S'.entryLabel = Pt) {D : Fin exits.length → Ty α} (ann ann' : V → Option (Ty α))
    (hty : argsTypedD P exits [] ptys D ann = true) (hty' : argsTypedD Q exits [] ptys D ann' = true)
    {gP : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile P).blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile Q).blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    (acc : compile P exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gP)
    (acc' : compile Q exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some gQ) (hrefl : ∀ f, le f f = true)
    (htrans : ∀ f g h, le f g = true → le g h = true → le f h = true) (hsig : LabelSig (α := α) le)
    (hPt : IsSum Pt) 
    (hfin : ∀ v : CVal α F Pt, {u | Reach (choiceTree pe noChoice P exits (entryStore (V := V) v)) u}.Finite)
    (hfin' : ∀ v : CVal α F Pt, {u | Reach (choiceTree pe noChoice Q exits (entryStore (V := V) v)) u}.Finite)
    (htot : ∀ (v : CVal α F Pt) u, Reach (choiceTree pe noChoice P exits (entryStore (V := V) v)) u →
      (∃ x : CVal α F (packedExitType (List.ofFn D)), u = pure (encodeValue _ _ x)) ∨
      ∃ (f : F) (a : CVal α F (instrSrc (τ := Ty α) f)) (k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
        u = Silmaril.Elgot.ITree.vis (LambdaSSA.Semantics.Interaction.Event.call f (encodeValue _ _ a)) k) (hR : ∀ M : PMachine le D Pt, ReifyChecked pe p exits ptys M) :
    OrderedRegionValidity pe (labelRel le) (S.compiled_hasType' he hty acc) (S'.compiled_hasType' he' hty' acc') ↔
      ∀ v : CVal α F Pt, ObsLe le (choiceObs pe noChoice P exits (entryStore v) (packedExitType (List.ofFn D)))
      (choiceObs pe noChoice Q exits (entryStore v) (packedExitType (List.ofFn D))) :=
  ordered_iff_obsLe hvis S S' hP hQ Pt he he' ann ann' hty hty' acc acc' hrefl htrans hsig hPt hfin hfin' htot hR

end Compose

end Silmaril.Isotope.Bridge.NamedFlat
