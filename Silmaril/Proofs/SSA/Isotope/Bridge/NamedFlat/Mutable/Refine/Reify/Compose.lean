module

public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Reify.Run
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Reify.Extract
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Paired.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Thms

/-! # Proofs: ordered compiled validity from a reified machine -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open Morphism.SSAIter (OrderedRegionValidity)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity isUC)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv encodeValue)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree RAtom encEnv obs)

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- With no registers, the matched input is the entry argument. -/
theorem store_entry {p : V} {Pt : Ty α} (ρ : BoundEnv (CVal α F) (regsβ (entryIns p Pt [])))
    (store : V → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F)))
    (hs : ∀ i : Fin ((entryIns p Pt []).map Prod.fst).length,
      (encEnv ρ i.val).map ULift.up = store ((entryIns p Pt []).map Prod.fst)[i]) :
    store p = (encodeValue _ Pt (cast (by rfl) (ρ ⟨0, by simp⟩) : CVal α F Pt)).map ULift.up := by
  have h := (hs ⟨0, by simp⟩).symm
  simp only [encEnv] at h
  exact h

/-- **Repaired validity against a realized reading.** -/
theorem repaired_of_realized (hvis : ∀ f : F, ¬ IsPure pe f) {src src' : CFG V K F} {p : V} {rk rk' : K → Nat}
    {E E' : K → Bool} (S : SilentExitSource V K F src ([] : List (V × Ty α)) p rk E)
    (S' : SilentExitSource V K F src' ([] : List (V × Ty α)) p rk' E')
    {exits : List K} {ptys : K → Ty α} (hP : ∀ item ∈ src.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ src'.blocks, isUC (ptys item.1) = true) (Pt : Ty α) (he : ptys S.entryLabel = Pt)
    (he' : ptys S'.entryLabel = Pt) {D : Fin exits.length → Ty α} (ann ann' : V → Option (Ty α))
    (hty : argsTypedD src exits [] ptys D ann = true) (hty' : argsTypedD src' exits [] ptys D ann' = true)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile src).blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile src').blocks.length exits.length
      ((entryIns p Pt []).map Prod.fst).length}
    (acc : compile src exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some g)
    (acc' : compile src' exits (fun i => ((entryIns p Pt []).map Prod.fst)[i]) = some g')
    (t : CVal α F Pt → RTree α F)
    (h : ∀ ch store v, store p = (encodeValue _ Pt v).map ULift.up →
      choiceObs pe ch src exits store (packedExitType (List.ofFn D)) = obs _ (t v))
    (h' : ∀ ch store v, store p = (encodeValue _ Pt v).map ULift.up →
      choiceObs pe ch src' exits store (packedExitType (List.ofFn D)) = obs _ (t v)) :
    RepairedRegionValidity pe (S.compiled_hasType' he hty acc) (S'.compiled_hasType' he' hty' acc') :=
  (SilentExitSource.compiledRegionValidity_iff_choiceObs hvis S S' (by simp) hP hP' Pt he he' ann ann' hty hty'
    acc acc' _ _).mpr fun ch _ ρ store store' hs hs' => by
      rw [h ch store _ (store_entry ρ store hs), h' ch store' _ (store_entry ρ store' hs')]

/-- **Ordered compiled validity from a reified machine.** -/
theorem orderedRegionValidity_of_machine (hsig : LabelSig (α := α) le) {P Q : CFG V K F} {p : V}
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
  @orderedRegionValidity_of_pairedTable' α F ε _ _ pe le V K _ _ hsig P Q (reify p exits M lab tname) exits _ _
    gP gQ gL gH accL accH _ _ _ _ _ _
    (repaired_of_realized H.hvis S SL hP hL Pt he heL ann annL hty htyL acc accL (fun v => τ (M.init v)) hRP
      fun ch store v hv => choiceObs_reify H (fun _ => rfl) hτ ch store v hv _)
    (repaired_of_realized H.hvis SH S' hH hQ Pt heH he' annH ann' htyH hty' accH acc' (fun v => τ' (M.init v))
      (fun ch store v hv => choiceObs_reify H (fun φ => ((hsig _ _ φ.2).2).symm) hτ' ch store v hv _) hRQ)

/-- The valuation of entry argument `v`. -/
def entryEnv {p : V} {Pt : Ty α} (v : CVal α F Pt) : BoundEnv (CVal α F) (regsβ (entryIns p Pt ([] : List (V × Ty α)))) :=
  BoundEnv.snoc (A := Pt) (fun i => i.elim0) v

theorem entryEnv_matches {p : V} {Pt : Ty α} (v : CVal α F Pt) (store : V → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F)))
    (hv : store p = (encodeValue _ Pt v).map ULift.up) :
    ∀ i : Fin ((entryIns p Pt ([] : List (V × Ty α))).map Prod.fst).length,
      (encEnv (entryEnv (p := p) v) i.val).map ULift.up = store ((entryIns p Pt []).map Prod.fst)[i] := by
  intro i
  have hi : i = ⟨0, by simp⟩ := by
    obtain ⟨i, hi⟩ := i
    simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, zero_add, Nat.lt_one_iff] at hi
    subst hi
    rfl
  subst hi
  change _ = store p
  rw [hv]
  rfl

/-- **Actual observations depend only on the entry argument**, and not on the
choice. -/
theorem choiceObs_entry (hvis : ∀ f : F, ¬ IsPure pe f) {P : CFG V K F} {p : V} {rk : K → Nat} {E : K → Bool}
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
      choiceObs pe noChoice P exits (entryStore v) (packedExitType (List.ofFn D)) := by
  rw [choiceObs_irrelevant' hvis ch noChoice]
  exact (SilentExitSource.compiledRegionValidity_iff_choiceObs hvis S S (by simp) hP hP Pt he he ann ann hty hty
    acc acc (S.compiled_hasType' he hty acc) (S.compiled_hasType' he hty acc)).mp (by unfold RepairedRegionValidity; intros; rfl) noChoice
    (fun f hf => absurd hf (hvis f)) (entryEnv v) store (entryStore v) (entryEnv_matches v store hv)
    (entryEnv_matches v _ rfl)

/-- **The canonical machine of two tables**: from the observation order at
each entry argument, with finite reachable states and total left states. -/
theorem realized_of_obsLe (hvis : ∀ f : F, ¬ IsPure pe f) {P Q : CFG V K F} {p : V} {rk rk' : K → Nat} {E E' : K → Bool}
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
        choiceObs pe ch Q exits store (packedExitType (List.ofFn D)) = obs _ (τ' (M.init v))) := by
  obtain ⟨M, τ, τ', h1, h2, h3⟩ := exists_machine hsig hPt _ _ hle hfin hfin' htot
  refine ⟨M, τ, τ', h1, h2, fun ch store v hv => ?_, fun ch store v hv => ?_⟩
  · rw [choiceObs_entry hvis S hP Pt he ann hty acc ch store v hv, (h3 v).1]
    rfl
  · rw [choiceObs_entry hvis S' hQ Pt he' ann' hty' acc' ch store v hv, (h3 v).2]
    rfl

/-- **The converse** (#8429): ordered compiled validity gives the observation
order at every entry argument. -/
theorem obsLe_of_ordered (hvis : ∀ f : F, ¬ IsPure pe f) {P Q : CFG V K F} {p : V} {rk rk' : K → Nat} {E E' : K → Bool}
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
      (choiceObs pe noChoice Q exits (entryStore v) (packedExitType (List.ofFn D))) := fun v =>
  SilentExitSource.obsLe_of_orderedRegionValidity' hvis hrefl htrans hsig S S' Pt he he' hty hty' acc acc' _ _ h
    noChoice (entryEnv v) (entryStore v) (entryStore v) (entryEnv_matches v _ rfl) (entryEnv_matches v _ rfl)

/-- **Ordered compiled validity from the observation order**, when the
reifier's checks pass. -/
theorem ordered_of_obsLe (hvis : ∀ f : F, ¬ IsPure pe f) {P Q : CFG V K F} {p : V} {rk rk' : K → Nat} {E E' : K → Bool}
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
    OrderedRegionValidity pe (labelRel le) (S.compiled_hasType' he hty acc) (S'.compiled_hasType' he' hty' acc') := by
  obtain ⟨M, τ, τ', h1, h2, hRP, hRQ⟩ :=
    realized_of_obsLe hvis S S' hP hQ Pt he he' ann ann' hty hty' acc acc' hsig hPt hfin hfin' htot hle
  obtain ⟨lab, tname, H, ⟨rkL, EL, SL, annL, hL, heL, htyL, haccL⟩, ⟨rkH, EH, SH, annH, hH, heH, htyH, haccH⟩⟩ := hR M
  obtain ⟨gL, accL⟩ := Option.isSome_iff_exists.mp haccL
  obtain ⟨gH, accH⟩ := Option.isSome_iff_exists.mp haccH
  exact orderedRegionValidity_of_machine hsig M lab tname H S S' SL SH hP hQ hL hH he he' heL heH hty hty' htyL htyH
    acc acc' accL accH h1 h2 hRP hRQ

/-- **Observation-order completeness on the scoped fragment**, given the
reifier's checks. -/
theorem ordered_iff_obsLe (hvis : ∀ f : F, ¬ IsPure pe f) {P Q : CFG V K F} {p : V} {rk rk' : K → Nat} {E E' : K → Bool}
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
  ⟨obsLe_of_ordered hvis S S' Pt he he' ann ann' hty hty' acc acc' hrefl htrans hsig,
    ordered_of_obsLe hvis S S' hP hQ Pt he he' ann ann' hty hty' acc acc' hsig hPt hfin hfin' htot hR⟩

end Silmaril.Isotope.Bridge.NamedFlat
