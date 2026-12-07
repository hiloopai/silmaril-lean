module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Complete.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscDependencies.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscFenceDependencies.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonCo.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.HbExport.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ReleaseSequence.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.CoherenceSupport.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse

open Cat ExactRf ExactRf.Semantics
open GuardBinding.Semantics.Decision (wireName)

@[local simp] private theorem boolSort : sortIs .bool .bool = true := rfl

private theorem activeBuild {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (h : build η e inv = some x) :
    (∀ a, x.active a = η.active (e a)) ∧ (∀ a, x.read a = η.set .r (e a)) ∧
    (∀ a, x.inverse a = e.symm (inv (e a))) ∧
    x.ordinary "sb" = some (fun a b => RC11.matrix η "sb" (e a) (e b)) ∧ emptyScFence η = true ∧
    (∀ a b, x.loc a b = η.rel .loc (e a) (e b)) ∧
    (∀ a b, x.po a b = η.rel .po (e a) (e b)) ∧ (∀ a b, x.asw a b = η.rel .asw (e a) (e b)) := by
  unfold build at h
  rw [Cached.evalBindings_eq] at h
  cases hbs : RC11.program.evalBindings η with
  | error err => simp [hbs, Except.toOption] at h
  | ok bs =>
    cases hsb : bs.lookup (.ordinary "sb") with
    | none => simp [hbs, hsb, Except.toOption] at h
    | some sb =>
      by_cases he : emptyScFence η = true
      · simp [hbs, hsb, he, Except.toOption] at h
        cases h
        simp [RC11.matrix, hbs, hsb, Except.toOption, he]
      · simp [hbs, he, Except.toOption] at h

private theorem builtNamed {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (key : String)
    (existsKey : ((RC11.program.evalBindings η).toOption.bind (fun bs => bs.lookup (.ordinary key))).isSome = true) :
    x.ordinary key = some (fun a b => RC11.matrix η key (e a) (e b)) := by
  unfold build at built
  rw [Cached.evalBindings_eq] at built
  cases hbs : RC11.program.evalBindings η with
  | error err => simp [hbs, Except.toOption] at built
  | ok bs =>
    cases hsb : bs.lookup (.ordinary "sb") with
    | none => simp [hbs, hsb, Except.toOption] at built
    | some sb =>
      by_cases he : emptyScFence η = true
      · simp [hbs, hsb, he, Except.toOption] at built
        cases built
        cases hk : bs.lookup (.ordinary key) with
        | none => simp [hbs, hk, Except.toOption] at existsKey
        | some r => simp [RC11.matrix, hbs, hk, Except.toOption]
      · simp [hbs, he, Except.toOption] at built

private theorem eventEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) (k : Nat) :
    evalTreeWith (algebra x) c (k+1) (CatSource.ev a.val) = some (.event a.val) := by
  have ev : PointerSupport.Semantics.eventId (wireName (PointerSupport.eventName a.val)) = some a.val := by
    decide +revert
  simp only [CatSource.ev, ctor, evalTreeWith, List.mapM_nil, pure_bind]
  have sort : sortIs event event = true := by decide
  simp [algebra, sort, ev]

private theorem eventOf_val (a : V) : eventOf a.val = some a := by
  simp [eventOf, a.isLt]

private theorem guardEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) (k : Nat) :
    evalTreeWith (algebra x) c (k+2) (CatSource.act a.val) = some (.bool (x.active a)) := by
  simp only [CatSource.act, ExactRf.guard, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil,
    eventEval, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  simp [algebra, eventOf_val, sortIs]

private theorem clockEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) (k : Nat) :
    evalTreeWith (algebra x) c (k+2) (CatSource.clock "sb_rf!184" a.val) = some (.int (x.noThinAirClock a)) := by
  simp only [CatSource.clock, ExactRf.ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil,
    eventEval, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  unfold algebra
  change (do
    let i ← eventOf a.val
    some (Value.int (x.noThinAirClock i))) = _
  rw [eventOf_val]
  rfl

private theorem sbEval (x : Extension) (c : MemoryAssertions.Capture) (a b : V) (k : Nat)
    (m : Matrix Branch.Rows) (h : x.ordinary "sb" = some m) :
    evalTreeWith (algebra x) c (k+2) (CatSource.sb a.val b.val) = some (.bool (m a b)) := by
  simp only [CatSource.sb, CatSource.rel, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil,
    eventEval, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  unfold algebra
  change (do
    let i ← eventOf a.val
    let j ← eventOf b.val
    let mat ← x.ordinary "sb"
    some (Value.bool (mat i j))) = _
  rw [eventOf_val, eventOf_val, h]
  rfl

private theorem typeEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) (k : Nat) :
    evalTreeWith (algebra x) c (k+2) (ExactRf.etype (CatSource.ev a.val)) =
      some (.eventType (if x.read a then .load else .store)) := by
  simp only [ExactRf.etype, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil,
    eventEval, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  unfold algebra
  change (do let i ← eventOf a.val; some (Value.eventType (if x.read i then .load else .store))) = _
  rw [eventOf_val]
  rfl

private theorem invEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) (k : Nat) :
    evalTreeWith (algebra x) c (k+2) (ExactRf.source (CatSource.ev a.val)) = some (.event (x.inverse a).val) := by
  simp only [ExactRf.source, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil,
    eventEval, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  unfold algebra
  change (do let i ← eventOf a.val; some (Value.event (x.inverse i).val)) = _
  rw [eventOf_val]
  rfl

private theorem rfEval (x : Extension) (c : MemoryAssertions.Capture) (a b : V) (k : Nat) :
    evalTreeWith (algebra x) c (k+5) (CatSource.rfMap a.val b.val) =
      some (.bool (x.read b && decide (x.inverse b = a))) := by
  simp only [CatSource.rfMap, CatSource.memoryKind, CatSource.typeTest, andT, orT, eq, ExactRf.b, app, ctor,
    evalTreeWith, List.mapM_cons, List.mapM_nil, typeEval, invEval, eventEval, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  have ex : (x.inverse b).val = a.val ↔ x.inverse b = a := Fin.val_inj
  have load : algebra x "constructor" (wireName "Load") eventType [] = some (.eventType .load) := by
    unfold algebra
    exact rfl
  have rmw : algebra x "constructor" (wireName "RMW") eventType [] = some (.eventType .rmw) := by
    unfold algebra
    exact rfl
  simp only [load, rmw, Option.bind_some]
  cases x.read b <;> by_cases h : (x.inverse b).val = a.val <;> simp [h, ← ex, algebra, Value.asBool]

private theorem sbTemplate (c : CatSource.Capture) (x : Extension) (a b : V)
    (leaves : SbRfLeaves c) (m : Matrix Branch.Rows) (hsb : x.ordinary "sb" = some m)
    (rank : (x.active a && x.active b && (m a b || (x.read b && decide (x.inverse b = a)))) = true →
      x.noThinAirClock a < x.noThinAirClock b) :
    (template c "sb_rf" a.val b.val).any (fun tree =>
      evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)) = true := by
  have hs : evalTreeWith (algebra x) c.rf.ast 53 (OrdinaryVerdicts.ref c "sb" a.val b.val) =
      some (.bool (m a b)) :=
    (evalMatchedWith _ _ _ _ _ (leaves a b).1).trans (sbEval x c.rf.ast a b 51 m hsb)
  have hr : evalTreeWith (algebra x) c.rf.ast 53 (OrdinaryVerdicts.ref c "rf-map" a.val b.val) =
      some (.bool (x.read b && decide (x.inverse b = a))) :=
    (evalMatchedWith _ _ _ _ _ (leaves a b).2).trans (rfEval x c.rf.ast a b 48)
  have ha := guardEval x c.rf.ast a 52
  have hb := guardEval x c.rf.ast b 52
  have hl := clockEval x c.rf.ast a 52
  have hright := clockEval x c.rf.ast b 52
  simp only [template, CatSource.implies, CatSource.lt, CatSource.union, andT, orT, ExactRf.b, app, Option.any,
    evalTreeWith, List.mapM_cons, List.mapM_nil, hs, hr, ha, hb, hl, hright, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  simp only [algebra, boolSort, ite_true, Value.asBool, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Option.map_eq_map, Option.map_some, List.any_cons, List.any_nil, List.all_cons,
    List.all_nil, id_eq, Bool.or_false, Bool.and_true, ← Bool.and_assoc, beq_iff_eq, Option.some.injEq,
    Value.bool.injEq]
  by_cases ht : (x.active a && x.active b && (m a b || (x.read b && decide (x.inverse b = a)))) = true
  · simp [rank ht]
  · have hf : (x.active a && x.active b && (m a b || (x.read b && decide (x.inverse b = a)))) = false :=
      Bool.eq_false_iff.mpr ht
    rw [hf]
    rfl

theorem sbRfSource {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (source : RC11.OrdinaryChecks η) (selector : SelectorAgreement η inv)
    (c : CatSource.Capture) (leaves : SbRfLeaves c) (a b : V) :
    (template c "sb_rf" a.val b.val).any (fun tree =>
      evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)) = true := by
  obtain ⟨active, read, inverse, sb, _⟩ := activeBuild built
  apply sbTemplate c x a b leaves _ sb
  intro live
  apply rank_of_build η e inv x built source
  rw [active, active, read, inverse] at live
  have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).1
  have h₂ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).2
  have hs : e.symm (inv (e b)) = a ↔ inv (e b) = e a := by
    constructor
    · intro h
      simpa using congrArg e h
    · intro h
      simp [h]
  have hrf := selector.rf (e a) (e b) h₁ h₂
  have hd : decide (e.symm (inv (e b)) = a) = decide (inv (e b) = e a) := by simp [hs]
  rw [hd, hrf] at live
  exact live

theorem checkedSelector {n : Nat} {η : Env n} {inverse : Fin n → Fin n}
    (ok : checkSelector η inverse = true) : SelectorAgreement η inverse := by
  obtain ⟨cls,grid⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro a
    simpa using List.all_eq_true.mp cls a (mem_vertices a)
  · intro a b ha hb
    have h := List.all_eq_true.mp (List.all_eq_true.mp grid a (mem_vertices a)) b (mem_vertices b)
    simpa [ha, hb] using h

theorem checkedSbRfLeaves {c : CatSource.Capture} (ok : checkSbRfLeaves c = true) : SbRfLeaves c := by
  intro a b
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp ok a (mem_vertices a)) b (mem_vertices b))

private theorem scClockEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) (k : Nat) :
    evalTreeWith (algebra x) c (k+2) (CatSource.clock "sc!185" a.val) = some (.int 0) := by
  simp only [CatSource.clock, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil,
    eventEval, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  unfold algebra
  change ((eventOf a.val).bind fun _ => some (Value.int 0)) = _
  rw [eventOf_val]
  rfl

private theorem falseRel (x : Extension) (c : MemoryAssertions.Capture) (a b : V) (k : Nat) (symbol : String)
    (isPsc : ["psc!167","psc_base!169","psc_f!168"].any (fun i => wireName i == wireName symbol) = true) :
    evalTreeWith (algebra x) c (k+2) (CatSource.rel symbol a.val b.val) = some (.bool false) := by
  simp [CatSource.rel, ua, app, evalTreeWith, eventEval, algebra, sortIs, eventOf_val, isPsc]

theorem scTemplate (c : CatSource.Capture) (x : Extension) (a b : V)
    (wire : ExactRf.matchesTree c.rf.ast 54
      ((CatSource.EcoRows.lhs c "psc" a.val b.val).getD c.rf.ast.terms.size) (psc a.val b.val) = true) :
    (template c "sc" a.val b.val).any (fun tree =>
      evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)) = true := by
  have hp : evalTreeWith (algebra x) c.rf.ast 54 (ref c "psc" a.val b.val) = some (.bool false) :=
    (evalMatchedWith _ _ _ _ _ wire).trans (falseRel x c.rf.ast a b 52 "psc!167" (by decide))
  have ha := guardEval x c.rf.ast a 52
  have hb := guardEval x c.rf.ast b 52
  have h₁ := scClockEval x c.rf.ast a 52
  have h₂ := scClockEval x c.rf.ast b 52
  simp only [template, CatSource.implies, CatSource.lt, andT, ExactRf.b, app, Option.any,
    evalTreeWith, List.mapM_cons, List.mapM_nil, ha, hb, hp, h₁, h₂,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  simp [algebra, Value.asBool]

theorem pscFenceTemplate (c : CatSource.Capture) (x : Extension) (a b : V) :
    (template c "psc_f" a.val b.val).any (fun tree =>
      evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)) = true := by
  have hp : evalTreeWith (algebra x) c.rf.ast 55 (pscF a.val b.val) = some (.bool false) :=
    falseRel x c.rf.ast a b 53 "psc_f!168" (by decide)
  simp only [template, eq, ExactRf.b, app, Option.any, evalTreeWith, List.mapM_cons, List.mapM_nil,
    hp, Option.bind_eq_bind, Option.pure_def, Option.bind_some, CatSource.bool]
  simp [algebra]

private theorem namedEval (x : Extension) (c : MemoryAssertions.Capture) (a b : V) (k : Nat)
    (symbol key : String) (m : Matrix Branch.Rows) (h : x.ordinary key = some m)
    (nonPsc : ["psc!167","psc_base!169","psc_f!168"].any (fun i => wireName i == wireName symbol) = false)
    (lookup : bindingNames.find? (fun (n,_) => wireName n == wireName symbol) = some (symbol,key)) :
    evalTreeWith (algebra x) c (k+2) (CatSource.rel symbol a.val b.val) = some (.bool (m a b)) := by
  simp [CatSource.rel, ua, app, evalTreeWith, eventEval, algebra, sortIs, eventOf_val, nonPsc, lookup, h]

private theorem andEval3 (x : Extension) (c : MemoryAssertions.Capture) (k : Nat) (p q r : Tree)
    (a b d : Bool) (ha : evalTreeWith (algebra x) c k p = some (.bool a))
    (hb : evalTreeWith (algebra x) c k q = some (.bool b))
    (hd : evalTreeWith (algebra x) c k r = some (.bool d)) :
    evalTreeWith (algebra x) c (k+1) (andT [p,q,r]) = some (.bool (a && b && d)) := by
  simp [andT, ExactRf.b, app, evalTreeWith, ha, hb, hd, algebra, Value.asBool, Bool.and_assoc]

private theorem orEvalList (x : Extension) (c : MemoryAssertions.Capture) (k : Nat) (is : List V)
    (term : V → Tree) (f : V → Bool)
    (h : ∀ i, evalTreeWith (algebra x) c k (term i) = some (.bool (f i))) :
    evalTreeWith (algebra x) c (k+1) (orT (is.map term)) = some (.bool (is.any f)) := by
  have first : (is.map term).mapM (evalTreeWith (algebra x) c k) = some (is.map (Value.bool ∘ f)) := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [h, ih]
  have second : (is.map (Value.bool ∘ f)).mapM Value.asBool = some (is.map f) := by
    clear first
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.mapM_cons, Function.comp_apply, Value.asBool, ih,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp [orT, ExactRf.b, app, evalTreeWith, first, algebra, second]

private theorem composeEval (x : Extension) (c : MemoryAssertions.Capture) (k : Nat) (a b : V)
    (l r : Nat → Nat → Tree) (L R : Matrix Branch.Rows)
    (hl : ∀ j : V, evalTreeWith (algebra x) c (k+2) (l a.val j.val) = some (.bool (L a j)))
    (hr : ∀ j : V, evalTreeWith (algebra x) c (k+2) (r j.val b.val) = some (.bool (R j b))) :
    evalTreeWith (algebra x) c (k+4) (CatSource.compose l r a.val b.val) =
      some (.bool ((vertices Branch.Rows).any fun j => x.active j && L a j && R j b)) := by
  have indices : List.range 6 = (vertices Branch.Rows).map Fin.val := rfl
  unfold CatSource.compose
  rw [indices, List.map_map]
  apply orEvalList
  intro j
  exact andEval3 x c (k+2) _ _ _ _ _ _ (guardEval x c j k) (hl j) (hr j)

private theorem negDiagEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) (p : Tree) (bit : Bool)
    (value : evalTreeWith (algebra x) c 54 p = some (.bool bit)) (no : (x.active a && bit) = false) :
    evalTreeWith (algebra x) c 56 (CatSource.notT (andT [CatSource.act a.val,p])) = some (.bool true) := by
  have act := guardEval x c a 52
  simp [CatSource.notT, andT, ExactRf.b, app, evalTreeWith, act, value, algebra, Value.asBool, no]

private theorem notTrueFalse (b : Bool) (h : ¬ b = true) : b = false := Bool.eq_false_iff.mpr h

private theorem ati1 {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (source : RC11.OrdinaryChecks η) (c : CatSource.Capture)
    (leaves : RemainingLeaves c) (a : V) :
    (template c "atomic1" a.val a.val).any (fun tree =>
      evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)) = true := by
  have binding := builtNamed built "eco" (by rfl)
  have val : evalTreeWith (algebra x) c.rf.ast 54 (ref c "eco" a.val a.val) =
      some (.bool (RC11.matrix η "eco" (e a) (e a))) :=
    (evalMatchedWith _ _ _ _ _ (leaves.ecoDiag a)).trans
      (namedEval x c.rf.ast a a 52 "eco!174" "eco" _ binding (by decide) (by decide))
  have no : (x.active a && RC11.matrix η "eco" (e a) (e a)) = false := by
    rw [(activeBuild built).1 a]
    apply notTrueFalse
    simpa [Matrix.Holds, Matrix.guard] using source.atomic1 (e a)
  simpa [template] using negDiagEval x c.rf.ast a _ _ val no

private theorem pivotReindex {n : Nat} (e : V ≃ Fin n) (f : Fin n → Bool) :
    ((vertices Branch.Rows).any fun j => f (e j)) = (vertices n).any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, mem_vertices, true_and]
  exact ⟨fun ⟨j,h⟩ => ⟨e j,h⟩, fun ⟨j,h⟩ => ⟨e.symm j,by simpa using h⟩⟩

private theorem diagSeq {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (c : CatSource.Capture) (a : V) (l r : String) (L R : Matrix n)
    (left : ∀ j : V, evalTreeWith (algebra x) c.rf.ast 52 (ref c l a.val j.val) = some (.bool (L (e a) (e j))))
    (right : ∀ j : V, evalTreeWith (algebra x) c.rf.ast 52 (ref c r j.val a.val) = some (.bool (R (e j) (e a))))
    (no : ¬ (((SimpleExpr.seq (.ref L) (.ref R)).eval η id).guard η.active).Holds (e a) (e a)) :
    evalTreeWith (algebra x) c.rf.ast 56
      (CatSource.notT (andT [CatSource.act a.val,CatSource.compose (ref c l) (ref c r) a.val a.val])) =
      some (.bool true) := by
  apply negDiagEval x c.rf.ast a _ _ (composeEval x c.rf.ast 50 a a (ref c l) (ref c r)
    (fun i j => L (e i) (e j)) (fun i j => R (e i) (e j)) left right)
  have inactive := (activeBuild built).1
  simp only [inactive]
  rw [pivotReindex e (fun j => η.active j && L (e a) j && R j (e a))]
  apply notTrueFalse
  simpa [Matrix.Holds, Matrix.guard, SimpleExpr.eval] using no

theorem ati2 {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (source : RC11.OrdinaryChecks η) (c : CatSource.Capture)
    (leaves : RemainingLeaves c) (a : V) :
    (template c "atomic2" a.val a.val).any (fun tree =>
      evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)) = true := by
  have lhs := fun j : V => (evalMatchedWith (algebra x) _ _ _ _ (leaves.fr a j)).trans
    (namedEval x c.rf.ast a j 50 "fr!175" "fr" _ (builtNamed built "fr" (by rfl)) (by decide) (by decide))
  have rhs := fun j : V => (evalMatchedWith (algebra x) _ _ _ _ (leaves.mo j a)).trans
    (namedEval x c.rf.ast j a 50 "mo!176" "mo" _ (builtNamed built "mo" (by rfl)) (by decide) (by decide))
  simpa [template] using diagSeq built c a "fr" "mo" _ _ lhs rhs (source.atomic2 (e a))

theorem cohTemplate {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (source : RC11.OrdinaryChecks η) (c : CatSource.Capture)
    (leaves : RemainingLeaves c) (a : V) :
    (template c "coh" a.val a.val).any (fun tree =>
      evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)) = true := by
  have lhs := fun j : V => (evalMatchedWith (algebra x) _ _ _ _ (leaves.hb a j)).trans
    (namedEval x c.rf.ast a j 50 "hb!177" "hb" _ (builtNamed built "hb" (by rfl)) (by decide) (by decide))
  have rhs := fun j : V => (evalMatchedWith (algebra x) _ _ _ _ (leaves.eco j a)).trans
    (namedEval x c.rf.ast j a 50 "eco!174" "eco" _ (builtNamed built "eco" (by rfl)) (by decide) (by decide))
  simpa [template] using diagSeq built c a "hb" "eco" _ _ lhs rhs (source.coherence (e a))

theorem pscTemplate (c : CatSource.Capture) (x : Extension) (a b : V) (leaves : RemainingLeaves c) :
    (template c "psc" a.val b.val).any (fun tree =>
      evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)) = true := by
  have hl := falseRel x c.rf.ast a b 53 "psc!167" (by decide)
  have hp : evalTreeWith (algebra x) c.rf.ast 53 (ref c "psc_base" a.val b.val) = some (.bool false) :=
    (evalMatchedWith _ _ _ _ _ (leaves.pscBase a b)).trans (falseRel x c.rf.ast a b 51 "psc_base!169" (by decide))
  have hf : evalTreeWith (algebra x) c.rf.ast 53 (ref c "psc_f" a.val b.val) = some (.bool false) :=
    (evalMatchedWith _ _ _ _ _ (leaves.pscFence a b)).trans (falseRel x c.rf.ast a b 51 "psc_f!168" (by decide))
  have ha := guardEval x c.rf.ast a 52
  have hb := guardEval x c.rf.ast b 52
  simp only [template, psc, eq, CatSource.gated, CatSource.union, andT, orT, ExactRf.b, app, Option.any,
    evalTreeWith, List.mapM_cons, List.mapM_nil, hl, hp, hf, ha, hb, Option.bind_eq_bind, Option.pure_def,
    Option.bind_some]
  simp [algebra, Value.asBool]

private theorem falseOr (c : CatSource.Capture) (x : Extension) (k : Nat) (t : Tree) (v : Bool)
    (h : evalTreeWith (algebra x) c.rf.ast (k+1) t = some (.bool v)) :
    evalTreeWith (algebra x) c.rf.ast (k+2) (CatSource.union (CatSource.bool false) t) = some (.bool v) := by
  simp [CatSource.union, CatSource.bool, orT, ExactRf.b, app, evalTreeWith, h, algebra, Value.asBool]

theorem pscBaseTemplate {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (c : CatSource.Capture) (a b : V) :
    (template c "psc_base" a.val b.val).any (fun tree =>
      evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)) = true := by
  let fhb : Matrix Branch.Rows := fun i j => RC11.matrix η "fhb" (e i) (e j)
  let hbf : Matrix Branch.Rows := fun i j => RC11.matrix η "hbf" (e i) (e j)
  let scb : Matrix Branch.Rows := fun i j => RC11.matrix η "scb" (e i) (e j)
  let l := fun i j => CatSource.union (CatSource.bool false) (CatSource.rel "fhb!173" i j)
  let tail := fun i j => CatSource.union (CatSource.bool false) (CatSource.rel "hbf!172" i j)
  let r := CatSource.compose (CatSource.rel "scb!170") tail
  let R : Matrix Branch.Rows := fun i j => (vertices Branch.Rows).any fun p => x.active p && scb i p && hbf p j
  have left : ∀ j : V, evalTreeWith (algebra x) c.rf.ast 52 (l a.val j.val) = some (.bool (fhb a j)) := by
    intro j
    exact falseOr c x 50 _ _ (namedEval x c.rf.ast a j 49 "fhb!173" "fhb" fhb
      (builtNamed built "fhb" (by rfl)) (by decide) (by decide))
  have right : ∀ j : V, evalTreeWith (algebra x) c.rf.ast 52 (r j.val b.val) = some (.bool (R j b)) := by
    intro j
    apply composeEval x c.rf.ast 48 j b (CatSource.rel "scb!170") tail scb hbf
    · intro i
      exact namedEval x c.rf.ast j i 48 "scb!170" "scb" scb
        (builtNamed built "scb" (by rfl)) (by decide) (by decide)
    · intro i
      exact falseOr c x 48 _ _ (namedEval x c.rf.ast i b 47 "hbf!172" "hbf" hbf
        (builtNamed built "hbf" (by rfl)) (by decide) (by decide))
  have val := composeEval x c.rf.ast 50 a b l r fhb R left right
  have active := (activeBuild built).1
  have no : (((vertices Branch.Rows).any fun j => x.active j && fhb a j && R j b) && x.active a && x.active b) = false := by
    cases hx : x.active a
    · simp
    · have hact : η.active (e a) = true := (active a).symm.trans hx
      have hbits := List.all_eq_true.mp (activeBuild built).2.2.2.2.1 (e a) (mem_vertices (e a))
      have noSc : η.set .sc (e a) = false := by
        have h : (!η.set .sc (e a) && !η.set .f (e a)) = true := by simpa [hact] using hbits
        simpa using (Bool.and_eq_true_iff.mp h).1
      simp [fhb, RC11.fhb_eq_false η (e a) _ noSc]
  have hL := falseRel x c.rf.ast a b 53 "psc_base!169" (by decide)
  have hA := guardEval x c.rf.ast a 52
  have hB := guardEval x c.rf.ast b 52
  change (some (eq (base a.val b.val) (CatSource.gated a.val b.val (CatSource.compose l r a.val b.val)))).any
    (fun tree => evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)) = true
  simp only [base, eq, CatSource.gated, andT, ExactRf.b, app, Option.any, evalTreeWith, List.mapM_cons,
    List.mapM_nil, hL, hA, hB, val, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  simp only [algebra, boolSort, ite_true, Value.asBool, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Option.map_eq_map, Option.map_some, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    ← Bool.and_assoc, no]
  rfl

theorem checkedRemaining {c : CatSource.Capture} (ok : checkRemainingLeaves c = true) : RemainingLeaves c := by
  simp only [checkRemainingLeaves, Bool.and_eq_true] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨diag,eco⟩,hb⟩,fr⟩,mo⟩,psc⟩,base⟩,fence⟩
  have grid {p : V → V → Bool} (h : ((vertices Branch.Rows).all fun a => (vertices Branch.Rows).all (p a)) = true)
      (a b : V) : p a b = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h a (mem_vertices a)) b (mem_vertices b)
  exact ⟨fun a => List.all_eq_true.mp diag a (mem_vertices a), grid eco, grid hb, grid fr,
    grid mo, grid psc, grid base, grid fence⟩

theorem templatesSource {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (source : RC11.OrdinaryChecks η) (selector : SelectorAgreement η inv)
    (c : CatSource.Capture) (cover : coverage c = true) (sb : SbRfLeaves c) (leaves : RemainingLeaves c) :
    proveTemplates c x = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have hm := (List.isPerm_iff.mp cover).mem_iff.mp (List.mem_map.mpr ⟨r,hr,rfl⟩)
  let pass := fun k a b => (template c k a b).any (fun tree =>
    evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)) = true
  have eq : pass r.key r.fromAid r.toAid ↔ pass r.ends.1 r.ends.2.1 r.ends.2.2 := Iff.rfl
  apply eq.mpr
  simp only [expected, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hm
  rcases hm with ⟨k,hk,a,ha,he⟩ | ⟨k,hk,a,ha,b,hb,he⟩
  · rw [← he]
    let v : V := ⟨a,ha⟩
    simp only [diagonals, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact cohTemplate built source c leaves v
    · exact ati1 built source c leaves v
    · exact ati2 built source c leaves v
  · rw [← he]
    let u : V := ⟨a,ha⟩
    let v : V := ⟨b,hb⟩
    simp only [equations, orders, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with (rfl | rfl | rfl) | (rfl | rfl)
    · exact pscTemplate c x u v leaves
    · exact pscBaseTemplate built c u v
    · exact pscFenceTemplate c x u v
    · exact scTemplate c x u v (leaves.psc u v)
    · exact sbRfSource built source selector c sb u v

private theorem locEval (x : Extension) (c : MemoryAssertions.Capture) (a b : V) (k : Nat) :
    evalTreeWith (algebra x) c (k+2) (CatSource.loc a.val b.val) = some (.bool (x.loc a b)) := by
  simp only [CatSource.loc, CatSource.rel, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil,
    eventEval, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  unfold algebra
  change (do
    let i ← eventOf a.val
    let j ← eventOf b.val
    some (Value.bool (x.loc i j))) = _
  rw [eventOf_val, eventOf_val]
  rfl

private theorem sbOtherValue {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (c : MemoryAssertions.Capture) (a b : V) :
    evalTreeWith (algebra x) c 56 (PscDependencies.sbOtherTree a b) = some (.bool true) := by
  have sb := sbEval x c a b 51 _ (activeBuild built).2.2.2.1
  have loc := locEval x c a b 50
  have notLoc : evalTreeWith (algebra x) c 53 (CatSource.notT (CatSource.loc a.val b.val)) =
      some (.bool (!x.loc a b)) := by
    simp [CatSource.notT, app, evalTreeWith, loc, algebra]
  have sub : evalTreeWith (algebra x) c 54 (andT [CatSource.sb a.val b.val,CatSource.notT (CatSource.loc a.val b.val)]) =
      some (.bool (RC11.matrix η "sb" (e a) (e b) && !x.loc a b)) := by
    simp [andT, ExactRf.b, app, evalTreeWith, sb, notLoc, algebra, Value.asBool]
  have rhs := andEval3 x c 54 _ _ _ _ _ _ sub (guardEval x c a 52) (guardEval x c b 52)
  have lhs := namedEval x c a b 53 "sb_neq_loc!171" "sb_neq_loc" _
    (builtNamed built "sb_neq_loc" (by rfl)) (by decide) (by decide)
  have agree := activeBuild built
  have valueEq : ((RC11.matrix η "sb" (e a) (e b) && !x.loc a b) && x.active a && x.active b) =
      RC11.matrix η "sb_neq_loc" (e a) (e b) := by
    rw [RC11.sb_other_loc_cell, agree.1, agree.1, agree.2.2.2.2.2.1]
    simp only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  simp only [PscDependencies.sbOtherTree, ExactRf.eq, ExactRf.b, app, evalTreeWith, List.mapM_cons, List.mapM_nil,
    lhs, CatSource.gated, rhs, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  simp [algebra, valueEq]

private theorem compSource {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (c : MemoryAssertions.Capture) (k : Nat) (a b : V)
    (l r : Nat → Nat → Tree) (L R : Matrix n)
    (hl : ∀ j : V, evalTreeWith (algebra x) c (k+2) (l a.val j.val) = some (.bool (L (e a) (e j))))
    (hr : ∀ j : V, evalTreeWith (algebra x) c (k+2) (r j.val b.val) = some (.bool (R (e j) (e b)))) :
    evalTreeWith (algebra x) c (k+4) (CatSource.compose l r a.val b.val) =
      some (.bool ((SimpleExpr.seq (.ref L) (.ref R)).eval η id (e a) (e b))) := by
  rw [composeEval x c k a b l r (fun i j => L (e i) (e j)) (fun i j => R (e i) (e j)) hl hr]
  simp only [SimpleExpr.eval, (activeBuild built).1]
  rw [pivotReindex e (fun j => η.active j && L (e a) j && R j (e b))]
  rfl

private theorem scbValue {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (c : MemoryAssertions.Capture) (a b : V) :
    evalTreeWith (algebra x) c 56 (PscDependencies.scbTree a b) = some (.bool true) := by
  let O := RC11.matrix η "sb_neq_loc"
  let H := RC11.matrix η "hb"
  let tail := (SimpleExpr.seq (.ref H) (.ref O)).eval η id
  have other (u v : V) (k : Nat) := namedEval x c u v k "sb_neq_loc!171" "sb_neq_loc" _
    (builtNamed built "sb_neq_loc" (by rfl)) (by decide) (by decide)
  have hb (u v : V) (k : Nat) := namedEval x c u v k "hb!177" "hb" _
    (builtNamed built "hb" (by rfl)) (by decide) (by decide)
  have inner (u : V) := compSource built c 46 u b CatSource.hb PscDependencies.sbOther H O
    (hb u · 46) (other · b 46)
  have seq := compSource built c 48 a b PscDependencies.sbOther
    (CatSource.compose CatSource.hb PscDependencies.sbOther) O tail (other a · 48) inner
  have sb := sbEval x c a b 51 _ (activeBuild built).2.2.2.1
  have loc := locEval x c a b 48
  have mo := namedEval x c a b 48 "mo!176" "mo" _ (builtNamed built "mo" (by rfl)) (by decide) (by decide)
  have fr := namedEval x c a b 48 "fr!175" "fr" _ (builtNamed built "fr" (by rfl)) (by decide) (by decide)
  have lhs := namedEval x c a b 53 "scb!170" "scb" _ (builtNamed built "scb" (by rfl)) (by decide) (by decide)
  have agree := activeBuild built
  have sub : evalTreeWith (algebra x) c 54 (CatSource.union (CatSource.sb a.val b.val) (CatSource.union
      (CatSource.compose PscDependencies.sbOther (CatSource.compose CatSource.hb PscDependencies.sbOther) a.val b.val)
      (CatSource.union (andT [CatSource.hb a.val b.val, CatSource.loc a.val b.val])
        (CatSource.union (CatSource.mo a.val b.val) (CatSource.fr a.val b.val))))) =
      some (.bool (((RC11.scbBody η).eval η id) (e a) (e b))) := by
    have hbCell : evalTreeWith (algebra x) c 50 (CatSource.hb a.val b.val) = some (.bool (H (e a) (e b))) := hb a b 48
    have moCell : evalTreeWith (algebra x) c 50 (CatSource.mo a.val b.val) = _ := mo
    have frCell : evalTreeWith (algebra x) c 50 (CatSource.fr a.val b.val) = _ := fr
    simp only [CatSource.union, orT, andT, ExactRf.b, app, evalTreeWith, List.mapM_cons,
      List.mapM_nil, sb, seq, hbCell, loc, moCell, frCell, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    simp [algebra, Value.asBool, RC11.scbBody, SimpleExpr.eval, Env.baseRel, H, O, tail, agree.2.2.2.2.2.1]
  have rhs := andEval3 x c 54 _ _ _ _ _ _ sub (guardEval x c a 52) (guardEval x c b 52)
  have valueEq : (((RC11.scbBody η).eval η id (e a) (e b)) && x.active a && x.active b) =
      RC11.matrix η "scb" (e a) (e b) := by
    rw [RC11.scb_cell, agree.1, agree.1]
    simp only [Matrix.guard, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  simp only [PscDependencies.scbTree, ExactRf.eq, ExactRf.b, app, evalTreeWith, List.mapM_cons, List.mapM_nil,
    lhs, CatSource.gated, rhs, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  simp [algebra, valueEq]

private theorem dependencyRoots (c : CatSource.Capture) (en : Enumerator.Capture) (x : Extension) (key : String)
    (indexed : PscDependencies.indexed c en = true)
    (value : ∀ a b, evalTreeWith (algebra x) c.rf.ast 56 (PscDependencies.tree key a b) = some (.bool true)) :
    PscDependencies.HoldsFamily c x key := by
  intro r hr hkey
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp indexed).2 r hr
  simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
  obtain ⟨a, _, b, _, both⟩ := one
  have shape : matchesTree c.rf.ast 56 r.term (PscDependencies.tree key a b) = true := by
    simpa [hkey] using (Bool.and_eq_true_iff.mp both).2
  exact (evalMatchedWith _ _ _ _ _ shape).trans (value a b)

theorem sbOtherRoots {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (c : CatSource.Capture) (en : Enumerator.Capture)
    (indexed : PscDependencies.indexed c en = true) : PscDependencies.HoldsFamily c x "sb_neq_loc" :=
  dependencyRoots c en x "sb_neq_loc" indexed (sbOtherValue built c.rf.ast)

theorem scbRoots {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (c : CatSource.Capture) (en : Enumerator.Capture)
    (indexed : PscDependencies.indexed c en = true) : PscDependencies.HoldsFamily c x "scb" :=
  dependencyRoots c en x "scb" indexed (scbValue built c.rf.ast)

private theorem noLiveSC {n : Nat} {η : Env n} (h : emptyScFence η = true) (a : Fin n) :
    η.active a = false ∨ η.set .sc a = false := by
  have one := List.all_eq_true.mp h a (mem_vertices a)
  cases ha : η.active a <;> simp_all

private theorem fenceValue {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (c : MemoryAssertions.Capture) (key : String) (a b : V) :
    evalTreeWith (algebra x) c 56 (PscFenceDependencies.tree key a b) = some (.bool true) := by
  have cut := noLiveSC (activeBuild built).2.2.2.2.1
  by_cases hk : key = "hbf"
  · have lhs := namedEval x c a b 53 "hbf!172" "hbf" _ (builtNamed built "hbf" (by rfl))
      (by decide) (by decide)
    simp only [RC11.hbf_eq_false η _ _ (cut (e b))] at lhs
    simp [PscFenceDependencies.tree, hk, ExactRf.eq, ExactRf.b, app, evalTreeWith, lhs, CatSource.bool, algebra]
  · have empty : RC11.matrix η "fhb" (e a) (e b) = false :=
      (cut (e a)).elim (RC11.fhb_eq_false_of_inactive η _ _) (RC11.fhb_eq_false η _ _)
    have lhs := namedEval x c a b 53 "fhb!173" "fhb" _ (builtNamed built "fhb" (by rfl))
      (by decide) (by decide)
    simp only [empty] at lhs
    simp [PscFenceDependencies.tree, hk, ExactRf.eq, ExactRf.b, app, evalTreeWith, lhs, CatSource.bool, algebra]

theorem fenceRoots {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (c : CatSource.Capture) (en : Enumerator.Capture)
    (indexed : PscFenceDependencies.indexed c en = true) : PscFenceDependencies.Holds c x := by
  intro r hr
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp indexed).2 r hr
  simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
  obtain ⟨a, _, b, _, both⟩ := one
  exact (evalMatchedWith _ _ _ _ _ (Bool.and_eq_true_iff.mp both).2).trans (fenceValue built c.rf.ast r.key a b)

private def frSum (x : Extension) (mo : Matrix Branch.Rows) (a b : V) : Bool :=
  (vertices Branch.Rows).any fun j => x.active j && (x.read a && decide (x.inverse a = j)) && mo j b

private theorem frBit {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : SelectorAgreement η inv) (a b : V) :
    RC11.matrix η "fr" (e a) (e b) =
      ((frSum x (fun i j => RC11.matrix η "mo" (e i) (e j)) a b && decide (a ≠ b)) && x.active a && x.active b) := by
  obtain ⟨active, read, inverse, _⟩ := activeBuild built
  rw [RC11.fr_cell, active, active]
  have distinct : (e a ≠ e b) ↔ a ≠ b := by simp
  rw [show decide (e a ≠ e b) = decide (a ≠ b) by simp [distinct]]
  cases ha : η.active (e a) <;> cases hb : η.active (e b) <;> simp only [Bool.false_and,
    Bool.and_false, Bool.true_and, Bool.and_true]
  cases hr : η.set .r (e a)
  · simp [frSum, read, hr]
  simp only [Bool.true_and]
  congr 1
  unfold frSum
  have pivots : (fun j : V => x.active j && (x.read a && decide (x.inverse a = j)) && RC11.matrix η "mo" (e j) (e b)) =
      fun j => η.active (e j) && η.rel .rf (e j) (e a) && RC11.matrix η "mo" (e j) (e b) := by
    funext j
    rw [active, read, inverse]
    have pick : e.symm (inv (e a)) = j ↔ inv (e a) = e j := by
      constructor
      · intro h
        simpa using congrArg e h
      · intro h
        simp [h]
    cases hj : η.active (e j)
    · simp
    · simp [pick, selector.rf (e j) (e a) hj ha]
  rw [pivots]
  exact (pivotReindex e (fun j => η.active j && η.rel .rf j (e a) && RC11.matrix η "mo" j (e b))).symm

private theorem eqEval (x : Extension) (c : MemoryAssertions.Capture) (k : Nat) (p q : Tree) (a b : Bool)
    (left : evalTreeWith (algebra x) c k p = some (.bool a))
    (right : evalTreeWith (algebra x) c k q = some (.bool b)) :
    evalTreeWith (algebra x) c (k+1) (eq p q) = some (.bool (decide (a = b))) := by
  simp [eq, ExactRf.b, app, evalTreeWith, left, right, algebra]

private theorem frValue {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : SelectorAgreement η inv) (c : MemoryAssertions.Capture) (a b : V) :
    evalTreeWith (algebra x) c 56 (Fr.tree (x.read a) a b) = some (.bool true) := by
  let M : Matrix Branch.Rows := fun i j => RC11.matrix η "mo" (e i) (e j)
  have val := frBit built selector a b
  have lhs : evalTreeWith (algebra x) c 55 (CatSource.fr a.val b.val) =
      some (.bool (RC11.matrix η "fr" (e a) (e b))) :=
    namedEval x c a b 53 "fr!175" "fr" _ (builtNamed built "fr" (by rfl)) (by decide) (by decide)
  cases read : x.read a
  · have empty : RC11.matrix η "fr" (e a) (e b) = false := by
      rw [val]
      simp [frSum, read]
    simp only [empty] at lhs
    change evalTreeWith (algebra x) c 56 (eq (CatSource.fr a.val b.val) (CatSource.bool false)) = _
    simp [eq, ExactRf.b, app, evalTreeWith, lhs, CatSource.bool, algebra]
  · have moEval (j : V) : evalTreeWith (algebra x) c 51 (CatSource.mo j.val b.val) = some (.bool (M j b)) :=
      namedEval x c j b 49 "mo!176" "mo" _ (builtNamed built "mo" (by rfl)) (by decide) (by decide)
    have comp := composeEval x c 49 a b (fun i j => CatSource.rfMap j i) CatSource.mo
      (fun i j => x.read i && decide (x.inverse i = j)) M (fun j => rfEval x c j a 46) moEval
    have neq : evalTreeWith (algebra x) c 53 (CatSource.notT (eq (CatSource.ev a.val) (CatSource.ev b.val))) =
        some (.bool (decide (a ≠ b))) := by
      simp [CatSource.notT, eq, ExactRf.b, app, evalTreeWith, eventEval, algebra, Fin.val_inj]
    have body : evalTreeWith (algebra x) c 54 (andT [CatSource.compose (fun i j => CatSource.rfMap j i)
        CatSource.mo a.val b.val, CatSource.notT (eq (CatSource.ev a.val) (CatSource.ev b.val))]) =
        some (.bool (frSum x M a b && decide (a ≠ b))) := by
      simp [andT, ExactRf.b, app, evalTreeWith, comp, neq, algebra, Value.asBool, frSum]
    have rhs : evalTreeWith (algebra x) c 55 (CatSource.gated a.val b.val
        (andT [CatSource.compose (fun i j => CatSource.rfMap j i) CatSource.mo a.val b.val,
          CatSource.notT (eq (CatSource.ev a.val) (CatSource.ev b.val))])) =
        some (.bool (frSum x M a b && decide (a ≠ b) && x.active a && x.active b)) :=
      andEval3 x c 54 _ _ _ _ _ _ body (guardEval x c a 52) (guardEval x c b 52)
    change evalTreeWith (algebra x) c 56 (Fr.liveTree a b) = _
    unfold Fr.liveTree
    rw [eqEval x c 55 _ _ _ _ lhs rhs]
    change some (Value.bool (decide (RC11.matrix η "fr" (e a) (e b) =
      (frSum x (fun i j => RC11.matrix η "mo" (e i) (e j)) a b && decide (a ≠ b) &&
        x.active a && x.active b)))) = _
    rw [val]
    simp

theorem frRoots {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : SelectorAgreement η inv) (c : CatSource.Capture) (en : Enumerator.Capture)
    (indexed : Fr.indexed c en = true) (reads : Fr.checkReads c x = true) : Fr.Holds c x := by
  intro r hr
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp indexed).2 r hr
  simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
  obtain ⟨a, _, b, _, read, atRead, both⟩ := one
  have source : Fr.readAt c a = some (x.read a) := beq_iff_eq.mp (List.all_eq_true.mp reads a (mem_vertices a))
  have cls : read = x.read a := Option.some.inj (atRead.symm.trans source)
  have shape := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp both).1).2
  rw [cls] at shape
  exact (evalMatchedWith _ _ _ _ _ shape).trans (frValue built selector c.rf.ast a b)

private theorem coClockEval (x : Extension) (clock : V → Int) (c : MemoryAssertions.Capture) (a : V) (k : Nat) :
    evalTreeWith (algebra (Mo.withClocks x clock)) c (k+2) (CatSource.coClk a.val) = some (.int (clock a)) := by
  simp only [CatSource.coClk, CatSource.clock, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil,
    eventEval, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  unfold algebra
  change (do let i ← eventOf a.val; some (Value.int (clock i))) = _
  rw [eventOf_val]
  rfl

private theorem writerEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) (k : Nat) :
    evalTreeWith (algebra x) c (k+4) (CatSource.memoryKind "Store" a.val) = some (.bool (!x.read a)) := by
  simp only [CatSource.memoryKind, CatSource.typeTest, orT, eq, ExactRf.b, app, ctor,
    evalTreeWith, List.mapM_cons, List.mapM_nil, typeEval, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  have store : algebra x "constructor" (wireName "Store") eventType [] = some (.eventType .store) := rfl
  have rmw : algebra x "constructor" (wireName "RMW") eventType [] = some (.eventType .rmw) := rfl
  simp only [store, rmw, Option.bind_some]
  cases x.read a <;> simp [algebra, Value.asBool]

private theorem coOrderEval (x : Extension) (clock : V → Int) (c : MemoryAssertions.Capture) (a b : V) :
    evalTreeWith (algebra (Mo.withClocks x clock)) c 54 (CatSource.coMap a.val b.val) =
      some (.bool (decide (clock a < clock b) && !x.read a && !x.read b && x.loc a b)) := by
  let y := Mo.withClocks x clock
  have ca : evalTreeWith (algebra y) c 52 (CatSource.coClk a.val) = some (.int (clock a)) := coClockEval x clock c a 50
  have cb : evalTreeWith (algebra y) c 52 (CatSource.coClk b.val) = some (.int (clock b)) := coClockEval x clock c b 50
  have lt : evalTreeWith (algebra y) c 53 (CatSource.lt (CatSource.coClk a.val) (CatSource.coClk b.val)) =
      some (.bool (decide (clock a < clock b))) := by
    simp [CatSource.lt, app, evalTreeWith, ca, cb, algebra]
  have wa : evalTreeWith (algebra y) c 53 (CatSource.memoryKind "Store" a.val) = some (.bool (!x.read a)) := writerEval y c a 49
  have wb : evalTreeWith (algebra y) c 53 (CatSource.memoryKind "Store" b.val) = some (.bool (!x.read b)) := writerEval y c b 49
  have loc : evalTreeWith (algebra y) c 53 (CatSource.loc a.val b.val) = some (.bool (x.loc a b)) := locEval y c a b 51
  change evalTreeWith (algebra y) c 54 _ = _
  simp [CatSource.coMap, andT, ExactRf.b, app, evalTreeWith, lt, wa, wb, loc, algebra, Value.asBool, Bool.and_assoc]

private theorem moValue {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (clock : Fin n → Int) (order : Mo.checkOrdering η clock = true)
    (c : MemoryAssertions.Capture) (a b : V) :
    evalTreeWith (algebra (Mo.withClocks x (clock ∘ e))) c 56 (Mo.tree (x.read a) (x.read b) a b) =
      some (.bool true) := by
  let y := Mo.withClocks x (clock ∘ e)
  have agree := activeBuild built
  obtain ⟨cls,grid⟩ := Bool.and_eq_true_iff.mp order
  have writer (i : V) : η.set .w (e i) = !x.read i := by
    have h : η.set .r (e i) ≠ η.set .w (e i) := by
      simpa using List.all_eq_true.mp cls (e i) (mem_vertices (e i))
    rw [agree.2.1]
    cases hr : η.set .r (e i) <;> cases hw : η.set .w (e i) <;> simp [hr, hw] at h ⊢
  have co := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp grid (e a) (mem_vertices (e a))) (e b) (mem_vertices (e b)))
  have lhs : evalTreeWith (algebra y) c 55 (CatSource.mo a.val b.val) =
      some (.bool (RC11.matrix η "mo" (e a) (e b))) :=
    namedEval y c a b 53 "mo!176" "mo" _ (builtNamed built "mo" (by rfl)) (by decide) (by decide)
  have bit : RC11.matrix η "mo" (e a) (e b) =
      ((decide (clock (e a) < clock (e b)) && !x.read a && !x.read b && x.loc a b) && x.active a && x.active b) := by
    rw [RC11.mo_cell, ← co, Mo.ordered, ← agree.1, ← agree.1, ← agree.2.2.2.2.2.1, writer, writer]
    cases x.read a <;> cases x.read b <;> simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  have actA : evalTreeWith (algebra y) c 54 (CatSource.act a.val) = some (.bool (x.active a)) := guardEval y c a 52
  have actB : evalTreeWith (algebra y) c 54 (CatSource.act b.val) = some (.bool (x.active b)) := guardEval y c b 52
  have rhs := andEval3 y c 54 _ _ _ _ _ _ (coOrderEval x (clock ∘ e) c a b) actA actB
  by_cases h : x.read a || x.read b
  · have zero : RC11.matrix η "mo" (e a) (e b) = false := by
      rw [bit]
      cases ha : x.read a <;> cases hb : x.read b <;> simp [ha, hb] at h ⊢
    have lit : evalTreeWith (algebra y) c 55 (CatSource.bool false) = some (.bool false) := rfl
    simpa [Mo.tree, h, zero] using eqEval y c 55 _ _ _ _ lhs lit
  · have live := eqEval y c 55 _ _ _ _ lhs rhs
    simpa [Mo.tree, h, CatSource.gated, bit, Function.comp_apply] using live

theorem moRoots {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (clock : Fin n → Int) (order : Mo.checkOrdering η clock = true)
    (c : CatSource.Capture) (en : Enumerator.Capture) (indexed : Mo.indexed c en = true)
    (reads : Fr.checkReads c x = true) : Mo.Holds c (Mo.withClocks x (clock ∘ e)) := by
  intro r hr
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp indexed).2 r hr
  simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
  obtain ⟨a, _, b, _, readA, atA, readB, atB, both⟩ := one
  have source (i : V) : Fr.readAt c i = some (x.read i) := beq_iff_eq.mp (List.all_eq_true.mp reads i (mem_vertices i))
  have shape := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp both).1).2
  rw [Option.some.inj (atA.symm.trans (source a)), Option.some.inj (atB.symm.trans (source b))] at shape
  exact (evalMatchedWith _ _ _ _ _ shape).trans (moValue built clock order c.rf.ast a b)

private theorem hbRecurrence {n : Nat} (η : Env n) (a b : Fin n) :
    RC11.matrix η "hb" a b =
      ((Hb.step η a b || ((vertices n).any fun j => η.active j && Hb.step η a j && RC11.matrix η "hb" j b)) &&
        η.active a && η.active b) := by
  let G := (Hb.step η).guard η.active
  have hb : RC11.matrix η "hb" = G.plus := RC11.hb_plus η
  have edge (i j : Fin n) : G.Holds i j ↔ η.active i = true ∧ η.active j = true ∧ Hb.step η i j = true := by
    simp [G, Matrix.Holds, Matrix.guard, Bool.and_assoc]
  have ends {i j : Fin n} (p : Relation.TransGen G.Holds i j) : η.active i = true ∧ η.active j = true := by
    induction p with
    | single h => exact ⟨(edge _ _).mp h |>.1, (edge _ _).mp h |>.2.1⟩
    | tail _ h ih => exact ⟨ih.1, (edge _ _).mp h |>.2.1⟩
  have unfoldPath (i j : Fin n) : G.plus.Holds i j ↔ Relation.TransGen G.Holds i j := Matrix.plus_iff G i j
  rw [hb]
  apply Bool.eq_iff_iff.mpr
  change G.plus.Holds a b ↔ _
  rw [unfoldPath]
  simp only [Bool.and_eq_true, Bool.or_eq_true_iff, List.any_eq_true, mem_vertices, true_and]
  constructor
  · intro path
    obtain ⟨aa,bb⟩ := ends path
    refine ⟨⟨?_, aa⟩,bb⟩
    induction path using Relation.TransGen.head_induction_on with
    | single h => exact Or.inl ((edge _ _).mp h).2.2
    | head h tail _ => exact Or.inr ⟨_, ⟨((edge _ _).mp h).2.1, ((edge _ _).mp h).2.2⟩, (unfoldPath _ _).mpr tail⟩
  · rintro ⟨⟨h | ⟨j, ⟨aj, p⟩, rest⟩, aa⟩, bb⟩
    · exact .single ((edge _ _).mpr ⟨aa,bb,h⟩)
    · exact Relation.TransGen.head ((edge _ _).mpr ⟨aa,aj,p⟩) ((unfoldPath _ _).mp rest)

private theorem hbStepEval {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (c : MemoryAssertions.Capture) (k : Nat) (a b : V) :
    evalTreeWith (algebra x) c (k+3) (CatSource.union (CatSource.sb a.val b.val) (CatSource.sw a.val b.val)) =
    some (.bool (Hb.step η (e a) (e b))) := by
  have sb : evalTreeWith (algebra x) c (k+2) (CatSource.sb a.val b.val) = _ := sbEval x c a b k _ (activeBuild built).2.2.2.1
  have sw : evalTreeWith (algebra x) c (k+2) (CatSource.sw a.val b.val) = _ :=
    namedEval x c a b k "sw!178" "sw" _ (builtNamed built "sw" (by rfl)) (by decide) (by decide)
  simp [CatSource.union, orT, ExactRf.b, app, evalTreeWith, sb, sw, algebra, Value.asBool, Hb.step]

private theorem hbValue {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (capture : CatSource.Capture) (a b : V) :
    ∀ t, Hb.tree capture "hb" a b = some t → evalTreeWith (algebra x) capture.rf.ast 56 t = some (.bool true) := by
  intro t ht
  let c := capture.rf.ast
  let step := fun i j => CatSource.union (CatSource.sb i j) (CatSource.sw i j)
  simp [Hb.tree, CatSource.template] at ht
  subst t
  change evalTreeWith (algebra x) c 56 _ = _
  have H (i j : V) (k : Nat) : evalTreeWith (algebra x) c (k+2) (CatSource.hb i.val j.val) = _ :=
    namedEval x c i j k "hb!177" "hb" _ (builtNamed built "hb" (by rfl)) (by decide) (by decide)
  have comp : evalTreeWith (algebra x) c 53 (CatSource.compose step CatSource.hb a.val b.val) =
      some (.bool ((vertices n).any fun j => η.active j && Hb.step η (e a) j && RC11.matrix η "hb" j (e b))) := by
    rw [show evalTreeWith (algebra x) c 53 (CatSource.compose step CatSource.hb a.val b.val) = _ from
      composeEval x c 49 a b step CatSource.hb (fun i j => Hb.step η (e i) (e j))
        (fun i j => RC11.matrix η "hb" (e i) (e j)) (fun j => hbStepEval built c 48 a j) (fun j => H j b 49)]
    simp only [(activeBuild built).1]
    rw [pivotReindex e (fun j => η.active j && Hb.step η (e a) j && RC11.matrix η "hb" j (e b))]
  have base : evalTreeWith (algebra x) c 53 (step a.val b.val) = _ := hbStepEval built c 50 a b
  have body : evalTreeWith (algebra x) c 54 (CatSource.union (step a.val b.val)
        (CatSource.compose step CatSource.hb a.val b.val)) = some (.bool (Hb.step η (e a) (e b) ||
          ((vertices n).any fun j => η.active j && Hb.step η (e a) j && RC11.matrix η "hb" j (e b)))) := by
    simp [CatSource.union, orT, ExactRf.b, app, evalTreeWith, base, comp, algebra, Value.asBool]
  have rhs := andEval3 x c 54 _ _ _ _ _ _ body (guardEval x c a 52) (guardEval x c b 52)
  have done := eqEval x c 55 _ _ _ _ (H a b 53) rhs
  simpa only [CatSource.gated, step, (activeBuild built).1, hbRecurrence η (e a) (e b), decide_true] using done

private theorem unionEval (x : Extension) (c : MemoryAssertions.Capture) (k : Nat) (p q : Tree) (a b : Bool)
    (l : evalTreeWith (algebra x) c k p = some (.bool a)) (r : evalTreeWith (algebra x) c k q = some (.bool b)) :
    evalTreeWith (algebra x) c (k+1) (CatSource.union p q) = some (.bool (a || b)) := by
  simp [CatSource.union, orT, ExactRf.b, app, evalTreeWith, l, r, algebra, Value.asBool]

private theorem gatedEq (x : Extension) (c : MemoryAssertions.Capture) (a b : V) (p q : Tree) (l r : Bool)
    (left : evalTreeWith (algebra x) c 55 p = some (.bool l))
    (right : evalTreeWith (algebra x) c 54 q = some (.bool r)) (equal : l = (r && x.active a && x.active b)) :
    evalTreeWith (algebra x) c 56 (eq p (CatSource.gated a.val b.val q)) = some (.bool true) := by
  have rhs := andEval3 x c 54 _ _ _ _ _ _ right (guardEval x c a 52) (guardEval x c b 52)
  change evalTreeWith (algebra x) c 56 (eq p (andT [q,CatSource.act a.val,CatSource.act b.val])) = _
  simpa only [equal, decide_true] using eqEval x c 55 _ _ _ _ left rhs

private theorem hbTemplate {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (inputs : Hb.checkInputs η e = true)
    (capture : CatSource.Capture) (key : String) (a b : V) (t : Tree) (shape : Hb.tree capture key a b = some t) :
    evalTreeWith (algebra x) capture.rf.ast 56 t = some (.bool true) := by
  by_cases h : key = "hb"
  · exact hbValue built capture a b t (h ▸ shape)
  let c := capture.rf.ast
  let prime := CatSource.rel "sw_prime!179" a.val b.val
  have agree := activeBuild built
  have prim := agree.2.2.2.2.2.2
  obtain ⟨noRelease, init⟩ := Bool.and_eq_true_iff.mp inputs
  have primeZero : RC11.matrix η "sw_prime" (e a) (e b) = false := by
    apply RC11.sw_prime_eq_false
    simpa using List.all_eq_true.mp noRelease (e a) (mem_vertices (e a))
  have primeEval (k : Nat) : evalTreeWith (algebra x) c (k+2) prime = some (.bool false) := by
    simpa only [prime, primeZero] using namedEval x c a b k "sw_prime!179" "sw_prime" _
      (builtNamed built "sw_prime" (by rfl)) (by decide) (by decide)
  by_cases sb : key = "sb"
  · simp [Hb.tree, sb, CatSource.HbRows.stepTemplate] at shape
    subst t
    have po : evalTreeWith (algebra x) c 53 (CatSource.po a.val b.val) = some (.bool (η.rel .po (e a) (e b))) := by
      simp only [CatSource.po, CatSource.rel, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil,
        eventEval, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      unfold algebra
      change (do let i ← eventOf a.val; let j ← eventOf b.val; some (Value.bool (x.po i j))) = _
      rw [eventOf_val, eventOf_val]
      exact congrArg (some ∘ Value.bool) (prim.1 a b)
    have k : evalTreeWith (algebra x) c 53 (CatSource.bool (a.val == 0 && b.val != 0)) =
        some (.bool (a.val == 0 && b.val != 0)) := by cases a.val == 0 && b.val != 0 <;> rfl
    have left : evalTreeWith (algebra x) c 55 (CatSource.sb a.val b.val) = _ := sbEval x c a b 53 _ agree.2.2.2.1
    apply gatedEq x c a b _ _ _ _ left (unionEval x c 53 _ _ _ _ po k)
    have initial := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp init a (mem_vertices a)) b (mem_vertices b))
    rw [RC11.sb_cell, agree.1, agree.1, ← initial]
    simp [Hb.initialEdge, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  by_cases sw : key = "sw"
  · simp [Hb.tree, sw, CatSource.HbRows.stepTemplate] at shape
    subst t
    have asw : evalTreeWith (algebra x) c 53 (CatSource.rel "asw!151" a.val b.val) = some (.bool (η.rel .asw (e a) (e b))) := by
      simp only [CatSource.rel, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil, eventEval,
        Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      unfold algebra
      change (do let i ← eventOf a.val; let j ← eventOf b.val; some (Value.bool (x.asw i j))) = _
      rw [eventOf_val, eventOf_val]
      exact congrArg (some ∘ Value.bool) (prim.2 a b)
    have left : evalTreeWith (algebra x) c 55 (CatSource.sw a.val b.val) = _ :=
      namedEval x c a b 53 "sw!178" "sw" _ (builtNamed built "sw" (by rfl)) (by decide) (by decide)
    apply gatedEq x c a b _ _ _ _ left (unionEval x c 53 _ _ _ _ (primeEval 51) asw)
    rw [RC11.sw_cell, primeZero, agree.1, agree.1]
    simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  by_cases sp : key = "sw_prime"
  · simp [Hb.tree, sp, CatSource.HbRows.stepTemplate] at shape
    subst t
    have lit : evalTreeWith (algebra x) c 55 (CatSource.bool false) = some (.bool false) := rfl
    exact eqEval x c 55 _ _ _ _ (primeEval 53) lit
  · simp [Hb.tree, h, CatSource.HbRows.stepTemplate] at shape

theorem hbRoots {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (inputs : Hb.checkInputs η e = true)
    (c : CatSource.Capture) (en : Enumerator.Capture) (indexed : Hb.indexed c en = true) : Hb.Holds c x := by
  intro r hr
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp indexed).2 r hr
  simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
  obtain ⟨a, _, b, _, term, ht, typed⟩ := one
  exact (evalMatchedWith _ _ _ _ _ typed).trans (hbTemplate built inputs c r.key a b term ht)

private theorem zeroEval (x : Extension) (c : MemoryAssertions.Capture) (t : Tree) (h : CatSource.zeroRef c = some t) :
    evalTreeWith (algebra x) c 55 t = some (.int 0) := by
  unfold CatSource.zeroRef at h
  cases ht : (List.range c.terms.size).find? (CatSource.isZero c) with
  | none => simp [ht] at h
  | some j =>
    have hj : c.terms[j]? = some (.int 0) := by
      have z := List.find?_some ht
      unfold CatSource.isZero at z
      split at z <;> simp_all
    have hp : t = .ref .int j := by simpa [ht, eq_comm] using h
    subst t
    rw [evalTreeWith, evalWith, hj]
    rfl

private theorem coSignEval (x : Extension) (clock : V → Int) (c : MemoryAssertions.Capture) (a : V)
    (z : Tree) (zero : CatSource.zeroRef c = some z) :
    evalTreeWith (algebra (Mo.withClocks x clock)) c 56 (CommonCo.signTree a z) = some (.bool (CommonCo.sign clock a)) := by
  let y := Mo.withClocks x clock
  have v : evalTreeWith (algebra y) c 55 (CatSource.coClk a.val) = some (.int (clock a)) := coClockEval x clock c a 53
  have zr := zeroEval y c z zero
  change evalTreeWith (algebra y) c 56 _ = _
  by_cases i : a.val == 0
  · simp [CommonCo.signTree, CommonCo.sign, i, eq, ExactRf.b, app, evalTreeWith, v, zr, algebra]
  · simp [CommonCo.signTree, CommonCo.sign, i, app, evalTreeWith, v, zr, algebra]

private theorem notEval (x : Extension) (c : MemoryAssertions.Capture) (k : Nat) (p : Tree) (v : Bool)
    (ev : evalTreeWith (algebra x) c k p = some (.bool v)) :
    evalTreeWith (algebra x) c (k+1) (CatSource.notT p) = some (.bool !v) := by
  simp [CatSource.notT, app, evalTreeWith, ev, algebra]

private theorem coApartEval (x : Extension) (clock : V → Int) (c : MemoryAssertions.Capture) (a b : V) :
    evalTreeWith (algebra (Mo.withClocks x clock)) c 56 (CommonCo.apartTree a b) =
      some (.bool (!CommonCo.guardApart x a b || decide (clock a ≠ clock b))) := by
  let y := Mo.withClocks x clock
  have ev : evalTreeWith (algebra y) c 53 (eq (CatSource.ev a.val) (CatSource.ev b.val)) =
      some (.bool (decide (a = b))) := by
    simp [eq, ExactRf.b, app, evalTreeWith, eventEval, algebra, Fin.val_inj]
  have distinct : evalTreeWith (algebra y) c 54 (CatSource.notT (eq (CatSource.ev a.val) (CatSource.ev b.val))) =
      some (.bool (decide (a ≠ b))) := by simpa using notEval y c 53 _ _ ev
  have ca : evalTreeWith (algebra y) c 53 (CatSource.coClk a.val) = some (.int (clock a)) := coClockEval x clock c a 51
  have cb : evalTreeWith (algebra y) c 53 (CatSource.coClk b.val) = some (.int (clock b)) := coClockEval x clock c b 51
  have same : evalTreeWith (algebra y) c 54 (eq (CatSource.coClk a.val) (CatSource.coClk b.val)) =
      some (.bool (decide (clock a = clock b))) := by
    simp [eq, ExactRf.b, app, evalTreeWith, ca, cb, algebra]
  have neq : evalTreeWith (algebra y) c 55 (CatSource.notT (eq (CatSource.coClk a.val) (CatSource.coClk b.val))) =
      some (.bool (decide (clock a ≠ clock b))) := by simpa using notEval y c 54 _ _ same
  have actA : evalTreeWith (algebra y) c 54 (CatSource.act a.val) = some (.bool (x.active a)) := guardEval y c a 52
  have actB : evalTreeWith (algebra y) c 54 (CatSource.act b.val) = some (.bool (x.active b)) := guardEval y c b 52
  have loc : evalTreeWith (algebra y) c 54 (CatSource.loc a.val b.val) = some (.bool (x.loc a b)) := locEval y c a b 52
  have guard : evalTreeWith (algebra y) c 55 (andT [CatSource.act a.val,CatSource.act b.val,
      CatSource.notT (eq (CatSource.ev a.val) (CatSource.ev b.val)),CatSource.loc a.val b.val]) =
      some (.bool (CommonCo.guardApart x a b)) := by
    simp [andT, ExactRf.b, app, evalTreeWith, actA, actB, distinct, loc, algebra, Value.asBool, CommonCo.guardApart, Bool.and_assoc]
  change evalTreeWith (algebra y) c 56 _ = _
  simp [CommonCo.apartTree, CatSource.implies, app, evalTreeWith, guard, neq, algebra]

theorem commonCoRoots (x : Extension) (clock : V → Int) (ok : CommonCo.checkClocks x clock = true)
    (c : CatSource.Capture) (en : Enumerator.Capture) (indexed : CommonCo.indexed c en = true) :
    CommonCo.Holds c (Mo.withClocks x clock) := by
  intro r hr
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp indexed).2 r hr
  simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
  obtain ⟨a, _, b, _, term, ht, typed⟩ := one
  refine (evalMatchedWith _ _ _ _ _ (Bool.and_eq_true_iff.mp typed).2).trans ?_
  obtain ⟨sign, apart⟩ := Bool.and_eq_true_iff.mp ok
  by_cases key : r.key == "clock"
  · simp only [CommonCo.tree, key, ite_true] at ht
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ht
    rw [coSignEval x clock c.rf.ast a z hz, List.all_eq_true.mp sign a (mem_vertices a)]
  · have termEq : term = CommonCo.apartTree a b := by simpa [CommonCo.tree, key, eq_comm] using ht
    have member : CommonCo.writes.contains a.val && CommonCo.writes.contains b.val := by
      simpa [key] using (Bool.and_eq_true_iff.mp typed).1
    have check := List.all_eq_true.mp (List.all_eq_true.mp apart a (mem_vertices a)) b (mem_vertices b)
    have value : (!CommonCo.guardApart x a b || decide (clock a ≠ clock b)) = true := by
      simpa only [← Bool.and_assoc, member, Bool.true_and] using check
    rw [termEq, coApartEval, value]

private theorem exportBuild {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (a b : V) : x.hbExport a b = RC11.exportedHb η (e a) (e b) := by
  unfold build at built
  rw [Cached.evalBindings_eq] at built
  cases hbs : RC11.program.evalBindings η with
  | error err => simp [hbs, Except.toOption] at built
  | ok bs =>
    cases hsb : bs.lookup (.ordinary "sb") with
    | none => simp [hbs, hsb, Except.toOption] at built
    | some sb =>
      by_cases he : emptyScFence η = true
      · simp [hbs, hsb, he, Except.toOption] at built
        cases built
        simp [RC11.exportedHb, hbs, Except.toOption]
      · simp [hbs, he, Except.toOption] at built

private theorem hbExportValue {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (clock : V → Int) (c : MemoryAssertions.Capture) (a b : V) :
    evalTreeWith (algebra (Mo.withClocks x clock)) c 56 (HbExport.tree a b) = some (.bool true) := by
  let y := Mo.withClocks x clock
  have left : evalTreeWith (algebra y) c 55 (CatSource.hbExport a.val b.val) = some (.bool (x.hbExport a b)) := by
    simp only [CatSource.hbExport, CatSource.rel, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil, eventEval,
      Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    unfold algebra
    change (do let i ← eventOf a.val; let j ← eventOf b.val; some (Value.bool (x.hbExport i j))) = _
    rw [eventOf_val, eventOf_val]
    rfl
  have right : evalTreeWith (algebra y) c 54 (CatSource.hb a.val b.val) =
      some (.bool (RC11.matrix η "hb" (e a) (e b))) :=
    namedEval y c a b 52 "hb!177" "hb" _ (builtNamed built "hb" (by rfl)) (by decide) (by decide)
  apply gatedEq y c a b _ _ _ _ left right
  change x.hbExport a b = (_ && x.active a && x.active b)
  rw [exportBuild built a b, RC11.exported_hb_eq, (activeBuild built).1, (activeBuild built).1]
  simp [Matrix.guard, Bool.and_assoc, Bool.and_comm]

theorem hbExportRoots {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (clock : V → Int) (s : ClockJoint.Slice)
    (ok : HbExport.exportIndexed s = true) : HbExport.Holds s.cat (Mo.withClocks x clock) := by
  intro r hr
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r hr
  simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
  obtain ⟨a, _, b, _, both⟩ := one
  exact (evalMatchedWith _ _ _ _ _ (Bool.and_eq_true_iff.mp both).1).trans (hbExportValue built clock s.cat.rf.ast a b)

private def rfBit (x : Extension) (a b : V) : Bool := x.read b && decide (x.inverse b = a)

private theorem rfBit_eq {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : SelectorAgreement η inv) {a b : V}
    (ha : η.active (e a) = true) (hb : η.active (e b) = true) : rfBit x a b = η.rel .rf (e a) (e b) := by
  obtain ⟨_, read, inverse, _⟩ := activeBuild built
  have same : e.symm (inv (e b)) = a ↔ inv (e b) = e a := by
    constructor
    · intro h
      simpa using congrArg e h
    · intro h
      simp [h]
  simpa [rfBit, read, inverse, same] using selector.rf (e a) (e b) ha hb

private def ecoSum (x : Extension) (L : Matrix Branch.Rows) (a b : V) : Bool :=
  (vertices Branch.Rows).any fun j => x.active j && L a j && rfBit x j b

private theorem ecoSum_eq {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : SelectorAgreement η inv) (L : Matrix n) (a b : V)
    (hb : η.active (e b) = true) : ecoSum x (fun i j => L (e i) (e j)) a b =
      (vertices n).any (fun j => η.active j && L (e a) j && η.rel .rf j (e b)) := by
  unfold ecoSum
  rw [← pivotReindex e (fun j => η.active j && L (e a) j && η.rel .rf j (e b))]
  congr 1
  funext j
  rw [(activeBuild built).1]
  cases hj : η.active (e j)
  · simp
  · rw [rfBit_eq built selector hj hb]

private theorem ecoValue {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : SelectorAgreement η inv) (c : MemoryAssertions.Capture) (a b : V) :
    evalTreeWith (algebra x) c 56 (Eco.tree a b) = some (.bool true) := by
  let M := RC11.matrix η "mo"
  let F := RC11.matrix η "fr"
  have mo (u v : V) (k : Nat) := namedEval x c u v k "mo!176" "mo" _
    (builtNamed built "mo" (by rfl)) (by decide) (by decide)
  have fr (u v : V) (k : Nat) := namedEval x c u v k "fr!175" "fr" _
    (builtNamed built "fr" (by rfl)) (by decide) (by decide)
  have mr := composeEval x c 46 a b CatSource.mo CatSource.rfMap (fun i j => M (e i) (e j)) (rfBit x)
    (mo a · 46) (fun j => rfEval x c j b 43)
  have frf := composeEval x c 46 a b CatSource.fr CatSource.rfMap (fun i j => F (e i) (e j)) (rfBit x)
    (fr a · 46) (fun j => rfEval x c j b 43)
  let R := rfBit x a b || (M (e a) (e b) || (F (e a) (e b) ||
    (ecoSum x (fun i j => M (e i) (e j)) a b || ecoSum x (fun i j => F (e i) (e j)) a b)))
  have rhs : evalTreeWith (algebra x) c 54 (Eco.body a.val b.val) = some (.bool R) := by
    have r := rfEval x c a b 48
    have m : evalTreeWith (algebra x) c 52 (CatSource.mo a.val b.val) = _ := mo a b 50
    have f : evalTreeWith (algebra x) c 51 (CatSource.fr a.val b.val) = _ := fr a b 49
    simp only [Eco.body, CatSource.union, orT, ExactRf.b, app, evalTreeWith, List.mapM_cons, List.mapM_nil,
      r, m, f, mr, frf, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    simp [algebra, Value.asBool, R, ecoSum, rfBit, M, F]
  have lhs := namedEval x c a b 53 "eco!174" "eco" _ (builtNamed built "eco" (by rfl)) (by decide) (by decide)
  apply gatedEq x c a b _ _ _ _ lhs rhs
  rw [RC11.eco_cell, (activeBuild built).1, (activeBuild built).1]
  cases ha : η.active (e a) <;> cases hb : η.active (e b) <;> simp only [Matrix.guard, ha, hb, Bool.false_and,
    Bool.and_false, Bool.true_and, Bool.and_true]
  simp [RC11.ecoBody, SimpleExpr.eval, Env.baseRel, R, M, F, rfBit_eq built selector ha hb,
    ecoSum_eq built selector _ a b hb, Bool.and_assoc]

theorem ecoRoots {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : SelectorAgreement η inv) (c : CatSource.Capture)
    (ok : Eco.exportIndexed c = true) : Eco.Holds c x := by
  intro r hr
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r hr
  simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
  obtain ⟨a, _, b, _, both⟩ := one
  exact (evalMatchedWith _ _ _ _ _ (Bool.and_eq_true_iff.mp both).1).trans (ecoValue built selector c.rf.ast a b)

private theorem starRecurrence {n : Nat} (η : Env n) (a b : Fin n) :
    RC11.matrix η "rfstar" a b = ((η.rel .rf a b || decide (a = b) ||
      (vertices n).any (fun j => η.active j && η.rel .rf a j && RC11.matrix η "rfstar" j b)) &&
      η.active a && η.active b) := by
  let G := (η.rel .rf).guard η.active
  have edge (i j : Fin n) : G.Holds i j ↔ η.active i = true ∧ η.active j = true ∧ η.rel .rf i j = true := by
    simp [G, Matrix.Holds, Matrix.guard, Bool.and_assoc]
  have ends {i j : Fin n} (p : Relation.TransGen G.Holds i j) : η.active i = true ∧ η.active j = true := by
    induction p with
    | single h => exact ⟨(edge _ _).mp h |>.1, (edge _ _).mp h |>.2.1⟩
    | tail _ h ih => exact ⟨ih.1, (edge _ _).mp h |>.2.1⟩
  have paths (i j : Fin n) : RC11.matrix η "rfstar" i j = true ↔
      (η.active i = true ∧ i = j) ∨ Relation.TransGen G.Holds i j := by
    rw [RC11.rfstar_cell]
    simp only [Bool.or_eq_true_iff, Bool.and_eq_true, decide_eq_true_eq]
    exact or_congr_right (Matrix.plus_iff G i j)
  apply Bool.eq_iff_iff.mpr
  rw [paths]
  simp only [Bool.and_eq_true, Bool.or_eq_true_iff, List.any_eq_true, mem_vertices, true_and, decide_eq_true_eq]
  constructor
  · rintro (⟨ha,rfl⟩ | path)
    · exact ⟨⟨Or.inl (Or.inr rfl),ha⟩,ha⟩
    · obtain ⟨ha,hb⟩ := ends path
      refine ⟨⟨?_,ha⟩,hb⟩
      induction path using Relation.TransGen.head_induction_on with
      | single h => exact Or.inl (Or.inl ((edge _ _).mp h).2.2)
      | head h tail _ => exact Or.inr ⟨_, ⟨((edge _ _).mp h).2.1, ((edge _ _).mp h).2.2⟩, (paths _ _).mpr (Or.inr tail)⟩
  · rintro ⟨⟨(rf | rfl) | ⟨j,⟨hj,h⟩,rest⟩,ha⟩,hb⟩
    · exact Or.inr (.single ((edge _ _).mpr ⟨ha,hb,rf⟩))
    · exact Or.inl ⟨ha,rfl⟩
    · have step := (edge _ _).mpr ⟨ha,hj,h⟩
      rcases (paths _ _).mp rest with ⟨_,rfl⟩ | tail
      · exact Or.inr (.single step)
      · exact Or.inr (Relation.TransGen.head step tail)

private theorem starValue {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : SelectorAgreement η inv) (c : MemoryAssertions.Capture) (a b : V) :
    evalTreeWith (algebra x) c 56 (eq (ReleaseSequence.rfstar a.val b.val)
      (CatSource.gated a.val b.val (ReleaseSequence.starBody a.val b.val))) = some (.bool true) := by
  let H := RC11.matrix η "rfstar"
  have star (i j : V) (k : Nat) : evalTreeWith (algebra x) c (k+2) (ReleaseSequence.rfstar i.val j.val) =
      some (.bool (H (e i) (e j))) := namedEval x c i j k "rfstar!182" "rfstar" _
      (builtNamed built "rfstar" (by rfl)) (by decide) (by decide)
  have seq := composeEval x c 49 a b CatSource.rfMap ReleaseSequence.rfstar (rfBit x) (fun i j => H (e i) (e j))
    (fun j => rfEval x c a j 46) (fun j => star j b 49)
  have ident : evalTreeWith (algebra x) c 53 (eq (CatSource.ev a.val) (CatSource.ev b.val)) =
      some (.bool (decide (e a = e b))) := by
    simp [eq, ExactRf.b, app, evalTreeWith, eventEval, algebra, Fin.val_inj]
  let sum := (vertices Branch.Rows).any fun j => x.active j && rfBit x a j && H (e j) (e b)
  have rhs : evalTreeWith (algebra x) c 54 (ReleaseSequence.starBody a.val b.val) =
      some (.bool (rfBit x a b || decide (e a = e b) || sum)) := by
    simp [ReleaseSequence.starBody, orT, ExactRf.b, app, evalTreeWith, rfEval x c a b 48, ident, seq, algebra,
      Value.asBool, rfBit, sum, Bool.or_assoc]
  apply gatedEq x c a b _ _ _ _ (star a b 53) rhs
  have sums (ha : η.active (e a) = true) : sum =
      (vertices n).any (fun j => η.active j && η.rel .rf (e a) j && H j (e b)) := by
    unfold sum
    rw [← pivotReindex e]
    congr 1
    funext j
    rw [(activeBuild built).1]
    cases hj : η.active (e j)
    · simp
    · rw [rfBit_eq built selector ha hj]
  change RC11.matrix η "rfstar" (e a) (e b) = _
  rw [starRecurrence, (activeBuild built).1, (activeBuild built).1]
  cases ha : η.active (e a) <;> cases hb : η.active (e b) <;>
    simp [ha, hb, rfBit_eq built selector, sums, H]

private theorem releasePrimeEmpty {n : Nat} {η : Env n} (cut : ReleaseSequence.checkTail η = true) (a b : Fin n) :
    RC11.matrix η "rs_prime" a b = false := by
  apply RC11.rs_prime_cut
  have h := List.all_eq_true.mp cut b (mem_vertices b)
  cases ha : η.active b <;> cases hw : η.set .w b <;> cases hn : η.set .na b <;> simp_all

private theorem releaseValue {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : SelectorAgreement η inv) (cut : ReleaseSequence.checkTail η = true)
    (c : MemoryAssertions.Capture) (a b : V) (key : String) (t : Tree)
    (shape : ReleaseSequence.template key a b = some t) : evalTreeWith (algebra x) c 56 t = some (.bool true) := by
  have prime (i j : V) (k : Nat) : evalTreeWith (algebra x) c (k+2) (ReleaseSequence.rsPrime i.val j.val) =
      some (.bool (RC11.matrix η "rs_prime" (e i) (e j))) := namedEval x c i j k "rs_prime!181" "rs_prime" _
      (builtNamed built "rs_prime" (by rfl)) (by decide) (by decide)
  unfold ReleaseSequence.template at shape
  split at shape
  · cases shape
    exact starValue built selector c a b
  · cases shape
    have lhs : evalTreeWith (algebra x) c 55 (ReleaseSequence.rsPrime a.val b.val) = some (.bool false) :=
      (prime a b 53).trans (by rw [releasePrimeEmpty cut])
    simpa using eqEval x c 55 _ _ _ _ lhs (show evalTreeWith (algebra x) c 55 (CatSource.bool false) = _ from rfl)
  · cases shape
    have star (i j : V) (k : Nat) : evalTreeWith (algebra x) c (k+2) (ReleaseSequence.rfstar i.val j.val) =
        some (.bool (RC11.matrix η "rfstar" (e i) (e j))) := namedEval x c i j k "rfstar!182" "rfstar" _
        (builtNamed built "rfstar" (by rfl)) (by decide) (by decide)
    have sub := compSource built c 50 a b ReleaseSequence.rsPrime ReleaseSequence.rfstar (RC11.matrix η "rs_prime")
      (RC11.matrix η "rfstar") (prime a · 50) (star · b 50)
    have lhs := namedEval x c a b 53 "rs!180" "rs" _ (builtNamed built "rs" (by rfl)) (by decide) (by decide)
    apply gatedEq x c a b _ _ _ _ lhs sub
    rw [RC11.rs_cell, (activeBuild built).1, (activeBuild built).1]
    simp [SimpleExpr.eval, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  · contradiction

theorem releaseRoots {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : SelectorAgreement η inv) (cut : ReleaseSequence.checkTail η = true)
    (s : ClockJoint.Slice) (ok : ReleaseSequence.indexed s = true) : ReleaseSequence.Holds s x := by
  intro r hr
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r hr
  simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
  obtain ⟨a, _, b, _, t, shape, both⟩ := one
  exact (evalMatchedWith _ _ _ _ _ (Bool.and_eq_true_iff.mp both).1).trans
    (releaseValue built selector cut s.cat.rf.ast a b r.key t shape)

private theorem threadBuild {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (a : V) : x.threadLabel a = threadLabel (η.set .i (e a)) := by
  unfold build at built
  cases hbs : (Cached.evalBindings η RC11.program).toOption with
  | none => simp [hbs] at built
  | some bs =>
    cases hsb : bs.lookup (.ordinary "sb") with
    | none => simp [hbs, hsb] at built
    | some sb =>
      by_cases he : emptyScFence η = true
      · simp [hbs, hsb, he] at built
        cases built
        rfl
      · simp [hbs, he] at built

private theorem tidEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) (k : Nat) :
    evalTreeWith (algebra x) c (k+2) (Race.tid a.val) = some (.int (x.threadLabel a)) := by
  simp only [Race.tid, CatSource.clock, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil, eventEval,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  unfold algebra
  change (do let i ← eventOf a.val; some (Value.int (x.threadLabel i))) = _
  rw [eventOf_val]
  rfl

private theorem extEval {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (threads : Race.checkThreads η = true)
    (c : MemoryAssertions.Capture) (a b : V) :
    evalTreeWith (algebra x) c 53 (Race.ext a.val b.val) = some (.bool (η.rel .ext (e a) (e b))) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp threads (e a) (mem_vertices _)) (e b) (mem_vertices _)
  have bit := beq_iff_eq.mp h
  have eqTid : evalTreeWith (algebra x) c 52 (eq (Race.tid a.val) (Race.tid b.val)) =
      some (.bool (decide (x.threadLabel a = x.threadLabel b))) := by
    simp [eq, ExactRf.b, app, evalTreeWith, tidEval, algebra]
  have nativeEq (i j : Int) : decide (i = j) = (i == j) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp [Race.ext, CatSource.notT, app, evalTreeWith, eqTid, algebra, threadBuild built, ← bit, bne, nativeEq]

private theorem raceLit (x : Extension) (c : MemoryAssertions.Capture) (k : Nat) (b : Bool) :
    evalTreeWith (algebra x) c (k+1) (CatSource.bool b) = some (.bool b) := by cases b <;> rfl

private theorem conflictValue {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (memory : Race.checkMemory η = true)
    (c : MemoryAssertions.Capture) (a b : V) :
    evalTreeWith (algebra x) c 56 (eq (Race.conflict a.val b.val)
      (CatSource.gated a.val b.val (Race.conflictBody a.val b.val (η.set .w (e a)) (η.set .w (e b))))) = some (.bool true) := by
  have lhs := namedEval x c a b 53 "conflict!166" "conflict" _ (builtNamed built "conflict" (by rfl)) (by decide) (by decide)
  have rhs : evalTreeWith (algebra x) c 54 (Race.conflictBody a.val b.val (η.set .w (e a)) (η.set .w (e b))) =
      some (.bool ((η.set .w (e a) || η.set .w (e b)) && x.loc a b)) := by
    have u := unionEval x c 52 _ _ _ _ (raceLit x c 51 (η.set .w (e a))) (raceLit x c 51 (η.set .w (e b)))
    have loc := locEval x c a b 51
    simp [Race.conflictBody, andT, ExactRf.b, app, evalTreeWith, u, loc, algebra, Value.asBool]
  apply gatedEq x c a b _ _ _ _ lhs rhs
  have mem (i : Fin n) := List.all_eq_true.mp memory i (mem_vertices i)
  rw [RC11.conflict_cell η (e a) (e b) (mem _) (mem _), (activeBuild built).1, (activeBuild built).1,
    (activeBuild built).2.2.2.2.2.1]
  simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

private theorem raceValue {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (threads : Race.checkThreads η = true) (c : MemoryAssertions.Capture) (a b : V) :
    evalTreeWith (algebra x) c 56 (eq (Race.race a.val b.val)
      (CatSource.gated a.val b.val (Race.raceBody a.val b.val (η.set .a (e a) && η.set .a (e b))))) = some (.bool true) := by
  let D := ((RC11.matrix η "conflict" (e a) (e b) && !RC11.matrix η "hb" (e a) (e b)) &&
    !RC11.matrix η "hb" (e b) (e a)) && !(η.set .a (e a) && η.set .a (e b))
  have lhs := namedEval x c a b 53 "race!165" "race" _ (builtNamed built "race" (by rfl)) (by decide) (by decide)
  have rhs : evalTreeWith (algebra x) c 54 (Race.raceBody a.val b.val (η.set .a (e a) && η.set .a (e b))) =
      some (.bool (η.rel .ext (e a) (e b) && D)) := by
    have ext := extEval built threads c a b
    have conf : evalTreeWith (algebra x) c 50 (Race.conflict a.val b.val) = _ :=
      namedEval x c a b 48 "conflict!166" "conflict" _ (builtNamed built "conflict" (by rfl)) (by decide) (by decide)
    have forward : evalTreeWith (algebra x) c 49 (CatSource.hb a.val b.val) = _ :=
      namedEval x c a b 47 "hb!177" "hb" _ (builtNamed built "hb" (by rfl)) (by decide) (by decide)
    have backward : evalTreeWith (algebra x) c 50 (CatSource.hb b.val a.val) = _ :=
      namedEval x c b a 48 "hb!177" "hb" _ (builtNamed built "hb" (by rfl)) (by decide) (by decide)
    simp [Race.raceBody, CatSource.notT, andT, ExactRf.b, app, evalTreeWith, ext, conf, forward, backward,
      raceLit x c 50 (η.set .a (e a) && η.set .a (e b)), algebra, Value.asBool, D]
  apply gatedEq x c a b _ _ _ _ lhs rhs
  rw [RC11.race_cell, (activeBuild built).1, (activeBuild built).1]
  simp [D, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem raceRoots {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (threads : Race.checkThreads η = true)
    (memory : Race.checkMemory η = true) (s : ClockJoint.Slice)
    (ok : Race.indexed s (fun a => η.set .w (e a)) (fun a => η.set .a (e a)) = true) : Race.Holds s x := by
  intro r hr
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r hr
  simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
  obtain ⟨a, _, b, _, t, shape, both⟩ := one
  have value : evalTreeWith (algebra x) s.cat.rf.ast 56 t = some (.bool true) := by
    unfold Race.template at shape
    split at shape
    · cases shape
      exact raceValue built threads s.cat.rf.ast a b
    · cases shape
      exact conflictValue built memory s.cat.rf.ast a b
    · contradiction
  exact (evalMatchedWith _ _ _ _ _ (Bool.and_eq_true_iff.mp both).1).trans value

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse
