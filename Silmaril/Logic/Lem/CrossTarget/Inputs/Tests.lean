module

import Silmaril.Logic.Lem.CrossTarget.Inputs.Thms
import Silmaril.Logic.Lem.Development.Targets.Instances
import Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive
import Silmaril.Logic.Lem.ToIsabelle.Tuple.Claims
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Two selections of a polymorphic client with varying import contracts -/

namespace Silmaril.Logic.Lem.CrossTarget.Inputs.Tests
open scoped Shallow
open Core
open Elaboration (World Primitives single Single)
open Development (pinned Contract)
open Development.Target (permitted)
open Standard.VerifiedTargets (Imports reduce restore restore_free includeImports)
open ToHOL.Shared (Goal)

set_option maxRecDepth 16384

private abbrev pred : Scheme := ⟨3, .arr (.param 0) (.arr (.param 1) (.arr (.param 2) .bool))⟩
private abbrev F := single pred

-- The designated runs can differ. Consequence below ranges over permitted tables.
private def defaultGate {T : TypeModel} (t : Surface.Target) : Model F
  | _, .fresh, _ => fun _ _ _ => t == .isabelle

private def base (t : Surface.Target) := World.start (Elaboration.Unavailable.Inactive.rules t) TypeModel.unit

private def gate (t : Surface.Target) : Primitives (base t) where
  frag := F
  symbolEq := Single.symbolEq pred
  names k := if k = ["A", "gate"] then some ⟨_, .fresh⟩ else none
  fresh _ _ _ := rfl
  unique k l _ h k' := by simp at h k'; exact h.1.trans k'.1.symm
  reference := defaultGate t
  implementation := defaultGate t
  correct := rfl
  abstractModel := fun [_] => defaultGate t

private def start (t : Surface.Target) := (base t).install (gate t)
private def registry : Elaboration.Registry :=
  [("A", {exports := .mk ["A"] [("gate", ["A", "gate"])] [], requires := []})]

private def files := lem_files% ["b.lem" => "import A
val helper : forall 'a 'b 'c. 'a -> 'b -> 'c -> bool
let {hol} helper x y z = A.gate y x z
val test : forall 'a 'b 'c. 'a -> 'b -> 'c -> bool
let {hol} test x y z = helper y x z
let {isabelle} test x y z = A.gate x y z
val gfirst : forall 'a. bool -> nat -> 'a -> bool
let gfirst x y z = test x y z
lemma first : forall x y z. gfirst x y z
val gsecond : forall 'a. nat -> bool -> 'a -> bool
let gsecond x y z = test x y z
lemma second : forall x y z. gsecond x y z
val gboth : forall 'a. bool -> bool -> 'a -> bool
let gboth x y z = test x y z
lemma both : forall x y z. gboth x y z"]

private def build (t : Surface.Target) :=
  Elaboration.buildWith t registry (start t) (Elaboration.Unavailable.Inactive.adapter t .unit).hooks 1 files.val
private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def run (isa : Bool) := (Shallow.success (build (target isa)) (by cases isa <;> lem_rfl)).val

example : ((run false).world.lookup ["B", "helper"]).isSome := by lem_rfl
example : ((run true).world.lookup ["B", "helper"]).isNone := by lem_rfl

private inductive Row where
  | first | second | both
  deriving DecidableEq

private def name : Row → String
  | .first => "first"
  | .second => "second"
  | .both => "both"

private def job (isa : Bool) (i : Row) : Goal (run isa) :=
  Goal.ofNamed _ (Shallow.namedObligation _ ["B", name i] (by cases isa <;> cases i <;> lem_rfl))

private def args : Row → Ctx 1 3
  | .first => Fin.cases .bool (Fin.cases .nat fun _ => .param 0)
  | .second => Fin.cases .nat (Fin.cases .bool fun _ => .param 0)
  | .both => Fin.cases .bool (Fin.cases .bool fun _ => .param 0)

private def ref (i : Row) : Ref F 1 := ⟨pred, .fresh, args i⟩
private def matrix (i : Row) : Sentence F :=
  ⟨1, 3, args i, .app (.app (.app (.global (ref i)) (.var 0)) (.var 1)) (.var 2)⟩

private abbrev e (isa : Bool) := (run isa).files.extension

private theorem imports (isa : Bool) : Imports (e isa) = (start (target isa)).frag := by cases isa <;> lem_rfl

private def slots (isa : Bool) : Hom F (Imports (e isa)) := (imports isa).symm ▸ Hom.right
private def eqSym (isa : Bool) : (Imports (e isa)).SymbolEq := (imports isa).symm ▸ (start (target isa)).symbolEq

private def selection (isa : Bool) : Selection (run isa) matrix where
  job := job isa
  slots := slots isa
  residual i := ((ToIsabelle.Tuple.compareMatrix (eqSym isa)
    (reduce (e isa) (job isa i).val.sentence) ((matrix i).map (slots isa))).get
      (by cases isa <;> cases i <;> lem_rfl)).down

attribute [local irreducible] run

-- Three observed instances of one polymorphic primitive. At two
-- infinite domains the implementations disagree even in the positive test.
private abbrev Bits := Row → Bool

private noncomputable def pick (unused : Bool) (v : Bits) (A B : Type) : Bool := by
  classical
  exact if Finite A then (if Finite B then v .both else v .first)
    else if Finite B then v .second else unused

private noncomputable def table (isa : Bool) (v : Bits) : @Model TypeModel.unit F
  | _, .fresh, δ => fun _ _ _ => pick isa v (δ 0).carrier (δ 1).carrier

section
local instance : TypeModel := .unit

private theorem atRow (isa : Bool) (v : Bits) (i : Row) (δ : TyEnv 1) :
    (ref i).eval (table isa v) δ = (fun _ _ _ => v i) := by
  funext x y z
  have a : Finite Bool := inferInstance
  have b : ¬Finite Nat := Infinite.not_finite
  cases i with
  | first => change pick isa v Bool Nat = _; simp only [pick, ite_eq_left a, ite_eq_right b]
  | second => change pick isa v Nat Bool = _; simp only [pick, ite_eq_right b, ite_eq_left a]
  | both => change pick isa v Bool Bool = _; simp only [pick, ite_eq_left a]

private theorem unequalTables (u v : Bits) : table false u ≠ table true v := by
  intro eq
  have bad := congrArg (fun M : Model F => M pred .fresh (fun _ => ⟨Nat, 0⟩) Nat.zero Nat.zero Nat.zero) eq
  change pick false u Nat Nat = pick true v Nat Nat at bad
  simp [pick, Infinite.not_finite] at bad

private theorem holds (isa : Bool) (v : Bits) (i : Row) :
    (matrix i).holds ⟨.unit, table isa v⟩ ↔ v i = true := by
  change (∀ (δ : TyEnv 1) (ρ : Env δ (args i)), (ref i).eval (table isa v) δ (ρ 0) (ρ 1) (ρ 2) = true) ↔ _
  simp only [atRow]
  exact ⟨fun h => h (fun _ => ⟨Bool, false⟩) (fun j => ((args i j).denote _).point), fun h _ _ => h⟩

private noncomputable def incoming (isa : Bool) (v : Bits) : Interpretation (start (target isa)).frag :=
  Development.join (Development.runtime (base (target isa))) (table isa v)

private noncomputable def contract (isa : Bool) (vs : Set Bits) : Contract (start (target isa)).frag :=
  ⟨incoming isa '' vs, ∅⟩

private def into (isa : Bool) : Hom (start (target isa)).frag (Imports (e isa)) :=
  (imports isa).symm ▸ Hom.id _

private def fromInputs (isa : Bool) : Hom (Imports (e isa)) (start (target isa)).frag :=
  (imports isa).symm ▸ Hom.id _

private noncomputable def input (isa : Bool) (v : Bits) : Interpretation (Imports (e isa)) :=
  (incoming isa v).reduct (fromInputs isa)

private theorem initial (isa : Bool) (J : Interpretation (Imports (e isa))) :
    (restore (e isa) J).reduct (e isa).hom = J.reduct (into isa) := by
  have eq : (e isa).hom = (into isa).comp (includeImports (e isa)) := by cases isa <;> lem_rfl
  rw [eq]
  exact congrArg (Interpretation.reduct (into isa)) (restore_free (e isa) J).2

private theorem admitted (isa : Bool) (vs : Set Bits) (J : Interpretation (Imports (e isa))) :
    permitted pinned (e isa) (contract isa vs) J ↔ ∃ v ∈ vs, input isa v = J := by
  have ok : Development.installs (e isa) = false := by cases isa <;> lem_rfl
  have solved := (Development.Target.hol.admitted_iff _ _ _ _).mp (restore_free (e isa) J).1
  erw [Development.Target.permitted_iff,
    Development.Target.hol.no_install_iff pinned _ (contract isa vs) (restore (e isa) J) ok, initial]
  constructor
  · rintro ⟨_, ⟨v, hv, eq⟩, _⟩
    refine ⟨v, hv, ?_⟩
    unfold input
    rw [eq]
    cases isa <;> lem_rfl
  · rintro ⟨v, hv, rfl⟩
    exact ⟨solved.1, ⟨v, hv, by cases isa <;> lem_rfl⟩, fun _ h => h.elim⟩

-- The reduct reads the original import in both linked worlds.
private theorem terms (isa : Bool) (v : Bits) :
    (input isa v).terms.reduct (selection isa).slots = table isa v := by cases isa <;> lem_rfl

private theorem projected (isa : Bool) (v : Bits) :
    (input isa v).reduct (selection isa).slots = ⟨.unit, table isa v⟩ :=
  congrArg (Interpretation.mk TypeModel.unit) (terms isa v)

private theorem joint (l r : Bool) (L R : Set Bits) (ps : Set Row)
    (matchBits : ∀ v ∈ R, ∃ u ∈ L, ∀ i ∈ insert .both ps, u i = v i) :
    Joint (selection l) pinned (contract l L) (selection r) pinned (contract r R) ps .both := by
  apply Joint.of_slots
  intro J ok
  obtain ⟨v, hv, rfl⟩ := (admitted _ _ _).mp ok
  obtain ⟨u, hu, same⟩ := matchBits v hv
  refine ⟨(input l u).terms, (admitted _ _ _).mpr ⟨u, hu, rfl⟩, ?_⟩
  intro i hi δ x hx
  obtain rfl := List.mem_singleton.mp (show x ∈ [ref i] from hx)
  erw [terms l u, terms r v, atRow, atRow, same i hi]

-- Two independently chosen input bits determine the three cases.
private def bits (a b : Bool) : Bits
  | .first => a
  | .second => b
  | .both => a && b

private def good : Set Bits := {v | ∃ a b, bits a b = v}

private def ps : Set Row := {.first, .second}

private theorem agree (l r : Bool) :
    Joint (selection l) pinned (contract l good) (selection r) pinned (contract r good) ps .both :=
  joint _ _ _ _ _ fun v hv => ⟨v, hv, fun _ _ => rfl⟩

private theorem onLeft : (selection false).Entails pinned (contract false good) ps .both := by
  refine ((selection false).entails_iff _ _ _ _).mpr fun J ok h => ?_
  obtain ⟨_, ⟨a, b, rfl⟩, rfl⟩ := (admitted _ _ _).mp ok
  rw [projected] at h ⊢
  apply (holds _ _ _).mpr
  exact Bool.and_eq_true_iff.mpr ⟨(holds _ _ _).mp (h .first (.inl rfl)),
    (holds _ _ _).mp (h .second (.inr rfl))⟩

private theorem onRight : (selection true).Entails pinned (contract true good) ps .both :=
  (agree false true).entails onLeft

private theorem models (isa : Bool) : ∃ M : (Development.linked (run isa) pinned (contract isa good)).Model,
    ∀ i, ((selection isa).job i).val.sentence.holds M.val := by
  have ok := (admitted isa good _).mpr ⟨bits true true, ⟨true, true, rfl⟩, rfl⟩
  refine ⟨⟨_, (Development.Target.permitted_iff _ _ _ _).mp ok⟩, fun i => ?_⟩
  apply ((selection isa).holds_iff _ _).mpr
  rw [projected, holds]; cases i <;> rfl

-- One extra implementation changes only the observed finite/finite case.
private def faulty : Bits := fun i => i != .both
private def widened := insert faulty good

-- Each individual premise can still be paired jointly with the goal.
private theorem separate (i : Row) (hi : i ∈ ps) :
    Joint (selection false) pinned (contract false good) (selection true) pinned (contract true widened) {i} .both := by
  apply joint
  rintro v (rfl | hv)
  · rcases hi with rfl | rfl
    · exact ⟨bits true false, ⟨_, _, rfl⟩, fun j hj => by rcases hj with rfl | rfl <;> rfl⟩
    · exact ⟨bits false true, ⟨_, _, rfl⟩, fun j hj => by rcases hj with rfl | rfl <;> rfl⟩
  · exact ⟨v, hv, fun _ _ => rfl⟩

private theorem refuted : ¬(selection true).Entails pinned (contract true widened) ps .both := by
  intro h
  have ok := (admitted true widened _).mpr ⟨faulty, .inl rfl, rfl⟩
  have fails := ((selection true).entails_iff _ _ _ _).mp h _ ok
  rw [projected] at fails
  apply Bool.false_ne_true
  exact (holds _ _ _).mp (fails fun i hi => (holds _ _ _).mpr (by rcases hi with rfl | rfl <;> rfl))

private theorem noPartner :
    ¬Joint (selection false) pinned (contract false good) (selection true) pinned (contract true widened) ps .both :=
  fun cover => refuted (cover.entails onLeft)

end

-- Translate each side only after selecting its own history.
private theorem rooms {t reg w fs u reg' w' gs} {b : Elaboration.Build t reg w fs}
    {c : Elaboration.Build u reg' w' gs} {ι : Type*} {G} {m : ι → Sentence G}
    {l : Selection b m} {r : Selection c m} {P C Q D as q}
    (out : Joint l P C r Q D as q) (back : Joint r Q D l P C as q)
    (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj (Development.linked b P C)).Entails
      (HOL4.FromLem.Family.sentence V '' ((fun i => i.val.sentence) '' (l.job '' as)))
      (HOL4.FromLem.Family.sentence V (l.job q).val.sentence) ↔
    (Development.isabelle.I.obj (Development.linked c Q D)).Entails
      (ToIsabelle.translate '' ((fun i => i.val.sentence) '' (r.job '' as)))
      (ToIsabelle.translate (r.job q).val.sentence) :=
  (Development.hol4_entails _ _ _ V).symm.trans
    ((out.entails_iff back).trans (Development.isabelle_entails _ _ _))

run_elab do
  for name in [``Selection.holds_iff, ``Selection.entails_iff, ``Joint.of_slots, ``Joint.entails, ``Joint.entails_iff,
      ``selection, ``unequalTables, ``models, ``onRight, ``rooms, ``separate, ``refuted, ``noPartner] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.CrossTarget.Inputs.Tests
