module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms
import Silmaril.Languages.Starlark.Lists.GoDictionary.Growth.Thms
import Silmaril.Languages.Starlark.Lists.GoDictionary.Deletion.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Runtime

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoSet
open Silmaril.Languages.Starlark.Lists.GoSet.Runtime
open Silmaril.Languages.Starlark.Lists.GoDictionary hiding Error

private theorem projects_eq {heap operand out} (ran : Projects heap operand out) :
    project heap operand = out := by
  cases ran with
  | omitted => rfl
  | excluded no =>
    rename_i value
    cases value with
    | list address => exact (no .list address rfl).elim
    | tuple address => exact (no .tuple address rfl).elim
    | _ => rfl
  | missing found =>
    rename_i kind address
    cases kind <;> simp [project, SourceKind.operand, Heap.tupleFields, found]
  | items found items =>
    rename_i kind address cell values
    rcases cell with ⟨contents, frozen⟩
    cases items <;> simp [project, SourceKind.operand, Heap.tupleFields, found]
  | wrong found wrong =>
    rename_i kind address cell
    rcases cell with ⟨contents, frozen⟩
    cases kind <;> cases contents <;>
      first | exact (wrong _ .list).elim | exact (wrong _ .tuple).elim |
        simp [project, SourceKind.operand, Heap.tupleFields, found]

private theorem projects_run (heap : Heap) (operand : Option Value) :
    Projects heap operand (project heap operand) := by
  suffices ∃ out, Projects heap operand out by
    obtain ⟨out, ran⟩ := this
    exact projects_eq ran ▸ ran
  have checked (kind : SourceKind) (address : Address) : ∃ out, Projects heap (some (kind.operand address)) out := by
    cases found : heap[address]? with
    | none => exact ⟨_, .missing found⟩
    | some cell =>
      rcases cell with ⟨contents, frozen⟩
      cases kind <;> cases contents <;>
        first | exact ⟨_, .items found .list⟩ | exact ⟨_, .items found .tuple⟩ |
          exact ⟨_, .wrong found (fun _ read => by cases read)⟩
  cases operand with
  | none => exact ⟨_, .omitted⟩
  | some value =>
    cases value with
    | list address => exact checked .list address
    | tuple address => exact checked .tuple address
    | _ => exact ⟨_, .excluded (by intro kind address; cases kind <;> simp [SourceKind.operand])⟩

theorem projects_iff (heap : Heap) (operand : Option Value) (out : Except Error (List Value)) :
    Projects heap operand out ↔ project heap operand = out :=
  ⟨projects_eq, fun eq => eq ▸ projects_run heap operand⟩

private theorem checks_eq {key out} (checked : ChecksKey key out) : checkKey key = out := by
  cases checked with
  | scalar => rfl
  | unhashable notHashable => cases notHashable <;> rfl
  | excluded notScalar notUnhashable =>
    cases key with
    | scalar value => exact (notScalar value rfl).elim
    | _ => first | rfl | exact (notUnhashable .list).elim | exact (notUnhashable .dict).elim |
        exact (notUnhashable .set).elim | exact (notUnhashable .range).elim

private theorem checks_run (key : Value) : ChecksKey key (checkKey key) := by
  cases key with
  | scalar => exact .scalar
  | list => exact .unhashable .list
  | dict => exact .unhashable .dict
  | set => exact .unhashable .set
  | range => exact .unhashable .range
  | _ => exact .excluded (by simp) (fun impossible => by cases impossible)

private abbrev Valid (heap : Heap) (storage : Storage) : Prop :=
  Deletion.WellFormed storage.table ∧ Growth.Replayable heap storage.table.entries

private theorem empty_valid (heap : Heap) : Valid heap empty :=
  ⟨Deletion.empty_wellFormed _, Growth.empty_replayable heap⟩

private theorem insert_valid {heap : Heap} {storage next : Storage} {key : Value}
    (valid : Valid heap storage) (ran : GoSet.insert heap storage key = .ok next) : Valid heap next := by
  cases step : Deletion.set heap storage.table key (.scalar .none) with
  | error err => simp [GoSet.insert, step, Except.map] at ran
  | ok table =>
    have eq : Storage.mk table = next := by simpa [GoSet.insert, step, Except.map] using ran
    exact eq ▸ Deletion.set_valid heap storage.table table key (.scalar .none) valid.1 valid.2 step

private theorem collects_eq {heap fuel values storage out} (ran : Collects heap fuel values storage out)
    (valid : Valid heap storage) : collect heap fuel values storage = out := by
  induction ran with
  | done => simp [collect]
  | work => rfl
  | keyFault check => simp [collect, checks_eq check, bind, Except.bind]
  | insertFault check step =>
    have exec := (inserts_iff _ _ _ _ valid.1).mp step
    simp [collect, checks_eq check, exec, bind, Except.bind, Except.mapError]
  | next check step _ ih =>
    have exec := (inserts_iff _ _ _ _ valid.1).mp step
    simp [collect, checks_eq check, exec, bind, Except.bind, Except.mapError, ih (insert_valid valid exec)]

private theorem collects_run (heap : Heap) (fuel : Nat) (values : List Value) (storage : Storage)
    (valid : Valid heap storage) : Collects heap fuel values storage (collect heap fuel values storage) := by
  induction fuel generalizing values storage with
  | zero => cases values with
    | nil => exact .done
    | cons => exact .work
  | succ fuel ih =>
    cases values with
    | nil => exact .done
    | cons key tail =>
      have ck := checks_run key
      cases check : checkKey key with
      | error error =>
        simpa [collect, check, bind, Except.bind] using
          (@Collects.keyFault heap key error fuel tail storage (check ▸ ck))
      | ok accepted =>
        cases accepted
        cases step : GoSet.insert heap storage key with
        | error error =>
          have ran := (inserts_iff _ _ _ _ valid.1).mpr step
          simpa [collect, check, step, bind, Except.bind, Except.mapError] using
            (@Collects.insertFault heap key storage error fuel tail (check ▸ ck) ran)
        | ok next =>
          have ran := (inserts_iff _ _ _ _ valid.1).mpr step
          simpa [collect, check, step, bind, Except.bind, Except.mapError] using
            (Collects.next (check ▸ ck) ran (ih tail next (insert_valid valid step)))

private theorem constructor_eq {heap : Heap} {fuel : Nat} {values : List Value} {storage : Storage}
    {out : Except Error Storage} (ran : CollectsConstructor heap fuel values storage out) :
    collectConstructor heap fuel values storage = out := by
  induction ran with
  | done => simp [collectConstructor]
  | work => rfl
  | fault step => simp [collectConstructor, step, bind, Except.bind]
  | next step _ ih => simp [collectConstructor, step, bind, Except.bind, ih]

private theorem constructor_run (heap : Heap) (fuel : Nat) (values : List Value) (storage : Storage) :
    CollectsConstructor heap fuel values storage (collectConstructor heap fuel values storage) := by
  induction fuel generalizing values storage with
  | zero => cases values with
    | nil => exact .done
    | cons => exact .work
  | succ fuel ih =>
    cases values with
    | nil => exact .done
    | cons key tail =>
      cases step : insertConstructor heap storage key with
      | error => simpa [collectConstructor, step, bind, Except.bind] using (CollectsConstructor.fault step (fuel := fuel) (tail := tail))
      | ok after => simpa [collectConstructor, step, bind, Except.bind] using (CollectsConstructor.next step (ih tail after))

private theorem builds_eq {state : State} {values : List Value} {out : Except Error Storage}
    (ran : Builds state values out) : constructorCollector state values = out := by
  cases ran with
  | scalar flag build => simp [constructorCollector, flag, collects_eq build (empty_valid state.heap)]
  | methods flag build => simp [constructorCollector, flag, constructor_eq build]

private theorem builds_run (state : State) (values : List Value) :
    Builds state values (constructorCollector state values) := by
  cases flag : state.boundSearchIdentity
  · simpa [constructorCollector, flag] using (Builds.scalar flag (collects_run state.heap inputLimit values empty (empty_valid state.heap)))
  · simpa [constructorCollector, flag] using (Builds.methods flag (constructor_run state.heap inputLimit values empty))

theorem allocates_iff (state : State) (operand : Option Value) (out : Outcome Value) :
    Allocates state operand out ↔ Runtime.allocate operand state = out := by
  constructor
  · intro ran
    cases ran with
    | projectionFault read => simp [Runtime.allocate, projects_eq read, Except.bind]
    | memberFault read build | fresh read build =>
      simp [Runtime.allocate, projects_eq read, builds_eq build, Except.bind]
  · intro equal
    have read := projects_run state.heap operand
    cases projected : project state.heap operand with
    | error error =>
      exact (by simpa [Runtime.allocate, projected, Except.bind] using equal : .error error state = out) ▸
        Allocates.projectionFault (projected ▸ read)
    | ok values =>
      have build := builds_run state values
      cases built : constructorCollector state values with
      | error error =>
        exact (by simpa [Runtime.allocate, projected, built, Except.bind] using equal : .error error state = out) ▸
          Allocates.memberFault (projected ▸ read) (built ▸ build)
      | ok storage =>
        have same : .ok (.set state.heap.size) {state with heap := state.heap.push ⟨.set storage.elements, false⟩} = out := by
          simpa [Runtime.allocate, projected, built, Except.bind] using equal
        exact same ▸ Allocates.fresh (projected ▸ read) (built ▸ build)

theorem observes_iff (heap : Heap) (address : Address) (out : Except Error (List Value × Bool)) :
    Observes heap address out ↔ readCell heap address = out :=
  snapshot_observes_iff heap address out

theorem guards_iff (state : State) (address : Address) (out : Outcome Unit) :
    Guards state address out ↔ guardMutable address state = out := by
  have sound {out : Outcome Unit} (ran : Guards state address out) : guardMutable address state = out := by
    cases ran with
    | fault obs | frozen obs => simp [guardMutable, guardedMembers, (observes_iff ..).mp obs]
    | active obs hit | ready obs hit => simp [guardMutable, guardedMembers, (observes_iff ..).mp obs, hit]
  refine ⟨sound, fun equal => ?_⟩
  suffices ∃ out, Guards state address out by
    obtain ⟨_, ran⟩ := this
    exact ((sound ran).symm.trans equal) ▸ ran
  have read := (observes_iff state.heap address _).mpr rfl
  cases found : readCell state.heap address with
  | error => exact ⟨_, .fault (found ▸ read)⟩
  | ok pair =>
    rcases pair with ⟨values, frozen⟩
    cases frozen with
    | true => exact ⟨_, .frozen (found ▸ read)⟩
    | false =>
      by_cases active : address ∈ state.iterators
      · exact ⟨_, .active (found ▸ read) active⟩
      · exact ⟨_, .ready (found ▸ read) active⟩

private theorem guarded_error {state : State} {address : Address} {error : Error} :
    Guards state address (.error error state) ↔
      guardedMembers state.heap state.iterators address = .error error := by
  rw [guards_iff, guardMutable]
  cases guardedMembers state.heap state.iterators address <;> simp

private theorem guarded_ready {state : State} {address : Address} {members : List Value}
    (read : Observes state.heap address (.ok (members, false))) (inactive : address ∉ state.iterators) :
    guardedMembers state.heap state.iterators address = .ok members := by
  simp [guardedMembers, (observes_iff ..).mp read, inactive]

theorem editsMembers_iff (state : State) (address : Address)
    (plan : List Value → Except Error (Option (List Value)))
    (plans : List Value → Except Error (Option (List Value)) → Prop)
    (agree : ∀ members result, plans members result ↔ plan members = result) (out : Outcome Value) :
    EditsMembers state address plans out ↔ editMembers address plan state = out := by
  have sound {out} (h : EditsMembers state address plans out) : editMembers address plan state = out := by
    cases h with
    | guarded guard => simp [editMembers, guarded_error.mp guard, Except.bind]
    | fault read inactive runs | unchanged read inactive runs | replace read inactive runs =>
      simp [editMembers, guarded_ready read inactive, (agree ..).mp runs, Except.bind]
  refine ⟨sound, fun equal => ?_⟩
  suffices ∃ result, EditsMembers state address plans result by
    obtain ⟨_, ran⟩ := this
    exact ((sound ran).symm.trans equal) ▸ ran
  cases read : readCell state.heap address with
  | error error => exact ⟨_, .guarded (error := error) (guarded_error.mpr (by simp [guardedMembers, read]))⟩
  | ok pair =>
    rcases pair with ⟨members, _ | _⟩
    · by_cases active : address ∈ state.iterators
      · exact ⟨_, .guarded (error := .activeIteration address)
          (guarded_error.mpr (by simp [guardedMembers, read, active]))⟩
      · have observed := (observes_iff ..).mpr read
        cases planned : plan members with
        | error => exact ⟨_, .fault observed active ((agree ..).mpr planned)⟩
        | ok next =>
          cases next with
          | none => exact ⟨_, .unchanged observed active ((agree ..).mpr planned)⟩
          | some => exact ⟨_, .replace observed active ((agree ..).mpr planned)⟩
    · exact ⟨_, .guarded (error := .frozen address) (guarded_error.mpr (by simp [guardedMembers, read]))⟩

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Runtime
