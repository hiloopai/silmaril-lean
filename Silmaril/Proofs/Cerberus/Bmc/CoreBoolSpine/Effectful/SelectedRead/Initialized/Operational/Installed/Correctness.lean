module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Defs
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Thms
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Thms
import Silmaril.Cerberus.Mem.InitializedInt.Thms
import Silmaril.Cerberus.Core.MemoryTrace.Thms

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Proofs

open Core Core.Dynamics Core.MemoryTrace
open Mem.Concrete (nextIntAddress)

private def ptr (id addr : Int) : Val := .object (.pointer (.allocated id addr))
private def int (n : Int) : Val := .loaded (.specified (.integer n))

-- Both startup and the caller issue these requests. Keep the allocator
-- cursor for the next create, including the update of the last allocation.
private theorem prepare (m : Mem.Concrete.State) (pre : Prefix) (n : Int)
    (space : 0 < nextIntAddress m) (fresh : m.dead = []) (fits : Mem.Concrete.IntRange n) :
    ∃ a w : Mem.Concrete.State,
      (∀ k tags, memoryRequest m (.create pre) [integer 4, .ctype intTy] k tags =
        .memory "Create" a (.value (ptr m.nextId (nextIntAddress m))) k) ∧
      (∀ k tags, memoryRequest a .store [.ctype intTy, ptr m.nextId (nextIntAddress m), int n] k tags =
        .memory "Store" w (.value .unit)
          (.annotations [⟨k.findSome? (fun | .excluded i => some i | _ => none),
            [], true, nextIntAddress m, 4⟩] :: k)) ∧
      Mem.Concrete.InitializedInt.Holds w m.nextId (nextIntAddress m) n ∧
      w.nextId = m.nextId + 1 ∧ w.lastAddress = nextIntAddress m ∧ w.dead = [] := by
  let a : Mem.Concrete.State := Mem.Concrete.updateLastAllocation
    {Mem.Concrete.writeRepresentation (nextIntAddress m)
      (Mem.Concrete.plainBytes [none, none, none, none]) m with
      nextId := m.nextId + 1
      lastAddress := nextIntAddress m
      allocations := m.allocations.insert m.nextId
        {base := nextIntAddress m, size := 4, objectType := some intTy}
      lastUsed := some m.nextId}
    fun x => {x with readonlyKind := Mem.Concrete.readonlyKind pre}
  obtain ⟨_, _, bytes⟩ := Mem.Concrete.writeRepresentation_shape (nextIntAddress m)
    (Mem.Concrete.plainBytes [none, none, none, none]) m
  have live : Mem.Concrete.LiveInt a m.nextId (nextIntAddress m) := by
    constructor
    · simp [a, Mem.Concrete.updateLastAllocation, bytes, fresh]
    · simp [a, Mem.Concrete.updateLastAllocation]
  have aligned : nextIntAddress m % 4 = 0 := by unfold nextIntAddress; omega
  have hw := Mem.Concrete.store_int ∅ [] live fits
  refine ⟨a, _, ?_, ?_, Mem.Concrete.InitializedInt.of_store aligned live fits hw, ?_⟩
  · intro k tags
    have ha := Mem.Concrete.allocate_int tags [] m space
    change Mem.Concrete.allocateTyped tags m 4 intTy = _ at ha
    simp only [memoryRequest, integer, ha]
    rfl
  · intro k tags
    have write := Mem.Concrete.store_int tags [] live fits
    have access := Mem.Concrete.access_int tags [] live
    simp [memoryRequest, ptr, int, intTy, toMemory, objectMemory, Dynamics.intType,
      Mem.Concrete.intType, Mem.Concrete.unatomic] at write access ⊢
    simp [write, access]
    rfl
  · obtain ⟨_, _, storeBytes⟩ := Mem.Concrete.writeRepresentation_shape (nextIntAddress m)
      (Mem.Concrete.plainBytes (Mem.Concrete.encodeInteger 4 n)) a
    rw [storeBytes]
    simp [a, Mem.Concrete.updateLastAllocation, bytes, fresh]

variable (v : Signed) (b : Bool)

private def parent : List Frame := [.annotations [⟨none, [], true, 281474976710648, 4⟩]]
private def labels : Labels := CallReach.bodyLabels (mainBody v)
private def start : State := ⟨.globals [] Startup.execArguments ∅, [], {}⟩

private theorem main_decl :
    (file v b).funs.lookup main = some (.procedure .unknown none (.loaded .integer) [] (mainBody v)) := by
  simp [file, Map.ofList]
  have h : main.key ≠ reader.key := by decide
  exact (Map.lookup_insert_of_key_ne _ _ h).trans (Map.lookup_insert _ _ _)

private theorem reader_decl :
    (file v b).funs.lookup reader = some (.procedure .unknown none (.loaded .integer)
      [(formal, .object .pointer)] (readerBody v b)) := by
  simp [file, Map.ofList]

private theorem initial : Dynamics.initial (file v b) = .ok (start, labels v) := by
  have hm : (file v b).main = some main := rfl
  simp only [Dynamics.initial, hm, Option.bind_some, main_decl]
  rfl

private theorem startup :
    ∃ m : Mem.Concrete.State, m.nextId = 1 ∧ nextIntAddress m = 281474976710644 ∧ m.dead = [] ∧
      Local (file v b) (labels v) false start ["Create", "Store"]
        ⟨.effectExpr (mainBody v) ∅, parent, m⟩ := by
  obtain ⟨a, w, createReq, storeReq, _, hn, ha, hd⟩ :=
    prepare {} (.other "errno") 0 (by decide) rfl (by unfold Mem.Concrete.IntRange; decide)
  let c := Control.effectExpr (mainBody v) ∅
  refine ⟨{w with currentLocation := .other "Driver.drive"}, hn, ?_, hd, ?_⟩
  · change w.lastAddress - 4 - (w.lastAddress - 4) % 4 = _
    rw [ha]
    rfl
  refine .head (ev := none) (t := ⟨.enterMain Startup.execArguments ∅, [], {}⟩)
    (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [requestAux, awaitsScheduling]
  refine .head (ev := none) (t := ⟨.startup c, [], {}⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · have hm : (file v b).main = some main := rfl
    simp [requestAux, awaitsScheduling, hm, main_decl, c]
  refine .head (ev := some "Create") (rest := ["Store"])
    (t := ⟨.value (ptr 0 281474976710648), [.startupStore c], a⟩) (.memory ?_) ?_
  · simp [requestAux, awaitsScheduling]
    exact createReq _ _
  refine .head (ev := some "Store") (rest := [])
    (t := ⟨.value .unit, parent ++ [.startupEnter c], w⟩) (.memory ?_) ?_
  · simp [requestAux, awaitsScheduling]
    exact storeReq _ _
  refine .head (ev := none) (rest := []) (.update ?_) .refl
  simp [parent, requestAux, awaitsScheduling, c]

private def pointer := ptr 1 281474976710644
private def caller : Env := (∅ : Env).insert tmp pointer
private def callee : Env := (caller.insert formal pointer).insert flag (boolean b)

-- Decompose ordinary sequencing and the two pure operands of Create.
private theorem allocate (m : Mem.Concrete.State) :
    Local (file v b) (labels v) false ⟨.effectExpr (mainBody v) ∅, parent, m⟩ []
      ⟨.apply (.memory (.create (.other "tmp"))) [integer 4, .ctype intTy],
        .strongBind (.mk [] (.base (some tmp, .object .pointer))) (afterCreate v) ∅ :: parent, m⟩ := by
  let op := Prim.memory (.create (.other "tmp"))
  let k := Frame.strongBind (.mk [] (.base (some tmp, .object .pointer))) (afterCreate v) ∅ :: parent
  let a := Frame.arguments op [] [ty] ∅ :: k
  let t := Frame.arguments op [integer 4] [] ∅ :: k
  refine .head (ev := none) (t := ⟨.effectExpr create ∅, k, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [mainBody, k, requestAux, awaitsScheduling]
  refine .head (ev := none) (t := ⟨.pureExpr (.mk [] () (.val (.object (.integer 4)))) ∅, a, m⟩)
    (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [create, arguments, a, op, requestAux, awaitsScheduling]
  refine .head (ev := none) (t := ⟨.value (integer 4), a, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [requestAux, awaitsScheduling, runtimeValue, runtimeObject, integer]
  refine .head (ev := none) (t := ⟨.pureExpr ty ∅, t, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [a, t, requestAux, awaitsScheduling]
  refine .head (ev := none) (t := ⟨.value (.ctype intTy), t, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [ty, requestAux, awaitsScheduling, runtimeValue]
  refine .head (ev := none) (.next ?_ (by simp [Interleave.Plain])) .refl
  simp [t, k, op, requestAux, awaitsScheduling]

private def storeStack : List Frame :=
  .bound :: .strongBind (.mk [] (.base (none, .unit))) call caller :: parent

private theorem prepareStore (m : Mem.Concrete.State) :
    Local (file v b) (labels v) false
      ⟨.value pointer, .strongBind (.mk [] (.base (some tmp, .object .pointer))) (afterCreate v) ∅ :: parent, m⟩ []
      ⟨.apply (.memory .store) [.ctype intTy, pointer, int v.val], storeStack, m⟩ := by
  let k := Frame.strongBind (.mk [] (.base (none, .unit))) call caller :: parent
  let a := Frame.arguments (.memory .store) [] [ref, literal v] caller :: storeStack
  let t := Frame.arguments (.memory .store) [.ctype intTy] [literal v] caller :: storeStack
  let u := Frame.arguments (.memory .store) [.ctype intTy, pointer] [] caller :: storeStack
  refine .head (ev := none) (t := ⟨.effectExpr (afterCreate v) caller, parent, m⟩)
    (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [requestAux, awaitsScheduling, matchPattern, extendEnv, caller]
  refine .head (ev := none) (t := ⟨.effectExpr (.mk [] (.bound (store v))) caller, k, m⟩)
    (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [afterCreate, requestAux, awaitsScheduling, k]
  refine .head (ev := none) (t := ⟨.effectExpr (store v) caller, storeStack, m⟩)
    (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [requestAux, awaitsScheduling, storeStack, k]
  refine .head (ev := none) (t := ⟨.pureExpr ty caller, a, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [store, a, requestAux, awaitsScheduling, arguments]
  refine .head (ev := none) (t := ⟨.value (.ctype intTy), a, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [ty, requestAux, awaitsScheduling, runtimeValue]
  refine .head (ev := none) (t := ⟨.pureExpr ref caller, t, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [a, t, requestAux, awaitsScheduling]
  refine .head (ev := none) (t := ⟨.value pointer, t, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [ref, requestAux, awaitsScheduling, caller]
  refine .head (ev := none) (t := ⟨.pureExpr (literal v) caller, u, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [t, u, requestAux, awaitsScheduling]
  refine .head (ev := none) (t := ⟨.value (int v.val), u, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [literal, requestAux, awaitsScheduling, runtimeValue, runtimeLoaded, runtimeObject, int]
  refine .head (ev := none) (.next ?_ (by simp [Interleave.Plain])) .refl
  simp [u, requestAux, awaitsScheduling]

private def storedStack : List Frame :=
  .annotations [⟨none, [], true, 281474976710644, 4⟩] :: storeStack

private theorem initializeSlot (m : Mem.Concrete.State) (hn : m.nextId = 1)
    (ha : nextIntAddress m = 281474976710644) (hd : m.dead = []) :
    ∃ a w, Slot (profile v) w ∧
      Local (file v b) (labels v) false ⟨.effectExpr (mainBody v) ∅, parent, m⟩
        ["Create"] ⟨writeControl v, storeStack, a⟩ ∧
      MemoryTrace.Step (file v b) (labels v) false ⟨writeControl v, storeStack, a⟩
        (some "Store") ⟨.value .unit, storedStack, w⟩ := by
  obtain ⟨a, w, hc, hs, held, _⟩ :=
    prepare m (.other "tmp") v.val (by rw [ha]; decide) hd v.property
  rw [hn, ha] at hc hs held
  refine ⟨a, w, held, (allocate v b m).trans ?_, .memory ?_⟩
  · refine .head (ev := some "Create") (rest := []) (.memory ?_) (prepareStore v b a)
    simp [requestAux, awaitsScheduling]
    exact hc _ _
  · change requestAux _ _ _ (.apply (.memory .store) [.ctype intTy, pointer, int v.val]) _ _ = _
    simp [requestAux, awaitsScheduling]
    exact hs _ _

private theorem dispatch (m : Mem.Concrete.State) :
    Local (file v b) (labels v) false ⟨.value .unit, storedStack, m⟩ []
      ⟨.effectExpr (readerBody v b) (caller.insert formal pointer), stack v b, m⟩ := by
  let target : PE := .mk [] () (.val (.loaded (.specified (.pointer (.function reader)))))
  let fn : Val := .loaded (.specified (.pointer (.function reader)))
  let op := Prim.directProcedure caller
  let k := Frame.arguments op [] [ref] caller :: parent
  let k' := Frame.arguments op [fn] [] caller :: parent
  refine .head (ev := none)
    (t := ⟨.value .unit, .strongBind (.mk [] (.base (none, .unit))) call caller :: parent, m⟩)
    (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [storedStack, storeStack, requestAux, awaitsScheduling]
  refine .head (ev := none) (t := ⟨.effectExpr call caller, parent, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [requestAux, awaitsScheduling, matchPattern, extendEnv]
  refine .head (ev := none) (t := ⟨.pureExpr target caller, k, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [call, target, k, op, requestAux, awaitsScheduling, arguments]
  refine .head (ev := none) (t := ⟨.value fn, k, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [target, fn, requestAux, awaitsScheduling, runtimeValue, runtimeLoaded, runtimeObject]
  refine .head (ev := none) (t := ⟨.pureExpr ref caller, k', m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [k, k', requestAux, awaitsScheduling]
  refine .head (ev := none) (t := ⟨.value pointer, k', m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [ref, requestAux, awaitsScheduling, caller]
  refine .head (ev := none) (t := ⟨.apply op [fn, pointer], parent, m⟩)
    (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [k', requestAux, awaitsScheduling]
  have ordinary := CallReach.procedure_not_builtin (reader_decl v b)
  have resolved := CallReach.procedure_body (values := [pointer])
    (by simp [file, Map.lookup]) (reader_decl v b) rfl
  refine .head (ev := none) (.next ?_ (by simp [Interleave.Plain])) .refl
  simp [op, fn, requestAux, awaitsScheduling, ordinary, resolved, stack, parent, CallReach.bodyLabels, extendEnv]

private theorem bindFlag (m : Mem.Concrete.State) :
    Local (file v b) (labels v) false
      ⟨.effectExpr (readerBody v b) (caller.insert formal pointer), stack v b, m⟩ []
      ⟨.effectExpr (erased (profile v)) (callee b), stack v b, m⟩ := by
  let env := caller.insert formal pointer
  let k := Frame.effectBind (.mk [] (.base (some flag, .boolean))) (erased (profile v)) env :: stack v b
  refine .head (ev := none)
    (t := ⟨.pureExpr (.mk [] () (.val (if b then .true else .false))) env, k, m⟩)
    (.next ?_ (by simp [Interleave.Plain])) ?_
  · simp [readerBody, env, k, requestAux, awaitsScheduling]
  refine .head (ev := none) (t := ⟨.value (boolean b), k, m⟩) (.next ?_ (by simp [Interleave.Plain])) ?_
  · cases b <;> simp [requestAux, awaitsScheduling, runtimeValue, boolean]
  refine .head (ev := none) (.next ?_ (by simp [Interleave.Plain])) .refl
  simp [k, env, callee, matchPattern, requestAux, awaitsScheduling, extendEnv]

theorem enter : ∃ s ls env m, Entered v b s ls env m := by
  obtain ⟨m, hn, ha, hd, boot⟩ := startup v b
  obtain ⟨a, w, held, init, write⟩ := initializeSlot v b m hn ha hd
  have before := boot.trans init
  have after := (dispatch v b w).trans (bindFlag v b w)
  refine ⟨start, labels v, callee b, w, initial v b, ((before.tail write).thenSilent after).sound,
    generation (profile v), ⟨a, storeStack, storedStack, before.sound, write, after.sound⟩,
    ?_, Map.lookup_insert _ _ _, ?_, held⟩
  · have h : tmp.key ≠ flag.key := by decide
    have h' : tmp.key ≠ formal.key := by decide
    exact (Map.lookup_insert_of_key_ne _ _ h).trans
      ((Map.lookup_insert_of_key_ne _ _ h').trans (Map.lookup_insert _ _ _))
  · have h : formal.key ≠ flag.key := by decide
    exact (Map.lookup_insert_of_key_ne _ _ h).trans (Map.lookup_insert _ _ _)

theorem execute : ∃ s ls env m, Execution v b s ls env m := by
  obtain ⟨s, ls, env, m, h⟩ := enter v b
  have body := runWith (profile v) (file v b) ls m env (stack v b) b h.guard (fun _ => ⟨h.pointer, h.slot⟩)
  obtain ⟨ρ, hm, _⟩ := witness (profile v) v.val b (fun _ => rfl)
  exact ⟨s, ls, env, m, h, body, h.setup.trans body, ρ, hm, outcome (profile v) hm⟩

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Proofs
