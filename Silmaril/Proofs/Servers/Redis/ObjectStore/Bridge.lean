module

public import Silmaril.Servers.Redis.ObjectStore.Defs
import Silmaril.Servers.Redis.Kv.Thms
import Silmaril.Servers.Redis.Thms
import Silmaril.Servers.State.Traces.Thms
import Mathlib.Data.List.Nodup

namespace Silmaril.Proofs.Servers.Redis.ObjectStoreBridge

open Silmaril.Servers Silmaril.Servers.State
open Silmaril.Servers.Redis.ObjectStoreBridge
open scoped List

private theorem projectCommand_command (key : Redis.Key) (req : Request) :
    projectCommand key (command key req) = some req := by
  cases req <;> simp [projectCommand, command, operation, Redis.Kv.Operation.command]

private theorem command_of_projectCommand {key : Redis.Key} {cmd : Redis.Command} {req : Request}
    (h : projectCommand key cmd = some req) : cmd = command key req := by
  cases cmd with
  | get k | set k _ =>
    by_cases hk : k = key <;> simp [projectCommand, hk] at h
    subst req k
    rfl
  | del k more =>
    cases more with
    | nil =>
      by_cases hk : k = key <;> simp [projectCommand, hk] at h
      subst req k
      rfl
    | cons => simp [projectCommand] at h
  | lpush | lpop => simp [projectCommand] at h

public theorem step_agrees (key : Redis.Key) (contents : Option Redis.Bytes) (req : Request) :
    let redis := Redis.step (Redis.Kv.embed (store key contents)) (command key req)
    let object := ObjectStore.registerStep contents req
    projectReply redis.1 = some object.1 ∧ redis.2 = Redis.Kv.embed (store key object.2) := by
  dsimp only [command]
  rw [Redis.Kv.step_agrees]
  cases req <;> cases contents <;>
    simp [operation, Redis.Kv.step, Redis.Kv.Reply.encode, store, ObjectStore.registerStep, projectReply]
  all_goals
    apply congrArg Redis.Kv.embed
    funext k
    by_cases hk : k = key <;> simp [store, hk]

private theorem projectOp_call {key : Redis.Key} {raw : Op Redis.Command Redis.Reply}
    {object : Op Request Response} (h : projectOp key raw = some object) :
    raw.id = object.id ∧ raw.req = command key object.req := by
  unfold projectOp at h
  cases hreq : projectCommand key raw.req <;> cases hresp : projectReply raw.resp <;>
    simp [hreq, hresp] at h
  subst object
  exact ⟨rfl, command_of_projectCommand hreq⟩

/-- Project a whole legal schedule, preserving every ID and the final single-key store. -/
public theorem run_agrees (key : Redis.Key) (contents : Option Redis.Bytes)
    (schedule : List (Nat × Redis.Command))
    (allowed : ∀ entry ∈ schedule, ∃ req, command key req = entry.2) :
    let redis := Redis.run (Redis.Kv.embed (store key contents)) schedule
    ∃ final, Legal ObjectStore.register contents (redis.1.filterMap (projectOp key)) final ∧
      (redis.1.filterMap (projectOp key)).map Op.id = schedule.map Prod.fst ∧
      redis.2 = Redis.Kv.embed (store key final) := by
  induction schedule generalizing contents with
  | nil => exact ⟨contents, rfl, rfl, rfl⟩
  | cons entry rest ih =>
    obtain ⟨req, hreq⟩ := allowed entry (by simp)
    obtain ⟨id, cmd⟩ := entry
    change command key req = cmd at hreq
    subst cmd
    let next := ObjectStore.registerStep contents req
    have hstep := step_agrees key contents req
    let reply := (Redis.step (Redis.Kv.embed (store key contents)) (command key req)).1
    have hproject : projectOp key ⟨id, command key req, reply⟩ = some ⟨id, req, next.1⟩ := by
      simp [projectOp, projectCommand_command, show projectReply reply = some next.1 from hstep.1]
    obtain ⟨final, legal, ids, storeEq⟩ :=
      ih next.2 (fun entry hentry => allowed entry (by simp [hentry]))
    refine ⟨final, ?_⟩
    simp only [Redis.run, Redis.runSchedule]
    rw [show (Redis.step (Redis.Kv.embed (store key contents)) (command key req)).2 =
      Redis.Kv.embed (store key next.2) from hstep.2]
    rw [List.filterMap_cons, show projectOp key _ = _ from hproject]
    exact ⟨⟨next.2, rfl, legal⟩, congrArg (id :: ·) ids, storeEq⟩

private theorem pair_sublist_of_precedes {order : Redis.History} {first second : Redis.Invocation}
    (ordered : order.Pairwise (fun a b => ¬ b.Precedes a))
    (ha : first ∈ order) (hb : second ∈ order) (hne : first ≠ second)
    (earlier : first.Precedes second) : [first, second] <+ order := by
  induction order with
  | nil => simp at ha
  | cons head rest ih =>
    obtain ⟨headOrder, restOrder⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp ha with rfl | firstRest
    · have hb' : second ∈ rest := (List.mem_cons.mp hb).resolve_left (Ne.symm hne)
      exact (List.singleton_sublist.mpr hb').cons_cons _
    · rcases List.mem_cons.mp hb with rfl | secondRest
      · exact False.elim (headOrder _ firstRest earlier)
      · exact (ih restOrder firstRest secondRest).cons _

private theorem before_of_ids {log : List (Op Request Response)} {a b : Nat}
    (h : [a, b] <+ log.map Op.id) : Before log a b := by
  obtain ⟨ops, sub, eq⟩ := List.sublist_map_iff.mp h
  rcases ops with _ | ⟨x, _ | ⟨y, _ | ⟨z, more⟩⟩⟩ <;> simp at eq
  exact ⟨x, y, eq.1.symm, eq.2.symm, sub⟩

private theorem realTime {key : Redis.Key} {input order : Redis.History} {outcome : Redis.Observation}
    {events : Events} {log : List (Op Request Response)}
    (observed : Observes key input outcome events) (linearization : Redis.Linearization input order)
    (ids : log.map Op.id = order.map Redis.Invocation.id) : RealTime events.history log := by
  intro a b retBeforeCall _ _ _
  obtain ⟨resp, req, ordered⟩ := retBeforeCall
  obtain ⟨pair, sub, eq⟩ := List.sublist_map_iff.mp ordered
  rcases pair with _ | ⟨⟨p, e⟩, _ | ⟨⟨q, f⟩, _ | ⟨z, more⟩⟩⟩ <;> simp at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨first, firstMem, firstPos, firstId, _⟩ :=
    (observed.ret p a resp).mp (sub.subset (by simp))
  obtain ⟨second, secondMem, secondPos, secondId, _⟩ :=
    (observed.call q b req).mp (sub.subset (by simp))
  have time : first.returned < second.invoked := by
    rw [firstPos, secondPos]
    exact observed.ordered.forall_sublist sub
  have diff : first ≠ second := by
    intro eq
    exact (Nat.not_lt_of_ge (Nat.le_of_lt (linearization.1.2.2 first firstMem))) (eq ▸ time)
  have firstOrder := linearization.2.1.mem_iff.mpr firstMem
  have secondOrder := linearization.2.1.mem_iff.mpr secondMem
  have pairOrder := pair_sublist_of_precedes linearization.2.2 firstOrder secondOrder diff (.inl time)
  apply before_of_ids
  rw [ids, ← firstId, ← secondId]
  exact pairOrder.map Redis.Invocation.id

public theorem linearizable_of_concurrent {key : Redis.Key} {input : Redis.History}
    {outcome : Redis.Observation} {events : Events} (allowed : AtKey key input)
    (run : Redis.concurrent Redis.Store.empty input outcome)
    (observed : Observes key input outcome events) :
    Linearizable ObjectStore.register (none : Option Redis.Bytes) events.history := by
  obtain ⟨order, linearization, runEq⟩ := run
  let schedule := order.map fun inv => (inv.id, inv.command)
  have empty : Redis.Kv.embed (store key none) = Redis.Store.empty := by
    funext k
    simp [Redis.Kv.embed, store, Redis.Store.empty]
  have hallowed : ∀ entry ∈ schedule, ∃ req, command key req = entry.2 := by
    intro entry entryMem
    obtain ⟨inv, invMem, rfl⟩ := List.mem_map.mp entryMem
    exact allowed inv (linearization.2.1.mem_iff.mp invMem)
  have hrun := run_agrees key none schedule hallowed
  dsimp only at hrun
  rw [empty, show Redis.run Redis.Store.empty schedule = outcome from runEq] at hrun
  obtain ⟨final, legal, ids, _⟩ := hrun
  have orderIds : (outcome.1.filterMap (projectOp key)).map Op.id = order.map Redis.Invocation.id := by
    simpa [schedule, List.map_map, Function.comp_def] using ids
  have occurrences : outcome.1.map (fun op => (op.id, op.req)) = schedule :=
    runEq ▸ Redis.run_occurrences Redis.Store.empty schedule
  refine ⟨_, ⟨⟨final, legal⟩, orderIds.symm ▸ (linearization.2.1.map _).nodup_iff.mpr
    linearization.1.1, ?_, ?_⟩, realTime observed linearization orderIds⟩
  · intro op opMem
    obtain ⟨raw, rawMem, hproject⟩ := List.mem_filterMap.mp opMem
    obtain ⟨idEq, reqEq⟩ := projectOp_call hproject
    have hentry : (raw.id, raw.req) ∈ schedule := occurrences ▸ List.mem_map_of_mem rawMem
    obtain ⟨inv, invMem, eq⟩ := List.mem_map.mp hentry
    exact List.mem_map.mpr ⟨(inv.invoked, .call op.id op.req), (observed.call _ _ _).mpr
      ⟨inv, linearization.2.1.mem_iff.mp invMem, rfl, congrArg Prod.fst eq |>.trans idEq,
        congrArg Prod.snd eq |>.trans reqEq⟩, rfl⟩
  · intro id resp retMem
    obtain ⟨⟨pos, _⟩, mem, rfl⟩ := List.mem_map.mp retMem
    obtain ⟨_, _, _, _, raw, rawMem, idEq, respEq⟩ := (observed.ret _ _ _).mp mem
    have hentry : (raw.id, raw.req) ∈ schedule := occurrences ▸ List.mem_map_of_mem rawMem
    obtain ⟨req, reqEq⟩ := hallowed _ hentry
    change command key req = raw.req at reqEq
    refine ⟨⟨raw.id, req, resp⟩, List.mem_filterMap.mpr ⟨raw, rawMem, ?_⟩, idEq, rfl⟩
    simp [projectOp, ← reqEq, projectCommand_command, respEq]

private theorem orderly {key : Redis.Key} {input : Redis.History} {outcome : Redis.Observation}
    {events : Events} (allowed : AtKey key input) (valid : input.Valid)
    (observed : Observes key input outcome events) : Orderly [] events.history := by
  suffices replay : ∀ (suffix priorEvents : Events), priorEvents ++ suffix = events →
      Orderly priorEvents.history suffix.history by exact replay events [] rfl
  intro suffix
  induction suffix with
  | nil => exact fun _ _ => trivial
  | cons head tail ih =>
    intro priorEvents split
    have ordered := split.symm ▸ observed.ordered
    have before {entry} (h : entry ∈ priorEvents) : entry.1 < head.1 :=
      (List.pairwise_append.mp ordered).2.2 entry h head (by simp)
    have after {entry} (h : entry ∈ tail) : head.1 < entry.1 :=
      (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 entry h
    have inEvents {entry} (h : entry ∈ priorEvents) : entry ∈ events :=
      split ▸ List.mem_append_left _ h
    have headMem : head ∈ events := split ▸ List.mem_append_right _ (by simp)
    have rest := ih (priorEvents ++ [head]) (by rw [List.append_assoc]; exact split)
    obtain ⟨pos, event⟩ := head
    cases event with
    | call id req =>
      refine ⟨?_, by simpa only [Events.history, List.map_append, List.map_cons, List.map_nil] using rest⟩
      rintro ⟨priorReq, h⟩
      obtain ⟨⟨prior, _⟩, priorMem, rfl⟩ := List.mem_map.mp h
      obtain ⟨a, ha, aPos, aId, _⟩ := (observed.call _ _ _).mp (inEvents priorMem)
      obtain ⟨b, hb, bPos, bId, _⟩ := (observed.call _ _ _).mp headMem
      have same := List.inj_on_of_nodup_map valid.1 ha hb (aId.trans bId.symm)
      exact (Nat.ne_of_lt (before priorMem)) (aPos.symm.trans (same ▸ bPos))
    | ret id resp =>
      refine ⟨?_, ?_, by simpa only [Events.history, List.map_append, List.map_cons, List.map_nil] using rest⟩
      · obtain ⟨inv, hInv, hPos, hId, _⟩ := (observed.ret _ _ _).mp headMem
        obtain ⟨req, hReq⟩ := allowed inv hInv
        have callMem := (observed.call inv.invoked id req).mpr ⟨inv, hInv, rfl, hId, hReq.symm⟩
        rw [← split] at callMem
        rcases List.mem_append.mp callMem with priorMem | inSuffix
        · exact ⟨req, List.mem_map.mpr ⟨_, priorMem, rfl⟩⟩
        · rcases List.mem_cons.mp inSuffix with impossible | laterMem
          · cases impossible
          · have early := valid.2.2 inv hInv
            rw [hPos] at early
            exact (Nat.not_lt_of_ge early.le (after laterMem)).elim
      · rintro ⟨priorResp, h⟩
        obtain ⟨⟨prior, _⟩, priorMem, rfl⟩ := List.mem_map.mp h
        obtain ⟨a, ha, aPos, aId, _⟩ := (observed.ret _ _ _).mp (inEvents priorMem)
        obtain ⟨b, hb, bPos, bId, _⟩ := (observed.ret _ _ _).mp headMem
        have same := List.inj_on_of_nodup_map valid.1 ha hb (aId.trans bId.symm)
        exact (Nat.ne_of_lt (before priorMem)) (aPos.symm.trans (same ▸ bPos))

public theorem strong_of_concurrent {key : Redis.Key} {input : Redis.History}
    {outcome : Redis.Observation} {events : Events} (allowed : AtKey key input)
    (run : Redis.concurrent Redis.Store.empty input outcome)
    (observed : Observes key input outcome events) :
    (ObjectStore.strong Redis.Bytes).Hists events.history :=
  closed_hists_of_linearizable (orderly allowed (run.elim fun _ h => h.1.1) observed)
    (linearizable_of_concurrent allowed run observed)

end Silmaril.Proofs.Servers.Redis.ObjectStoreBridge
