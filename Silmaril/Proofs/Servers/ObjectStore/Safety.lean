module

public import Silmaril.Servers.ObjectStore.Defs

namespace Silmaril.Proofs.Servers.ObjectStore

open Silmaril.Servers.State Silmaril.Servers.ObjectStore

variable {Value : Type} {others : Nat}

/-- Route every execution through replica zero and leave the other replicas untouched. -/
private def embed (contents : Option Value) : ReplicaState Value others :=
  ⟨contents, fun r => if r = 0 then contents else none⟩

private theorem embed_handler {contents next : Option Value} {req : Request Value}
    {resp : Response Value} (h : register contents req resp next) :
    (replicated Value others).handler (embed contents) req resp (embed next) := by
  refine ⟨0, ?_⟩
  cases req with
  | get =>
    change (Response.value contents, contents) = (resp, next) at h
    cases h
    simp [ReplicaState.handleAt, embed]
  | put | delete =>
    simp_all [register, Atomic.ofFun, registerStep, ReplicaState.handleAt, ReplicaState.refresh, embed]

private def embedConf (c : Conf (Option Value) (Request Value) (Response Value)) :
    Conf (ReplicaState Value others) (Request Value) (Response Value) :=
  ⟨embed c.st, c.log, c.hist⟩

private theorem embed_reach {c : Conf (strong Value).σ (Request Value) (Response Value)}
    (h : (strong Value).Reach c) : (replicated Value others).Reach (embedConf c) := by
  induction h with
  | init =>
    have hinit : embed (others := others) (none : Option Value) = (replicated Value others).init := by
      simp [embed, replicated]
    change (replicated Value others).Reach ⟨embed none, [], []⟩
    rw [hinit]
    exact .init
  | step _ hstep ih =>
    apply Server.Reach.step ih
    cases hstep with
    | arrive fresh => exact Step.arrive fresh
    | run called fresh executes => exact Step.run called fresh (embed_handler executes)
    | respond logged fresh => exact Step.respond logged fresh
    | env impossible => exact False.elim impossible

public theorem strong_refines_replicated (Value : Type) (others : Nat) :
    (strong Value).Refines (replicated Value others) := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨embedConf c, embed_reach hc, rfl⟩

public theorem stale_replicated_for (value : Value) : (replicated Value 1).Hists (staleHistoryFor value) := by
  let M := replicated Value 1
  let put : Op (Request Value) (Response Value) := ⟨0, .put value, .ack⟩
  let get : Op (Request Value) (Response Value) := ⟨1, .get, .value none⟩
  let c₀ : Conf M.σ (Request Value) (Response Value) := ⟨M.init, [], []⟩
  let c₁ := { c₀ with hist := [.call 0 (.put value)] }
  let c₂ := { c₁ with st := (M.init.handleAt 0 (.put value)).2, log := [put] }
  let c₃ := { c₂ with hist := c₂.hist ++ [Ev.ret put.id put.resp] }
  let c₄ := { c₃ with hist := c₃.hist ++ [Ev.call get.id get.req] }
  let c₅ := { c₄ with log := c₄.log ++ [get] }
  let c₆ := { c₅ with hist := c₅.hist ++ [Ev.ret get.id get.resp] }
  have h₀ : M.Reach c₀ := .init
  have h₁ : M.Reach c₁ := h₀.step (.arrive (by simp [Called, c₀]))
  have h₂ : M.Reach c₂ := h₁.step (.run (r := put.req) (by simp [c₁, put])
    (by simp [c₁, c₀]) (show M.handler _ _ _ _ from ⟨0, rfl⟩))
  have h₃ : M.Reach c₃ := h₂.step (.respond (c := c₂) (o := put) (by simp [c₂])
    (by simp [Returned, c₂, c₁]))
  have h₄ : M.Reach c₄ := h₃.step (.arrive (by simp [Called, c₃, c₂, c₁, get]))
  have h₅ : M.Reach c₅ := h₄.step (.run (r := get.req) (by simp [c₄, get])
    (by simp [c₄, c₃, c₂, put]) (show M.handler _ _ _ _ from ⟨1, rfl⟩))
  have h₆ : M.Reach c₆ := h₅.step (.respond (c := c₅) (o := get) (by simp [c₅])
    (by simp [Returned, c₅, c₄, c₃, c₂, c₁, get, put]))
  exact ⟨c₆, h₆, rfl⟩

public theorem stale_not_linearizable_for (value : Value) :
    ¬ Linearizable register none (staleHistoryFor value) := by
  rintro ⟨ops, explains, respectsTime⟩
  obtain ⟨read, hread, readId, missing⟩ :=
    explains.answered 1 (.value none) (by simp [staleHistoryFor])
  have earlier : RetBeforeCall (staleHistoryFor value) 0 1 :=
    ⟨.ack, .get, .cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil)))⟩
  obtain ⟨put, get, putId, getId, ordered⟩ := respectsTime 0 1 earlier read hread readId
  have ids : ops.map Op.id ⊆ [0, 1] := by
    intro i hi
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hi
    have called := explains.called op hop
    simp [staleHistoryFor] at called
    simpa using called.imp And.left And.left
  have size := explains.nodup.length_le_of_subset ids
  have order : [put, get] = ops := ordered.eq_of_length_le (by simpa using size)
  have putReq : put.req = .put value := by
    have called := explains.called put (ordered.subset (by simp))
    simpa [staleHistoryFor, putId] using called
  have getReq : get.req = .get := by
    have called := explains.called get (ordered.subset (by simp))
    simpa [staleHistoryFor, getId] using called
  have getResp : get.resp = .value none := by
    have hmember : read = put ∨ read = get := by simpa [← order] using hread
    rcases hmember with rfl | rfl
    · omega
    · exact missing
  obtain ⟨endState, legal⟩ := explains.legal
  rw [← order] at legal
  obtain ⟨afterPut, hput, afterGet, hget, _⟩ := legal
  have next : afterPut = some value := by
    simpa [register, Atomic.ofFun, registerStep, putReq] using (congrArg Prod.snd hput).symm
  simp [register, Atomic.ofFun, registerStep, getReq, getResp, next] at hget

end Silmaril.Proofs.Servers.ObjectStore
