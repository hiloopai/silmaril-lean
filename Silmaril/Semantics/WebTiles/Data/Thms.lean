module

public import Silmaril.Semantics.WebTiles.Data.Defs
import Silmaril.Proofs.Semantics.WebTiles.Data

/-!
# Tiles Protocol: Data Passing — theorems

What the abstract model guarantees, and what it shows the specification leaves open.

* **Registry rules** (`mem_add_iff`, `mem_remove_iff`, …): the membership consequences of
  `addDataHandler` and `removeDataHandler` alone, for any lawful registry.
* **Open choices** (`multiplicity_unspecified`, `order_unspecified`): lawful registries that call a
  twice-added handler once or twice, and call two handlers in either order.
* **Dispatch** (`mem_deliver_call_iff`, `op_no_call`, `mem_run_call`): handlers are called only
  by host payloads, with the clone of that payload, and only while registered.
* **Rule interactions** (`called_after_add`, `not_called_after_remove`, `call_after_ready`):
  add-then-deliver calls the handler unless it was removed in between; remove-then-deliver does
  not, unless it was added again; a host that waits for `listen` only causes calls after the
  ready signal.
* **Transport** (`callsTo_reliable`, `callsTo_lossy`, `callsTo_reordering`): what one handler
  sees under three channel assumptions. None is implied by the specification.
* **Web runtime guidance** (`decodeUp_encodeUp`, …): the non-normative message shapes are
  unambiguous.
-/

@[expose] public section

namespace Silmaril.Semantics.WebTiles.Data

universe u v w x y

/-! ## The module path -/

theorem modulePath_eq : modulePath = wellKnownPrefix ++ "data.js" := by
  simp [modulePath, wellKnownPrefix]

/-! ## Registries -/

section Registry

variable {Handler : Type u} {Store : Type v} {reg : Registry Handler Store}

theorem mem_add_iff (hl : reg.Lawful) (h g : Handler) (s : Store) :
    g ∈ reg.targets (reg.add h s) ↔ g = h ∨ g ∈ reg.targets s :=
  Silmaril.Proofs.Semantics.WebTiles.Data.mem_add_iff hl h g s

theorem mem_remove_iff (hl : reg.Lawful) (h g : Handler) (s : Store) :
    g ∈ reg.targets (reg.remove h s) ↔ g ≠ h ∧ g ∈ reg.targets s :=
  Silmaril.Proofs.Semantics.WebTiles.Data.mem_remove_iff hl h g s

/-- Adding then removing a handler leaves every other handler as it was, and removes this one
    even if it was registered before. -/
theorem mem_remove_add_iff (hl : reg.Lawful) (h g : Handler) (s : Store) :
    g ∈ reg.targets (reg.remove h (reg.add h s)) ↔ g ≠ h ∧ g ∈ reg.targets s :=
  Silmaril.Proofs.Semantics.WebTiles.Data.mem_remove_add_iff hl h g s

theorem mem_add_remove_iff (hl : reg.Lawful) (h g : Handler) (s : Store) :
    g ∈ reg.targets (reg.add h (reg.remove h s)) ↔ g = h ∨ g ∈ reg.targets s :=
  Silmaril.Proofs.Semantics.WebTiles.Data.mem_add_remove_iff hl h g s

/-- Removing a handler that is not registered changes no membership. -/
theorem mem_remove_absent_iff (hl : reg.Lawful) (h g : Handler) (s : Store)
    (habsent : h ∉ reg.targets s) :
    g ∈ reg.targets (reg.remove h s) ↔ g ∈ reg.targets s :=
  Silmaril.Proofs.Semantics.WebTiles.Data.mem_remove_absent_iff hl h g s habsent

/-- Adding commutes, at the level of membership (not of order: see `order_unspecified`). -/
theorem mem_add_comm_iff (hl : reg.Lawful) (h k g : Handler) (s : Store) :
    g ∈ reg.targets (reg.add h (reg.add k s)) ↔ g ∈ reg.targets (reg.add k (reg.add h s)) :=
  Silmaril.Proofs.Semantics.WebTiles.Data.mem_add_comm_iff hl h k g s

end Registry

theorem set_lawful (Handler : Type u) [DecidableEq Handler] : (Registry.set Handler).Lawful :=
  Silmaril.Proofs.Semantics.WebTiles.Data.set_lawful Handler

theorem newestFirst_lawful (Handler : Type u) [DecidableEq Handler] :
    (Registry.newestFirst Handler).Lawful :=
  Silmaril.Proofs.Semantics.WebTiles.Data.newestFirst_lawful Handler

theorem multi_lawful (Handler : Type u) [DecidableEq Handler] :
    (Registry.multi Handler).Lawful :=
  Silmaril.Proofs.Semantics.WebTiles.Data.multi_lawful Handler

/-- The specification does not say whether adding a handler twice registers it twice. -/
theorem multiplicity_unspecified {Handler : Type u} [DecidableEq Handler] (h : Handler) :
    (Registry.set Handler).Lawful ∧ (Registry.multi Handler).Lawful ∧
      (Registry.set Handler).targets
          ((Registry.set Handler).add h ((Registry.set Handler).add h [])) = [h] ∧
      (Registry.multi Handler).targets
          ((Registry.multi Handler).add h ((Registry.multi Handler).add h [])) = [h, h] :=
  Silmaril.Proofs.Semantics.WebTiles.Data.multiplicity_unspecified h

/-- The specification does not say in which order handlers are called. -/
theorem order_unspecified {Handler : Type u} [DecidableEq Handler] (g h : Handler)
    (hne : g ≠ h) :
    (Registry.set Handler).Lawful ∧ (Registry.newestFirst Handler).Lawful ∧
      (Registry.set Handler).targets
          ((Registry.set Handler).add h ((Registry.set Handler).add g [])) = [g, h] ∧
      (Registry.newestFirst Handler).targets
          ((Registry.newestFirst Handler).add h ((Registry.newestFirst Handler).add g [])) =
        [h, g] ∧
      [g, h] ≠ [h, g] :=
  Silmaril.Proofs.Semantics.WebTiles.Data.order_unspecified g h hne

/-! ## Dispatch and runs -/

section Binding

variable {Handler : Type u} {Tv : Type v} {Hv : Type w} {Err : Type x} {Store : Type y}
variable (b : Binding Handler Tv Hv Err Store)

theorem send_ok (payload : Tv) (value : Hv) (hv : b.cloneUp payload = .ok value) :
    b.send payload = [.up (.data value)] := by
  simp [Binding.send, hv]

theorem send_error (payload : Tv) (e : Err) (he : b.cloneUp payload = .error e) :
    b.send payload = [.cloneFailed .toHost e] := by
  simp [Binding.send, he]

/-- Tile operations never call a handler; in particular `sendData` does not loop back. -/
theorem op_no_call (s : Store) (o : Op Handler Tv) (h : Handler) (value : Tv) :
    Obs.call h value ∉ (b.op s o).2 :=
  Silmaril.Proofs.Semantics.WebTiles.Data.op_no_call b s o h value

/-- A delivery calls exactly the registered handlers, each with the clone of the payload. -/
theorem mem_deliver_call_iff (s : Store) (payload : Hv) (h : Handler) (value : Tv) :
    Obs.call h value ∈ b.deliver s payload ↔
      h ∈ b.registry.targets s ∧ b.cloneDown payload = .ok value :=
  Silmaril.Proofs.Semantics.WebTiles.Data.mem_deliver_call_iff b s payload h value

/-- A payload that cannot be cloned calls no handler. -/
theorem deliver_error (s : Store) (payload : Hv) (e : Err)
    (he : b.cloneDown payload = .error e) :
    b.deliver s payload = [.cloneFailed .toTile e] :=
  Silmaril.Proofs.Semantics.WebTiles.Data.deliver_error b s payload e he

theorem run_append (respond : Reaction Handler Tv) (s : Store)
    (es fs : List (Event Handler Tv Hv)) :
    b.run respond s (es ++ fs) =
      ((b.run respond (b.run respond s es).1 fs).1,
        (b.run respond s es).2 ++ (b.run respond (b.run respond s es).1 fs).2) :=
  Silmaril.Proofs.Semantics.WebTiles.Data.run_append b respond s es fs

/-- Every handler call in a run comes from a host payload, at a point where the handler was
    registered, with that payload's clone. -/
theorem mem_run_call (respond : Reaction Handler Tv) (s : Store) (es : List (Event Handler Tv Hv))
    (h : Handler) (value : Tv) (hm : Obs.call h value ∈ (b.run respond s es).2) :
    ∃ before payload after, es = before ++ .deliver payload :: after ∧
      h ∈ b.registry.targets (b.run respond s before).1 ∧
      b.cloneDown payload = .ok value :=
  Silmaril.Proofs.Semantics.WebTiles.Data.mem_run_call b respond s es h value hm

/-- Under the host discipline `ReadyFirst`, the ready signal precedes every handler call. -/
theorem call_after_ready (respond : Reaction Handler Tv) (s : Store)
    (es : List (Event Handler Tv Hv)) (hready : ReadyFirst es) (h : Handler) (value : Tv)
    (hm : Obs.call h value ∈ (b.run respond s es).2) :
    ∃ before payload after, es = before ++ .deliver payload :: after ∧
      Obs.up .ready ∈ (b.run respond s before).2 :=
  Silmaril.Proofs.Semantics.WebTiles.Data.call_after_ready b respond s es hready h value hm

/-- Add, then any events that do not remove the handler, then a clonable payload: the handler
    receives the clone. -/
theorem called_after_add (hl : b.registry.Lawful) (respond : Reaction Handler Tv) (h : Handler)
    (s : Store) (mid : List (Event Handler Tv Hv)) (payload : Hv) (value : Tv)
    (hkeep : ∀ e ∈ mid, e ≠ .op (.removeDataHandler h))
    (hv : b.cloneDown payload = .ok value) :
    Obs.call h value ∈
      (b.run respond s (.op (.addDataHandler h) :: mid ++ [.deliver payload])).2 :=
  Silmaril.Proofs.Semantics.WebTiles.Data.called_after_add b hl respond h s mid payload value
    hkeep hv

/-- Remove, then any events that do not add the handler back: the next payload does not reach
    it, whatever was registered before. -/
theorem not_called_after_remove (hl : b.registry.Lawful) (respond : Reaction Handler Tv)
    (h : Handler) (s : Store) (mid : List (Event Handler Tv Hv)) (payload : Hv) (value : Tv)
    (hkeep : ∀ e ∈ mid, e ≠ .op (.addDataHandler h)) :
    Obs.call h value ∉
      (b.run respond (b.run respond s (.op (.removeDataHandler h) :: mid)).1
        [.deliver payload]).2 :=
  Silmaril.Proofs.Semantics.WebTiles.Data.not_called_after_remove b hl respond h s mid payload
    value hkeep

/-- A stream of payloads reaching a stable registry: each handler sees each clone as many times
    as it occurs in the registry, in arrival order. Reactions do not change this. -/
theorem callsTo_run_deliveries [DecidableEq Handler] (respond : Reaction Handler Tv) (h : Handler)
    (s : Store) (vs : List Hv) (clone : Hv → Tv)
    (hok : ∀ v ∈ vs, b.cloneDown v = .ok (clone v)) :
    callsTo h (b.run respond s (vs.map .deliver)).2 =
      vs.flatMap (fun v => List.replicate ((b.registry.targets s).count h) (clone v)) :=
  Silmaril.Proofs.Semantics.WebTiles.Data.callsTo_run_deliveries b respond h s vs clone hok

theorem callsTo_reliable [DecidableEq Handler] (respond : Reaction Handler Tv) (h : Handler)
    (s : Store) (sentSeq received : List Hv) (clone : Hv → Tv)
    (hch : Channel.reliable sentSeq received)
    (hok : ∀ v ∈ sentSeq, b.cloneDown v = .ok (clone v))
    (hone : (b.registry.targets s).count h = 1) :
    callsTo h (b.run respond s (received.map .deliver)).2 = sentSeq.map clone :=
  Silmaril.Proofs.Semantics.WebTiles.Data.callsTo_reliable b respond h s sentSeq received clone
    hch hok hone

theorem callsTo_lossy [DecidableEq Handler] (respond : Reaction Handler Tv) (h : Handler)
    (s : Store) (sentSeq received : List Hv) (clone : Hv → Tv)
    (hch : Channel.lossy sentSeq received)
    (hok : ∀ v ∈ sentSeq, b.cloneDown v = .ok (clone v))
    (hone : (b.registry.targets s).count h = 1) :
    (callsTo h (b.run respond s (received.map .deliver)).2).Sublist (sentSeq.map clone) :=
  Silmaril.Proofs.Semantics.WebTiles.Data.callsTo_lossy b respond h s sentSeq received clone
    hch hok hone

theorem callsTo_reordering [DecidableEq Handler] (respond : Reaction Handler Tv) (h : Handler)
    (s : Store) (sentSeq received : List Hv) (clone : Hv → Tv)
    (hch : Channel.reordering sentSeq received)
    (hok : ∀ v ∈ sentSeq, b.cloneDown v = .ok (clone v))
    (hone : (b.registry.targets s).count h = 1) :
    (callsTo h (b.run respond s (received.map .deliver)).2).Perm (sentSeq.map clone) :=
  Silmaril.Proofs.Semantics.WebTiles.Data.callsTo_reordering b respond h s sentSeq received
    clone hch hok hone

end Binding

/-! ## Web runtime guidance -/

theorem decodeUp_encodeUp {Payload : Type v} (signal : Up Payload) :
    WebRuntime.decodeUp (WebRuntime.encodeUp signal) = some signal :=
  Silmaril.Proofs.Semantics.WebTiles.Data.decodeUp_encodeUp signal

theorem decodeDown_encodeDown {Payload : Type v} (payload : Payload) :
    WebRuntime.decodeDown (WebRuntime.encodeDown payload) = some payload :=
  Silmaril.Proofs.Semantics.WebTiles.Data.decodeDown_encodeDown payload

/-- A host-to-tile message is never read as a tile-to-host signal. -/
theorem decodeUp_encodeDown {Payload : Type v} (payload : Payload) :
    WebRuntime.decodeUp (WebRuntime.encodeDown payload) = none :=
  Silmaril.Proofs.Semantics.WebTiles.Data.decodeUp_encodeDown payload

/-- A tile-to-host message is never read as a host-to-tile payload. -/
theorem decodeDown_encodeUp {Payload : Type v} (signal : Up Payload) :
    WebRuntime.decodeDown (WebRuntime.encodeUp signal) = none :=
  Silmaril.Proofs.Semantics.WebTiles.Data.decodeDown_encodeUp signal

end Silmaril.Semantics.WebTiles.Data
