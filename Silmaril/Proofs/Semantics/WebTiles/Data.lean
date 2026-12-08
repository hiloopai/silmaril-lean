module

public import Silmaril.Semantics.WebTiles.Data.Defs

@[expose] public section

namespace Silmaril.Proofs.Semantics.WebTiles.Data

universe u v w x y

open Silmaril.Semantics.WebTiles.Data

/-! ## Registries -/

section Registry

variable {Handler : Type u} {Store : Type v} {reg : Registry Handler Store}

theorem mem_add_iff (hl : reg.Lawful) (h g : Handler) (s : Store) :
    g ∈ reg.targets (reg.add h s) ↔ g = h ∨ g ∈ reg.targets s := by
  constructor
  · exact hl.mem_of_mem_add h g s
  · rintro (rfl | hg)
    · exact hl.mem_add g s
    · exact hl.mem_add_of_mem h g s hg

theorem mem_remove_iff (hl : reg.Lawful) (h g : Handler) (s : Store) :
    g ∈ reg.targets (reg.remove h s) ↔ g ≠ h ∧ g ∈ reg.targets s := by
  constructor
  · intro hg
    refine ⟨?_, hl.mem_of_mem_remove h g s hg⟩
    rintro rfl
    exact hl.not_mem_remove g s hg
  · rintro ⟨hne, hg⟩
    exact hl.mem_remove_of_mem h g s hne hg

theorem mem_remove_add_iff (hl : reg.Lawful) (h g : Handler) (s : Store) :
    g ∈ reg.targets (reg.remove h (reg.add h s)) ↔ g ≠ h ∧ g ∈ reg.targets s := by
  rw [mem_remove_iff hl, mem_add_iff hl]
  constructor
  · rintro ⟨hne, rfl | hg⟩
    · exact absurd rfl hne
    · exact ⟨hne, hg⟩
  · rintro ⟨hne, hg⟩
    exact ⟨hne, Or.inr hg⟩

theorem mem_add_remove_iff (hl : reg.Lawful) (h g : Handler) (s : Store) :
    g ∈ reg.targets (reg.add h (reg.remove h s)) ↔ g = h ∨ g ∈ reg.targets s := by
  rw [mem_add_iff hl, mem_remove_iff hl]
  by_cases hg : g = h
  · simp [hg]
  · simp [hg]

theorem mem_remove_absent_iff (hl : reg.Lawful) (h g : Handler) (s : Store)
    (habsent : h ∉ reg.targets s) :
    g ∈ reg.targets (reg.remove h s) ↔ g ∈ reg.targets s := by
  rw [mem_remove_iff hl]
  constructor
  · exact And.right
  · intro hg
    refine ⟨?_, hg⟩
    rintro rfl
    exact habsent hg

theorem mem_add_comm_iff (hl : reg.Lawful) (h k g : Handler) (s : Store) :
    g ∈ reg.targets (reg.add h (reg.add k s)) ↔ g ∈ reg.targets (reg.add k (reg.add h s)) := by
  simp only [mem_add_iff hl]
  constructor
  · rintro (h1 | h1 | h1) <;> simp [h1]
  · rintro (h1 | h1 | h1) <;> simp [h1]

end Registry

theorem filter_ne_lawful_remove {Handler : Type u} [DecidableEq Handler] :
    (∀ (h : Handler) (s : List Handler), h ∉ s.filter (· != h)) ∧
    (∀ (h g : Handler) (s : List Handler), g ≠ h → g ∈ s → g ∈ s.filter (· != h)) ∧
    (∀ (h g : Handler) (s : List Handler), g ∈ s.filter (· != h) → g ∈ s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h s hm
    simp at hm
  · intro h g s hne hg
    simp [hg, hne]
  · intro h g s hg
    exact (List.mem_filter.mp hg).1

theorem set_lawful (Handler : Type u) [DecidableEq Handler] :
    (Registry.set Handler).Lawful := by
  obtain ⟨r1, r2, r3⟩ := filter_ne_lawful_remove (Handler := Handler)
  refine ⟨rfl, ?_, ?_, ?_, r1, r2, r3⟩
  · intro h s
    show h ∈ (if h ∈ s then s else s ++ [h])
    split <;> simp_all
  · intro h g s hg
    change g ∈ s at hg
    show g ∈ (if h ∈ s then s else s ++ [h])
    split <;> simp_all
  · intro h g s hg
    change g ∈ (if h ∈ s then s else s ++ [h]) at hg
    show g = h ∨ g ∈ s
    split at hg
    · exact Or.inr hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact Or.inr hg
      · exact Or.inl (List.mem_singleton.mp hg)

theorem newestFirst_lawful (Handler : Type u) [DecidableEq Handler] :
    (Registry.newestFirst Handler).Lawful := by
  obtain ⟨r1, r2, r3⟩ := filter_ne_lawful_remove (Handler := Handler)
  refine ⟨rfl, ?_, ?_, ?_, r1, r2, r3⟩
  · intro h s
    show h ∈ (if h ∈ s then s else h :: s)
    split <;> simp_all
  · intro h g s hg
    change g ∈ s at hg
    show g ∈ (if h ∈ s then s else h :: s)
    split <;> simp_all
  · intro h g s hg
    change g ∈ (if h ∈ s then s else h :: s) at hg
    show g = h ∨ g ∈ s
    split at hg
    · exact Or.inr hg
    · exact List.mem_cons.mp hg

theorem multi_lawful (Handler : Type u) [DecidableEq Handler] :
    (Registry.multi Handler).Lawful := by
  obtain ⟨r1, r2, r3⟩ := filter_ne_lawful_remove (Handler := Handler)
  refine ⟨rfl, ?_, ?_, ?_, r1, r2, r3⟩
  · intro h s
    show h ∈ (s ++ [h])
    simp
  · intro h g s hg
    change g ∈ s at hg
    show g ∈ (s ++ [h])
    simp [hg]
  · intro h g s hg
    change g ∈ (s ++ [h]) at hg
    show g = h ∨ g ∈ s
    simp only [List.mem_append, List.mem_singleton] at hg; exact hg.elim Or.inr Or.inl

/-! ## Single steps -/

section Binding

variable {Handler : Type u} {Tv : Type v} {Hv : Type w} {Err : Type x} {Store : Type y}
variable (b : Binding Handler Tv Hv Err Store)

theorem send_no_call (payload : Tv) (h : Handler) (value : Tv) :
    Obs.call h value ∉ b.send payload := by
  unfold Binding.send
  split <;> simp

theorem op_no_call (s : Store) (o : Op Handler Tv) (h : Handler) (value : Tv) :
    Obs.call h value ∉ (b.op s o).2 := by
  cases o with
  | addDataHandler => simp [Binding.op]
  | removeDataHandler => simp [Binding.op]
  | listen => simp [Binding.op]
  | sendData payload => exact send_no_call b payload h value

theorem mem_deliver_call_iff (s : Store) (payload : Hv) (h : Handler) (value : Tv) :
    Obs.call h value ∈ b.deliver s payload ↔
      h ∈ b.registry.targets s ∧ b.cloneDown payload = .ok value := by
  unfold Binding.deliver
  split
  · rename_i v hv
    simp only [List.mem_map, Obs.call.injEq, hv, Except.ok.injEq]
    constructor
    · rintro ⟨g, hg, rfl, rfl⟩
      exact ⟨hg, rfl⟩
    · rintro ⟨hg, rfl⟩
      exact ⟨h, hg, rfl, rfl⟩
  · rename_i e he
    simp [he]

theorem deliver_error (s : Store) (payload : Hv) (e : Err)
    (he : b.cloneDown payload = .error e) :
    b.deliver s payload = [.cloneFailed .toTile e] := by
  simp [Binding.deliver, he]

theorem deliver_ok (s : Store) (payload : Hv) (value : Tv)
    (hv : b.cloneDown payload = .ok value) :
    b.deliver s payload = (b.registry.targets s).map (fun h => .call h value) := by
  simp [Binding.deliver, hv]

theorem mem_react_call_iff (respond : Reaction Handler Tv) (obs : List (Obs Handler Tv Hv Err))
    (h : Handler) (value : Tv) :
    Obs.call h value ∈ b.react respond obs ↔ Obs.call h value ∈ obs := by
  induction obs with
  | nil => simp [Binding.react]
  | cons o rest ih =>
    cases o with
    | call g w =>
      simp only [Binding.react, List.mem_cons, List.mem_append, ih, List.mem_flatMap]
      constructor
      · rintro (h1 | ⟨p, _, hp⟩ | h1)
        · exact Or.inl h1
        · exact absurd hp (send_no_call b p h value)
        · exact Or.inr h1
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
    | up => simp [Binding.react, ih]
    | cloneFailed => simp [Binding.react, ih]

theorem callsTo_send [DecidableEq Handler] (h : Handler) (payload : Tv) :
    callsTo h (b.send payload) = [] := by
  unfold Binding.send
  split <;> simp [callsTo]

theorem callsTo_append [DecidableEq Handler] (h : Handler) (xs ys : List (Obs Handler Tv Hv Err)) :
    callsTo h (xs ++ ys) = callsTo h xs ++ callsTo h ys := by
  induction xs with
  | nil => simp [callsTo]
  | cons o rest ih =>
    cases o with
    | call g w =>
      simp only [List.cons_append, callsTo, ih]
      split <;> simp
    | up => simp [callsTo, ih]
    | cloneFailed => simp [callsTo, ih]

theorem callsTo_flatMap_send [DecidableEq Handler] (h : Handler) (ps : List Tv) :
    callsTo h (ps.flatMap b.send) = [] := by
  induction ps with
  | nil => simp [callsTo]
  | cons p rest ih => simp [List.flatMap_cons, callsTo_append, callsTo_send, ih]

theorem callsTo_react [DecidableEq Handler] (respond : Reaction Handler Tv) (h : Handler)
    (obs : List (Obs Handler Tv Hv Err)) :
    callsTo h (b.react respond obs) = callsTo h obs := by
  induction obs with
  | nil => simp [Binding.react, callsTo]
  | cons o rest ih =>
    cases o with
    | call g w =>
      simp only [Binding.react, callsTo, callsTo_append, callsTo_flatMap_send, ih,
        List.nil_append]
    | up => simp [Binding.react, callsTo, ih]
    | cloneFailed => simp [Binding.react, callsTo, ih]

theorem callsTo_map_call [DecidableEq Handler] (h : Handler) (value : Tv) (hs : List Handler) :
    callsTo (Hv := Hv) (Err := Err) h (hs.map (fun g => Obs.call g value)) =
      List.replicate (hs.count h) value := by
  induction hs with
  | nil => simp [callsTo]
  | cons g rest ih =>
    simp only [List.map_cons, callsTo, ih, List.count_cons]
    by_cases hg : g = h
    · subst hg
      simp [List.replicate_succ]
    · have : (g == h) = false := by simpa using hg
      simp [hg, this]

/-! ## Runs -/

theorem run_append (respond : Reaction Handler Tv) (s : Store)
    (es fs : List (Event Handler Tv Hv)) :
    b.run respond s (es ++ fs) =
      ((b.run respond (b.run respond s es).1 fs).1,
        (b.run respond s es).2 ++ (b.run respond (b.run respond s es).1 fs).2) := by
  induction es generalizing s with
  | nil => simp [Binding.run]
  | cons e rest ih => simp [Binding.run, ih]

theorem mem_targets_run (hl : b.registry.Lawful) (respond : Reaction Handler Tv) (h : Handler)
    (s : Store) (es : List (Event Handler Tv Hv)) (hs : h ∈ b.registry.targets s)
    (hkeep : ∀ e ∈ es, e ≠ .op (.removeDataHandler h)) :
    h ∈ b.registry.targets (b.run respond s es).1 := by
  induction es generalizing s with
  | nil => exact hs
  | cons e rest ih =>
    simp only [Binding.run]
    refine ih _ ?_ (fun e' he' => hkeep e' (List.mem_cons_of_mem e he'))
    · have hne := hkeep e List.mem_cons_self
      cases e with
      | deliver => exact hs
      | op o =>
        cases o with
        | addDataHandler g => exact hl.mem_add_of_mem g h s hs
        | removeDataHandler g =>
          have : h ≠ g := by
            rintro rfl
            exact hne rfl
          exact hl.mem_remove_of_mem g h s this hs
        | listen => exact hs
        | sendData => exact hs

theorem not_mem_targets_run (hl : b.registry.Lawful) (respond : Reaction Handler Tv) (h : Handler)
    (s : Store) (es : List (Event Handler Tv Hv)) (hs : h ∉ b.registry.targets s)
    (hkeep : ∀ e ∈ es, e ≠ .op (.addDataHandler h)) :
    h ∉ b.registry.targets (b.run respond s es).1 := by
  induction es generalizing s with
  | nil => exact hs
  | cons e rest ih =>
    simp only [Binding.run]
    refine ih _ ?_ (fun e' he' => hkeep e' (List.mem_cons_of_mem e he'))
    · have hne := hkeep e List.mem_cons_self
      cases e with
      | deliver => exact hs
      | op o =>
        cases o with
        | addDataHandler g =>
          intro hm
          rcases hl.mem_of_mem_add g h s hm with rfl | hm
          · exact hne rfl
          · exact hs hm
        | removeDataHandler g => exact fun hm => hs (hl.mem_of_mem_remove g h s hm)
        | listen => exact hs
        | sendData => exact hs

theorem mem_run_call (respond : Reaction Handler Tv) (s : Store) (es : List (Event Handler Tv Hv))
    (h : Handler) (value : Tv) (hm : Obs.call h value ∈ (b.run respond s es).2) :
    ∃ before payload after, es = before ++ .deliver payload :: after ∧
      h ∈ b.registry.targets (b.run respond s before).1 ∧
      b.cloneDown payload = .ok value := by
  induction es generalizing s with
  | nil => simp [Binding.run] at hm
  | cons e rest ih =>
    simp only [Binding.run, List.mem_append] at hm
    rcases hm with hm | hm
    · cases e with
      | op o => exact absurd hm (op_no_call b s o h value)
      | deliver payload =>
        simp only [Binding.step, mem_react_call_iff, mem_deliver_call_iff] at hm
        exact ⟨[], payload, rest, rfl, by simpa [Binding.run] using hm.1, hm.2⟩
    · obtain ⟨before, payload, after, rfl, h1, h2⟩ := ih _ hm
      refine ⟨e :: before, payload, after, rfl, ?_, h2⟩
      simpa [Binding.run] using h1

theorem ready_mem_run (respond : Reaction Handler Tv) (s : Store)
    (es : List (Event Handler Tv Hv)) (hl : .op .listen ∈ es) :
    Obs.up .ready ∈ (b.run respond s es).2 := by
  induction es generalizing s with
  | nil => simp at hl
  | cons e rest ih =>
    simp only [Binding.run, List.mem_append]
    rcases List.mem_cons.mp hl with rfl | hl
    · left
      simp [Binding.step, Binding.op]
    · exact Or.inr (ih _ hl)

theorem call_after_ready (respond : Reaction Handler Tv) (s : Store)
    (es : List (Event Handler Tv Hv)) (hready : ReadyFirst es) (h : Handler) (value : Tv)
    (hm : Obs.call h value ∈ (b.run respond s es).2) :
    ∃ before payload after, es = before ++ .deliver payload :: after ∧
      Obs.up .ready ∈ (b.run respond s before).2 := by
  obtain ⟨before, payload, after, hes, -, -⟩ := mem_run_call b respond s es h value hm
  exact ⟨before, payload, after, hes, ready_mem_run b respond s before (hready _ _ _ hes)⟩

theorem called_after_add (hl : b.registry.Lawful) (respond : Reaction Handler Tv) (h : Handler)
    (s : Store) (mid : List (Event Handler Tv Hv)) (payload : Hv) (value : Tv)
    (hkeep : ∀ e ∈ mid, e ≠ .op (.removeDataHandler h))
    (hv : b.cloneDown payload = .ok value) :
    Obs.call h value ∈
      (b.run respond s (.op (.addDataHandler h) :: mid ++ [.deliver payload])).2 := by
  rw [run_append]
  apply List.mem_append_right
  have hmem : h ∈ b.registry.targets (b.run respond s (.op (.addDataHandler h) :: mid)).1 := by
    simp only [Binding.run]
    exact mem_targets_run b hl respond h _ mid (hl.mem_add h s) hkeep
  simp only [Binding.run, Binding.step, List.append_nil, mem_react_call_iff,
    mem_deliver_call_iff]
  exact ⟨hmem, hv⟩

theorem not_called_after_remove (hl : b.registry.Lawful) (respond : Reaction Handler Tv)
    (h : Handler) (s : Store) (mid : List (Event Handler Tv Hv)) (payload : Hv) (value : Tv)
    (hkeep : ∀ e ∈ mid, e ≠ .op (.addDataHandler h)) :
    Obs.call h value ∉
      (b.run respond (b.run respond s (.op (.removeDataHandler h) :: mid)).1
        [.deliver payload]).2 := by
  have hnot : h ∉ b.registry.targets (b.run respond s (.op (.removeDataHandler h) :: mid)).1 := by
    simp only [Binding.run]
    exact not_mem_targets_run b hl respond h _ mid (hl.not_mem_remove h s) hkeep
  simp only [Binding.run, Binding.step, List.append_nil, mem_react_call_iff,
    mem_deliver_call_iff]
  exact fun hm => hnot hm.1

theorem run_deliveries_store (respond : Reaction Handler Tv) (s : Store) (vs : List Hv) :
    (b.run respond s (vs.map .deliver)).1 = s := by
  induction vs with
  | nil => rfl
  | cons v rest ih => simpa [Binding.run, Binding.step] using ih

theorem callsTo_run_deliveries [DecidableEq Handler] (respond : Reaction Handler Tv) (h : Handler)
    (s : Store) (vs : List Hv) (clone : Hv → Tv)
    (hok : ∀ v ∈ vs, b.cloneDown v = .ok (clone v)) :
    callsTo h (b.run respond s (vs.map .deliver)).2 =
      vs.flatMap (fun v => List.replicate ((b.registry.targets s).count h) (clone v)) := by
  induction vs with
  | nil => simp [Binding.run, callsTo]
  | cons v rest ih =>
    simp only [List.map_cons, Binding.run, Binding.step, callsTo_append, callsTo_react,
      List.flatMap_cons]
    rw [ih (fun w hw => hok w (List.mem_cons_of_mem v hw)),
      deliver_ok b s v (clone v) (hok v List.mem_cons_self), callsTo_map_call]

theorem callsTo_run_deliveries_once [DecidableEq Handler] (respond : Reaction Handler Tv)
    (h : Handler) (s : Store) (vs : List Hv) (clone : Hv → Tv)
    (hok : ∀ v ∈ vs, b.cloneDown v = .ok (clone v))
    (hone : (b.registry.targets s).count h = 1) :
    callsTo h (b.run respond s (vs.map .deliver)).2 = vs.map clone := by
  rw [callsTo_run_deliveries b respond h s vs clone hok, hone]
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.flatMap_cons, List.map_cons]
    rw [ih (fun w hw => hok w (List.mem_cons_of_mem v hw))]
    rfl

end Binding

/-! ## What lawful registries leave open -/

theorem multiplicity_unspecified {Handler : Type u} [DecidableEq Handler] (h : Handler) :
    (Registry.set Handler).Lawful ∧ (Registry.multi Handler).Lawful ∧
      (Registry.set Handler).targets
          ((Registry.set Handler).add h ((Registry.set Handler).add h [])) = [h] ∧
      (Registry.multi Handler).targets
          ((Registry.multi Handler).add h ((Registry.multi Handler).add h [])) = [h, h] := by
  refine ⟨set_lawful Handler, multi_lawful Handler, ?_, ?_⟩
  · simp [Registry.set]
  · simp [Registry.multi]

theorem order_unspecified {Handler : Type u} [DecidableEq Handler] (g h : Handler)
    (hne : g ≠ h) :
    (Registry.set Handler).Lawful ∧ (Registry.newestFirst Handler).Lawful ∧
      (Registry.set Handler).targets
          ((Registry.set Handler).add h ((Registry.set Handler).add g [])) = [g, h] ∧
      (Registry.newestFirst Handler).targets
          ((Registry.newestFirst Handler).add h ((Registry.newestFirst Handler).add g [])) =
        [h, g] ∧
      [g, h] ≠ [h, g] := by
  refine ⟨set_lawful Handler, newestFirst_lawful Handler, ?_, ?_, ?_⟩
  · simp [Registry.set, Ne.symm hne]
  · simp [Registry.newestFirst, Ne.symm hne]
  · simp [hne]

/-! ## Channels -/

section Channel

variable {Handler : Type u} {Tv : Type v} {Hv : Type w} {Err : Type x} {Store : Type y}
variable (b : Binding Handler Tv Hv Err Store)

theorem callsTo_reliable [DecidableEq Handler] (respond : Reaction Handler Tv) (h : Handler)
    (s : Store) (sentSeq received : List Hv) (clone : Hv → Tv)
    (hch : Channel.reliable sentSeq received)
    (hok : ∀ v ∈ sentSeq, b.cloneDown v = .ok (clone v))
    (hone : (b.registry.targets s).count h = 1) :
    callsTo h (b.run respond s (received.map .deliver)).2 = sentSeq.map clone := by
  rw [show received = sentSeq from hch]
  exact callsTo_run_deliveries_once b respond h s sentSeq clone hok hone

theorem callsTo_lossy [DecidableEq Handler] (respond : Reaction Handler Tv) (h : Handler)
    (s : Store) (sentSeq received : List Hv) (clone : Hv → Tv)
    (hch : Channel.lossy sentSeq received)
    (hok : ∀ v ∈ sentSeq, b.cloneDown v = .ok (clone v))
    (hone : (b.registry.targets s).count h = 1) :
    (callsTo h (b.run respond s (received.map .deliver)).2).Sublist (sentSeq.map clone) := by
  rw [callsTo_run_deliveries_once b respond h s received clone
    (fun v hv => hok v (hch.subset hv)) hone]
  exact hch.map clone

theorem callsTo_reordering [DecidableEq Handler] (respond : Reaction Handler Tv) (h : Handler)
    (s : Store) (sentSeq received : List Hv) (clone : Hv → Tv)
    (hch : Channel.reordering sentSeq received)
    (hok : ∀ v ∈ sentSeq, b.cloneDown v = .ok (clone v))
    (hone : (b.registry.targets s).count h = 1) :
    (callsTo h (b.run respond s (received.map .deliver)).2).Perm (sentSeq.map clone) := by
  rw [callsTo_run_deliveries_once b respond h s received clone
    (fun v hv => hok v (hch.subset hv)) hone]
  exact hch.map clone

end Channel

/-! ## Web runtime guidance -/

theorem decodeUp_encodeUp {Payload : Type v} (signal : Up Payload) :
    WebRuntime.decodeUp (WebRuntime.encodeUp signal) = some signal := by
  cases signal <;> simp [WebRuntime.decodeUp, WebRuntime.encodeUp, WebRuntime.readyAction,
    WebRuntime.upPayloadAction]

theorem decodeDown_encodeDown {Payload : Type v} (payload : Payload) :
    WebRuntime.decodeDown (WebRuntime.encodeDown payload) = some payload := by
  simp [WebRuntime.decodeDown, WebRuntime.encodeDown]

theorem decodeUp_encodeDown {Payload : Type v} (payload : Payload) :
    WebRuntime.decodeUp (WebRuntime.encodeDown payload) = none := by
  simp [WebRuntime.decodeUp, WebRuntime.encodeDown, WebRuntime.readyAction,
    WebRuntime.upPayloadAction, WebRuntime.downPayloadAction]

theorem decodeDown_encodeUp {Payload : Type v} (signal : Up Payload) :
    WebRuntime.decodeDown (WebRuntime.encodeUp signal) = none := by
  cases signal <;> simp [WebRuntime.decodeDown, WebRuntime.encodeUp, WebRuntime.readyAction,
    WebRuntime.upPayloadAction, WebRuntime.downPayloadAction]

end Silmaril.Proofs.Semantics.WebTiles.Data
