module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.RA.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Proofs

open Silmaril.X86.MemoryModel.Tso
open Protocol

variable {T : Type}

private theorem caught_up {h : History T} {s : RAState T} {e : XEvent T} {x : Nat}
    (tracks : Tracks h s x) (ok : detects .conflict h (.mem e) = false) (hx : Covers e x) :
    s.bytes.latest x ≤ s.bytes.view e.thread x := by
  rcases tracks with zero | ⟨m, hm, hw, cover, reached⟩
  · rw [zero]; exact Nat.zero_le _
  apply reached (.thread e.thread)
  cases seen : m.seen (.thread e.thread) with
  | true => rfl
  | false =>
    have hit : conflicts .conflict m.event e = true :=
      (conflicts_iff ..).mpr ⟨by simp [Policy.matches, hw], x, cover, hx⟩
    have race : detects .conflict h (.mem e) = true :=
      List.any_eq_true.mpr ⟨m, hm, by simp [hit, seen]⟩
    rw [ok] at race
    cases race

variable [DecidableEq T]

private theorem track_frame {h : History T} {s : RAState T} {b : RA.State T} {e : XEvent T}
    {x : Nat} (tracks : Tracks h s x) (hs : RA.Step s.bytes e b)
    (frame : b.latest x = s.bytes.latest x) :
    Tracks (record h (.mem e)) { s with bytes := b } x := by
  rcases tracks with zero | ⟨m, hm, hw, cover, reached⟩
  · exact .inl (frame.trans zero)
  refine .inr ⟨m, List.mem_cons_of_mem _ hm, hw, cover, fun c seen => ?_⟩
  rw [frame]
  apply le_trans (reached c seen)
  cases c with
  | mutex k => exact le_rfl
  | thread t => exact RA.view_mono hs t x

theorem mem_step {Data : Nat → Prop} {h : History T} {s : RAState T}
    {b : RA.State T} {e : XEvent T}
    (tracks : ∀ x, Data x → Tracks h s x) (data : ∀ x, Covers e x → Data x)
    (hs : RA.Step s.bytes e b) (ok : detects .conflict h (.mem e) = false) :
    SCStep (RA.finalMem s.bytes) e (RA.finalMem b) ∧
      ∀ x, Data x → Tracks (record h (.mem e)) { s with bytes := b } x := by
  have seen := fun x (hx : Covers e x) => caught_up (tracks x (data x hx)) ok hx
  cases e with
  | rmw => cases hs
  | fence t =>
    obtain ⟨hl, hf⟩ := RA.fence_frame hs
    rw [hf]
    exact ⟨.fence .., fun x dx => track_frame (tracks x dx) hs (congrFun hl x)⟩
  | load t a bs =>
    obtain ⟨hl, hf⟩ := RA.load_frame hs
    rw [hf]
    exact ⟨.load _ _ _ _ (RA.load_latest hs seen),
      fun x dx => track_frame (tracks x dx) hs (congrFun hl x)⟩
  | store t a bs =>
    obtain ⟨hf, writer⟩ := RA.store_latest hs seen
    rw [hf]
    refine ⟨.store .., fun x dx => ?_⟩
    by_cases cover : RA.InSpan a bs.length x
    · refine .inr ⟨Mark.start (.store t a bs), List.mem_cons_self .., rfl, cover, ?_⟩
      intro c hseen
      have : c = .thread t := of_decide_eq_true hseen
      subst c
      exact writer x cover
    · exact track_frame (tracks x dx) hs (RA.store_frame hs cover).1

private theorem transfer_view (s : RAState T) (src dst c : Channel T) :
    (s.transfer src dst).view c =
      if c = dst then RA.join (s.view dst) (s.view src) else s.view c := by
  cases c <;> cases dst <;> simp [RAState.view, RAState.transfer, Function.update_apply]

private theorem transfer_frame (s : RAState T) (src dst : Channel T) :
    (s.transfer src dst).bytes.latest = s.bytes.latest ∧
      RA.finalMem (s.transfer src dst).bytes = RA.finalMem s.bytes := by
  cases dst <;> exact ⟨rfl, rfl⟩

theorem sync_step {h : History T} {s : RAState T} {x : Nat}
    (tracks : Tracks h s x) (t : T) (op : Sync T) :
    Tracks (record h (.sync t op)) (s.transfer (op.edge t).1 (op.edge t).2) x := by
  unfold Tracks
  rw [(transfer_frame ..).1]
  rcases tracks with zero | ⟨m, hm, hw, cover, reached⟩
  · exact .inl zero
  refine .inr ⟨m.advance (.sync t op), List.mem_map.mpr ⟨m, hm, rfl⟩, hw, cover, ?_⟩
  intro c seen
  simp only [Mark.advance, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at seen
  rw [transfer_view]
  by_cases hd : c = (op.edge t).2
  · subst c
    rw [ite_eq_left rfl]
    rcases seen with own | ⟨_, imported⟩
    · exact (reached _ own).trans (le_max_left ..)
    · exact (reached _ imported).trans (le_max_right ..)
  · rw [ite_eq_right hd]
    exact reached c (seen.resolve_right (fun h => hd h.1))

private theorem replay_from {s u : RAState T} {as : List (Action T)}
    (run : Execution RAStep s as u) (h : History T)
    (tracks : ∀ x, Tracks h s x) (ok : clean .conflict h as = true) :
    Execution Protocol.step (RA.finalMem s.bytes) as (RA.finalMem u.bytes) := by
  induction run generalizing h with
  | nil => exact .nil _
  | cons hs _ ih =>
    simp only [clean, Bool.and_eq_true, Bool.not_eq_true'] at ok
    cases hs with
    | mem hstep =>
      obtain ⟨sc, tracks'⟩ := mem_step (Data := fun _ => True) (fun x _ => tracks x)
        (fun _ _ => trivial) hstep ok.1
      exact .cons sc (ih _ (fun x => tracks' x trivial) ok.2)
    | sync t op =>
      exact .cons (transfer_frame ..).2 (ih _ (fun x => sync_step (tracks x) t op) ok.2)

theorem sync_replay {m : Mem} {as : List (Action T)} {s : RAState T}
    (run : Execution RAStep (RAState.embed (RA.initial m)) as s)
    (ok : clean .conflict [] as = true) :
    Execution Protocol.step m as (RA.finalMem s.bytes) :=
  replay_from run [] (fun _ => .inl rfl) ok

private theorem embed_run {s u : RA.State T} {es : List (XEvent T)}
    (run : Execution RA.Step s es u) :
    Execution RAStep (RAState.embed s) (es.map Action.mem) (RAState.embed u) := by
  induction run with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (.mem _ hs) ih

omit [DecidableEq T] in
private theorem unembed_sc {m u : Mem} {es : List (XEvent T)}
    (run : Execution Protocol.step m (es.map Action.mem) u) :
    Execution SCStep m es u := by
  induction es generalizing m with
  | nil => cases run; exact .nil _
  | cons e es ih => cases run with | cons hs rest => exact .cons hs (ih rest)

theorem ra_replay {m : Mem} {es : List (XEvent T)} {s : RA.State T}
    (run : Execution RA.Step (RA.initial m) es s)
    (ok : clean .conflict [] (es.map Action.mem) = true) :
    Execution SCStep m es (RA.finalMem s) :=
  unembed_sc (sync_replay (embed_run run) ok)

variable {Q : Type} {P : Control.Program V2.X86.x86Interface T Q}
    {q q' : Q} {m u : Mem} {es : List (XEvent T)}

theorem of_ra (run : RA.Runs P q q' m es u) : RaceUB.Runs .conflict P q q' m es u := by
  obtain ⟨hc, s, hm, rfl⟩ := (RA.runs_iff ..).mp run
  rcases clean_or_fault (p := .conflict) (act := Action.mem) (base := SCStep) (v := m) hc hm
      (fun _ _ h k => ⟨_, ra_replay h k⟩) with ok | bad
  · exact .inr ⟨hc, ok, _, ra_replay hm ok, rfl⟩
  · exact .inl bad

theorem sync_of_ra {P : Control.Program (extended T) T Q} {q q' : Q × World T}
    {as : List (Action T)} (run : RARuns P q q' m as u) :
    Protocol.Runs .conflict P q q' m as u := by
  obtain ⟨hc, s, hm, rfl⟩ := run
  rcases clean_or_fault (p := .conflict) (act := id) (base := Protocol.step) (v := m) hc hm
      (fun _ _ h k => ⟨_, sync_replay h (by simpa using k)⟩) with ok | bad
  · exact .inr ⟨hc, ok, _, sync_replay hm (by simpa using ok), rfl⟩
  · exact .inl bad

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Proofs
