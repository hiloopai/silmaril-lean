module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Ownership

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Proofs

open Silmaril.X86.MemoryModel.Tso
open AtomicWord.WithFutex (PC Extra)
open ExtensionRace (run actions Fault)
open ExtensionRace.WithFutex (profile sync)
open RaceUB (Channel Mark History Action record)

variable {T Q : Type} [DecidableEq T] {k : Nat} {o o' : Option T} {h : History T}

-- The holder sees all earlier plain events. Between owners the word
-- channel carries those marks. Retrying and parking never lose them.
private def carrier (k : Nat) (o : Option T) : Channel T := o.elim (.mutex k) .thread

private def Seen (k : Nat) (o : Option T) (h : History T) : Prop :=
  ∀ m ∈ h, m.seen (carrier k o) = true

private theorem advance {t : T} {op edge}
    (mv : Change k t o op edge o') (seen : Seen k o h) :
    Seen k o' ((edge.map (fun (s, u) => Action.sync s u)).toList.foldl record h) := by
  cases mv with
  | stay =>
    cases edge with
    | none => exact seen
    | some pair =>
      obtain ⟨s, u⟩ := pair
      intro v hv
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hv
      simp [Mark.advance, seen m hm]
  | take | drop =>
    intro v hv
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hv
    have hs := seen m hm
    simp [carrier] at hs
    simp [carrier, Mark.advance, RaceUB.Sync.edge, hs]

private theorem plain {e : XEvent T} (seen : Seen k (some e.thread) h) :
    Seen k (some e.thread) (record h (.mem e)) := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl | hm
  · simp [Mark.start, carrier]
  · exact seen m hm

variable {a : Futex.Addr} {pc : Q → PC} {P : Control.Program AtomicWord.WithFutex.interface T Q}

private abbrev State (T Q : Type) := (T → Q) × (Mem × Futex.Slots T)

private def Inv (a : Futex.Addr) (pc : Q → PC) (x : State T Q) (h : History T) : Prop :=
  ∃ o, Own pc x.1 (Futex.readWord x.2.1 a) o ∧ Seen a.val o h

private theorem step (ok : Discipline a pc P) {x y : State T Q} {z}
    (hz : (run (profile T .sc) P.interleave).Tr x z y) (hx : Inv a pc x h) :
    Inv a pc y ((actions sync (Visible.events [z])).foldl record h) := by
  obtain ⟨o, inv, seen⟩ := hx
  cases z with
  | env => exact hz.1.2.1.elim
  | silent t =>
    obtain ⟨⟨move, others⟩, same⟩ := hz.1
    exact ⟨o, preserve inv others (ok.silent move) (by rw [← same]; exact inv.free), seen⟩
  | effect t e =>
    obtain ⟨c, r, ⟨offer, others⟩, ans⟩ := hz.1
    rcases c with c | c <;> rcases e with e | e
    · obtain ⟨src, dst, sep⟩ := ok.plain offer ans.2.1.1
      have free := word_frame ans.2.1 sep
      have next := preserve inv others (iff_of_true dst src) (free ▸ inv.free)
      have owner : o = some e.thread := (issuer ans.2.1.1).symm ▸ (inv.held t).mp src
      subst o
      exact ⟨_, next, plain seen⟩
    · exact ans.elim
    · exact ans.elim
    · have call := ok.extra offer
      rcases c with c | c <;> rcases e with e | e
      · obtain ⟨rfl, upd⟩ := AtomicWord.sc_iff.mp ans.2.1
        obtain ⟨o', next, mv⟩ := change inv others call upd
        refine ⟨o', next, ?_⟩
        have hh := advance mv seen
        simp only [Visible.events, actions, List.filterMap_cons, List.filterMap_nil,
          sync, Sum.elim_inr, Sum.elim_inl]
        cases eq : ExtensionRace.AtomicWord.sync ⟨t, c, r⟩ <;> simpa [eq] using hh
      · exact ans.elim
      · exact ans.elim
      · have eq : y.2.1 = x.2.1 := ans.2.2
        exact ⟨o, preserve inv others (futex_same call) (by rw [eq]; exact inv.free), seen⟩

private theorem track (ok : Discipline a pc P) {x y : State T Q} {es}
    (path : Visible.Runs (run (profile T .sc) P.interleave) x es y) (hx : Inv a pc x h) :
    Inv a pc y ((actions sync es).foldl record h) := by
  obtain ⟨zs, path, rfl⟩ := path
  induction path generalizing h with
  | refl => exact hx
  | @stepL x z v zs y hz _ ih =>
    have eq : Visible.events (z :: zs) = Visible.events [z] ++ Visible.events zs := by
      cases z <;> rfl
    rw [eq, actions, List.filterMap_append, List.foldl_append]
    exact ih (step ok hz hx)

variable {q q' : T → Q} {m : Mem} {es : List (XEvent T ⊕ Extra T)}

theorem sc_history (ok : Discipline a pc P) (start : Unheld pc q)
    {s : Mem × Futex.Slots T}
    (path : Visible.Runs (run (profile T .sc) P.interleave) (q, (profile T .sc).initial m) es (q', s)) :
    AtomicWord.WithFutex.Exclusive (pc ∘ q') ∧
    ∀ t, pc (q' t) = .held → ∀ mark ∈ (actions sync es).foldl record [], mark.seen (.thread t) = true := by
  obtain ⟨o, inv, seen⟩ := track (h := []) ok path ⟨none, initial start, by simp [Seen]⟩
  exact ⟨fun t u ht hu => Option.some.inj (((inv.held t).mp ht).symm.trans ((inv.held u).mp hu)),
    fun t ht => by rw [(inv.held t).mp ht] at seen; exact seen⟩

theorem sc_no_fault (ok : Discipline a pc P) (start : Unheld pc q) :
    ¬ Fault (profile T .sc) sync .conflict P.interleave q m := by
  rintro ⟨_, _, _, t, _, _, e, _, path, _, offer, obs, _, bad⟩
  have seen := (sc_history ok start path).2 t (ok.plain offer.1 obs).1
  obtain ⟨v, hv, conflict⟩ := List.any_eq_true.mp bad
  simp [issuer obs, seen v hv] at conflict

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Proofs
