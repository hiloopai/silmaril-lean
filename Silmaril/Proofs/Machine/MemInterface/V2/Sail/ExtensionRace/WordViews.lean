module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Thms
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.Clean

/-! The publication channel of a reserved word is its latest message's
release view. Only ordinary data bytes need to satisfy `Tracks`. -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord.Proofs

open RaceUB.Protocol Sail.AtomicWord
open Sail.Futex (Addr)
open Silmaril.X86.MemoryModel.Tso

variable {T : Type} {W : Addr → Prop} {s v : RA.State T}

-- Non-reserved indices represent no publication at all.
private noncomputable def pub (W : Addr → Prop) (s : RA.State T) (k : Nat) : RA.View := by
  classical
  exact if ∃ a, W a ∧ a.val = k then RA.released s (s.latest k) else fun _ => 0

private theorem pub_at {a} (ha : W a) : pub W s a.val = prior s a := by
  have h : ∃ b, W b ∧ b.val = a.val := ⟨a, ha, rfl⟩
  simp only [pub, h, ↓reduceIte, prior]

private theorem pub_mono (le : ∀ a, W a → ∀ x, prior s a x ≤ prior v a x) (k x : Nat) :
    pub W s k x ≤ pub W v k x := by
  by_cases hk : ∃ a, W a ∧ a.val = k
  · obtain ⟨a, ha, rfl⟩ := hk
    rw [pub_at ha, pub_at ha]
    exact le a ha x
  · simp [pub, hk]

-- Installing a fresh message never lowers the release at an unchanged stamp.
private theorem fresh_mono {k} {msg : RA.Message} (fresh : s.history k = none)
    (upd : v.history = Function.update s.history k (some msg)) (i x : Nat) :
    RA.released s i x ≤ RA.released v i x := by
  by_cases eq : i = k
  · subst i; simp [RA.released, fresh]
  · simp [RA.released, upd, eq]

private theorem track_mono {h : RaceUB.History T} {a b : RAState T} {x : Nat}
    (track : Tracks h a x) (same : b.bytes.latest x = a.bytes.latest x)
    (le : ∀ c, a.view c x ≤ b.view c x) : Tracks h b x := by
  unfold Tracks at track ⊢
  rw [same]
  rcases track with zero | ⟨m, mh, hw, hx, seen⟩
  · exact .inl zero
  · exact .inr ⟨m, mh, hw, hx, fun c hc => (seen c hc).trans (le c)⟩

def Inv (W : Addr → Prop) (h : RaceUB.History T) (s : RA.State T) : Prop :=
  ∀ x, Data W x → Tracks h ⟨s, pub W s⟩ x

theorem inv_initial (m : Mem) : Inv W [] (RA.initial (T := T) m) := fun _ _ => .inl rfl

variable [DecidableEq T] {t : T} {e : XEvent T} {h : RaceUB.History T}

private theorem ordinary_prior (st : RA.Step s e v) (data : ∀ x, RaceUB.Covers e x → Data W x)
    (a : Addr) (ha : W a) (x : Nat) : prior s a x ≤ prior v a x := by
  cases st with
  | load | fence => exact le_rfl
  | store t b bs k pos fresh later =>
    have outside : ¬ RA.InSpan b bs.length a.val :=
      fun cover => data _ cover a ha (by simp [RA.InSpan])
    have eq : (RA.store s t b bs k).latest a.val = s.latest a.val := by
      simp [RA.store, RA.advance, outside]
    unfold prior
    rw [eq]
    exact fresh_mono fresh rfl _ x

theorem plain {c r} (hh : RA.handler t c r e s v) (inv : Inv W h s)
    (data : ∀ x, RaceUB.Covers e x → Data W x)
    (ok : RaceUB.detects .conflict h (.mem e) = false) :
    Control.sc t c r e (RA.finalMem s) (RA.finalMem v) ∧ Inv W (RaceUB.record h (.mem e)) v := by
  obtain ⟨step, next⟩ := mem_step inv data hh.2 ok
  refine ⟨ExtensionRace.Proofs.sc_handle hh.1 step, fun x hx => track_mono (next x hx) rfl ?_⟩
  intro ch
  cases ch with
  | thread => exact le_rfl
  | mutex k => exact pub_mono (ordinary_prior hh.2 data) k x

variable {c : Sail.AtomicWord.Cmd} {old : Sail.Futex.Word} {f : Event T}

private theorem atomic_prior (st : ra t c old f s v) (a : Addr) (x : Nat) :
    prior s a x ≤ prior v a x := by
  by_cases same : c.addr.val = a.val
  · simpa only [prior, same] using ra_carries st x
  have outside : ¬ RA.InSpan c.addr.val 4 a.val := by
    have := c.addr.aligned
    have := a.aligned
    unfold RA.InSpan
    omega
  unfold prior
  rw [(ra_frame st outside).1]
  obtain ⟨rfl, _, _, next⟩ := st
  split at next
  · obtain ⟨k, fresh, _, rfl⟩ := next
    exact fresh_mono fresh rfl _ x
  · subst v; exact le_rfl

private theorem thread_mono (st : ra t c old f s v) (u : T) (x : Nat) :
    s.view u x ≤ v.view u x := by
  obtain ⟨rfl, _, _, next⟩ := st
  split at next
  · obtain ⟨k, _, _, rfl⟩ := next
    by_cases eq : u = t
    · subst u
      simp only [commit, Function.update_self]
      split
      · exact RA.advance_mono ..
      · exact (Nat.le_max_left ..).trans (RA.advance_mono (RA.join (s.view t) (prior s c.addr)) _ _ _ x)
    · simp [commit, eq]
  · subst v
    by_cases eq : u = t
    · subst u; simp only [miss, Function.update_self]; exact RA.advance_mono ..
    · simp [miss, eq]

private theorem transmit {a b : RAState T} {x : Nat} (tracks : Tracks h a x)
    (same : b.bytes.latest x = a.bytes.latest x)
    (le : ∀ ch, a.view ch x ≤ b.view ch x) (op : RaceUB.Sync T)
    (edge : a.view (op.edge t).1 x ≤ b.view (op.edge t).2 x) :
    Tracks (RaceUB.record h (.sync t op)) b x := by
  apply track_mono (sync_step tracks t op)
  · cases (op.edge t).2 <;> exact same
  intro ch
  generalize (op.edge t).1 = src, (op.edge t).2 = dst at edge ⊢
  have eq : (a.transfer src dst).view ch =
      if ch = dst then RA.join (a.view dst) (a.view src) else a.view ch := by
    cases ch <;> cases dst <;> simp [RAState.transfer, RAState.view, Function.update_apply]
  rw [eq]
  split
  · subst ch; exact max_le (le dst) edge
  · exact le ch

-- A conservative observer may drop edges, but cannot add any. This also
-- covers a failed CAS, which cannot publish or import protected data.
theorem atomic {edges : Edges T (Event T)} (sound : edges f = none ∨ edges f = sync f)
    (st : ra t c old f s v) (inv : Inv W h s) (key : W c.addr) :
    sc t c old f (RA.finalMem s) (RA.finalMem v) ∧
      Inv W (ExtensionRace.Proofs.advance edges h f) v := by
  refine ⟨sc_iff.mpr ⟨st.1, ra_update st⟩, fun x hx => ?_⟩
  have same := (ra_frame st (hx c.addr key)).1
  have le (ch) : (RAState.mk s (pub W s)).view ch x ≤ (RAState.mk v (pub W v)).view ch x := by
    cases ch with
    | thread t => exact thread_mono st t x
    | mutex k => exact pub_mono (fun a _ => atomic_prior st a) k x
  have idle : Tracks h ⟨v, pub W v⟩ x := track_mono (inv x hx) same le
  unfold ExtensionRace.Proofs.advance
  rcases sound with skip | use
  · rw [skip]; exact idle
  rw [use, st.1]
  unfold sync
  by_cases rel : c.releases = true
  · simp only [rel, ↓reduceIte]
    apply transmit (inv x hx) same le
    change s.view t x ≤ pub W v c.addr.val x
    rw [pub_at key]
    exact ra_release st (eq_of_beq rel) x
  by_cases acq : c.acquires old = true
  · simp only [rel, acq, Bool.false_eq_true, ↓reduceIte]
    apply transmit (inv x hx) same le
    change pub W s c.addr.val x ≤ v.view t x
    rw [pub_at key]
    exact ra_acquire st acq x
  · simp only [rel, acq, Bool.false_eq_true, ↓reduceIte]
    exact idle

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord.Proofs
