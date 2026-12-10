module

public import Silmaril.Proofs.Machine.X86.SqliteVarint.Calls

public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint

open Silmaril.X86.SqliteVarint
open Silmaril.Machine.Ghidra.Varint
open Silmaril.Process (Memory)
open Short (Call)
open Monotonicity

variable {p q : Program Call} {s t : Codec.State} {m u : Memory}

theorem admitted (h : Scoped p s) : Admitted p s layout ∧ VexGhidra.SucceededOn p s layout := by
  induction p generalizing s with
  | skip => exact ⟨trivial, trivial⟩
  | call c =>
    obtain ⟨m, r⟩ := representable h.1 h.2.1
    obtain ⟨n, t, _, _, ok, _⟩ := physical h r
    exact ⟨allowed h, allowed h, (n, t), ok⟩
  | choice p q a b => exact ⟨⟨(a h.1).1, (b h.2).1⟩, (a h.1).2, (b h.2).2⟩
  | seq p q a b =>
    exact ⟨⟨(a h.1).1, fun ns t ran => (b (h.2 ns t ran)).1⟩,
      (a h.1).2, fun ns t ran => (b (h.2 ns t ran)).2⟩

private theorem spec_eq (f : Machine Call)
    (step : ∀ c s, Ready c s → ∀ y, f c s layout y ↔ y = Short.callSpec c s layout)
    (h : Scoped p s) (y : Outcome) : runs f p s layout y ↔ spec p s layout y := by
  induction p generalizing s y with
  | skip => rfl
  | call c => simp only [spec, runs, requests, step c s h]
  | choice p q a b => exact or_congr (a h.1 y) (b h.2 y)
  | seq p q a b =>
    change sequence (runs f p) (runs f q) s layout y ↔ sequence (spec p) (spec q) s layout y
    unfold sequence
    apply exists_congr
    intro z
    rw [a h.1]
    apply and_congr_right
    intro ran
    cases z with
    | error e => rfl
    | ok w =>
      obtain ⟨ns, t⟩ := w
      simp only [b (h.2 ns t ran)]

theorem native_spec (h : Scoped p s) (y : Outcome) :
    runs native p s layout y ↔ spec p s layout y :=
  spec_eq native (fun _ _ => call_spec) h y

theorem pcode_equivalent : Equivalent translated := fun _ _ h y =>
  (native_spec h y).trans (translated_iff (admitted h).1 y).symm

theorem lift_calls (f : Machine Call)
    (step : ∀ c s, Ready c s → ∀ y, f c s layout y ↔ native c s layout y) :
    Equivalent (runs f) := fun _ _ h y =>
  (native_spec h y).trans (spec_eq f (fun c s hc z => (step c s hc z).trans (call_spec hc z)) h y).symm

theorem order {target} (eq : Equivalent target) {d : Domain}
    (scope : ∀ s l, d s l → l = layout ∧ Scoped p s ∧ Scoped q s) :
    RefinesOn d (runs native p) (runs native q) ↔ RefinesOn d (target p) (target q) := by
  constructor <;> intro incl s l hd y ran <;> obtain ⟨rfl, hp, hq⟩ := scope s l hd
  · exact (eq _ _ hq y).mp (incl _ _ hd y ((eq _ _ hp y).mpr ran))
  · exact (eq _ _ hq y).mpr (incl _ _ hd y ((eq _ _ hp y).mp ran))

private theorem of_thread {ns} (ran : Threads p s m ns t u) (r : Represents s m) :
    runs native p s layout (.ok (ns, t)) ∧ Represents t u := by
  induction ran with
  | skip => exact ⟨rfl, r⟩
  | call h =>
    have rep := h.choose_spec.choose_spec.2.2.2.2.2.1
    exact ⟨⟨_, ⟨rfl, _, _, _, _, r, h, rfl⟩, rfl⟩, rep⟩
  | left _ ih => exact ⟨.inl (ih r).1, (ih r).2⟩
  | right _ ih => exact ⟨.inr (ih r).1, (ih r).2⟩
  | seq _ _ a b =>
    obtain ⟨x, rep⟩ := a r
    obtain ⟨y, ru⟩ := b rep
    exact ⟨⟨_, x, _, y, rfl⟩, ru⟩

theorem threaded (h : Scoped p s) (r : Represents s m) (y : Outcome) :
    runs native p s layout y ↔
      ∃ ns t u, y = .ok (ns, t) ∧ Threads p s m ns t u ∧ Represents t u := by
  constructor
  · intro ran
    induction p generalizing s m y with
    | skip => exact ⟨[], s, m, ran, .skip, r⟩
    | call c =>
      obtain ⟨z, hz, rfl⟩ := ran
      obtain ⟨n, t, u, rep, ok, _⟩ := physical h r
      rw [(call_spec h z).mp hz, ok]
      exact ⟨[n], t, u, rfl, .call rep, (of_thread (.call rep) r).2⟩
    | choice p q a b =>
      rcases ran with left | right
      · obtain ⟨ns, t, u, eq, th, ru⟩ := a h.1 r _ left
        exact ⟨ns, t, u, eq, .left th, ru⟩
      · obtain ⟨ns, t, u, eq, th, ru⟩ := b h.2 r _ right
        exact ⟨ns, t, u, eq, .right th, ru⟩
    | seq p q a b =>
      obtain ⟨z, hz, last⟩ := ran
      obtain ⟨ns, t, u, rfl, th, ru⟩ := a h.1 r _ hz
      obtain ⟨w, hw, rfl⟩ := last
      obtain ⟨ms, v, i, rfl, tv, rv⟩ := b (h.2 ns t ((native_spec h.1 _).mp hz)) ru _ hw
      exact ⟨ns ++ ms, v, i, rfl, .seq th tv, rv⟩
  · rintro ⟨ns, t, u, rfl, th, _⟩
    exact (of_thread th r).1

theorem frame (h : Scoped p s) {ns} (ran : runs native p s layout (.ok (ns, t))) :
    Framed layout s t :=
  translated_frame (admitted h).1 ((pcode_equivalent _ _ h _).mp ran)

private theorem slots {addr v} (hp : addr = 8 ∨ addr = 72)
    (h : Slot s addr v) (base : s.base = 0) (f : Framed layout s t) : Slot t addr v := by
  intro i
  have ho : Outside layout (s.base + (addr + i.val)) := by
    simp only [Outside, layout, base, Nat.zero_add]
    have := i.isLt
    omega
  rw [← f.2.2.2 _ ho]
  exact h i

set_option maxRecDepth 6000 in
theorem inhabited : common witness layout := by
  refine ⟨rfl, ⟨rfl, by decide, ?_, .two 128 0 (by decide) (by decide) (by decide) (by decide)⟩, ?_⟩
  all_goals unfold Slot; decide +kernel

private theorem closed_call {c} (h : Supported (.call c)) (hs : common s layout) :
    Ready c s ∧ ∀ n t, Short.callSpec c s layout = .ok (n, t) → common t layout := by
  rcases hs with ⟨_, ⟨base, size, codec, inp⟩, len⟩
  have ready : Ready c s := by
    cases c with
    | length _ => exact ⟨base, size, len, .length⟩
    | put _ => exact ⟨base, size, codec, .put h⟩
    | get => exact ⟨base, size, codec, inp⟩
  refine ⟨ready, ?_⟩
  intro n t eq
  obtain ⟨m, r⟩ := representable base size
  obtain ⟨a, b, u, rep, ok, post⟩ := physical ready r
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (eq.symm.trans ok))
  obtain ⟨ran, ru⟩ := of_thread (.call rep) r
  have f := frame (p := .call c) ready ran
  exact ⟨rfl, ⟨ru.base, ru.size, slots (.inr rfl) codec base f, post (.inl inp)⟩,
    slots (.inl rfl) len base f⟩

theorem closed (h : Supported p) (hs : common s layout) :
    Scoped p s ∧ ∀ ns t, spec p s layout (.ok (ns, t)) → common t layout := by
  induction p generalizing s with
  | skip =>
    refine ⟨trivial, ?_⟩
    intro ns t eq
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
    exact hs
  | call c =>
    obtain ⟨ready, post⟩ := closed_call h hs
    refine ⟨ready, ?_⟩
    rintro ns t ⟨z, eq, out⟩
    cases z with
    | error _ => cases out
    | ok w =>
      obtain ⟨n, u⟩ := w
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj out)
      exact post _ _ eq.symm
  | choice p q a b =>
    obtain ⟨hp, ap⟩ := a h.1 hs
    obtain ⟨hq, bq⟩ := b h.2 hs
    exact ⟨⟨hp, hq⟩, fun ns t ran => ran.elim (ap ns t) (bq ns t)⟩
  | seq p q a b =>
    obtain ⟨hp, ap⟩ := a h.1 hs
    refine ⟨⟨hp, fun ns t ran => (b h.2 (ap ns t ran)).1⟩, ?_⟩
    rintro ns t ⟨z, hz, last⟩
    cases z with
    | error _ => cases last
    | ok w =>
      obtain ⟨ms, u⟩ := w
      obtain ⟨v, hv, eq⟩ := last
      cases v with
      | error _ => cases eq
      | ok z =>
        obtain ⟨ks, r⟩ := z
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
        exact (b h.2 (ap ms u hz)).2 ks _ hv

theorem completed (h : Scoped p s) (r : Represents s m) :
    ∃ ns t u, Threads p s m ns t u ∧ Represents t u ∧ Framed layout s t := by
  obtain ⟨y, hy⟩ := translated_nonempty (admitted h).1
  have ran := (pcode_equivalent p s h y).mpr hy
  obtain ⟨ns, t, u, rfl, thread, rt⟩ := (threaded h r y).mp ran
  exact ⟨ns, t, u, thread, rt, frame h ran⟩

/-- No initialized buffer premise for put followed by get. -/
theorem roundtrip {x : UInt64} (ready : Ready (.put x) s) (r : Represents s m) :
    ∃ t u, Threads (.seq (.call (.put x)) (.call .get)) s m [measured x, measured x] t u ∧
      Represents t u ∧ Framed layout s t ∧
      t.events.back? = some ⟨.store, .result, 32, 8, x.toNat⟩ ∧
      ∀ i, i < 8 → Short.byteAt? t (32 + i) = some (x.toNat / 256^i).toUInt8 := by
  have short : x.toNat < 16384 := allowed ready
  have hb : Short.backed s layout.buffer (Short.width x).toNat := by
    simp [Short.backed, Short.width, layout, r.base]
    split <;> have := r.size <;> simp <;> omega
  have hr : Short.backed s layout.result 8 := by
    simp [Short.backed, layout, r.base]; have := r.size; omega
  obtain ⟨j, k, hp, hj, hk, ev, bytes⟩ := Short.roundtrip x s layout short rfl hb hr
  rw [Short.put_eq x s layout short] at hp
  rw [Short.get_eq j layout hj] at hk
  obtain ⟨n, t, u, a, ok, next⟩ := physical ready r
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (ok.symm.trans hp))
  obtain ⟨first, ru⟩ := of_thread (.call a) r
  have f := frame (p := .call (.put x)) ready first
  have g : Ready .get t :=
    ⟨ru.base, ru.size, slots (.inr rfl) ready.2.2.1 r.base f, next (.inr rfl)⟩
  obtain ⟨n, v, w, b, ok, _⟩ := physical g ru
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (ok.symm.trans hk))
  obtain ⟨last, rw⟩ := of_thread (.call b) ru
  have z := frame (p := .call .get) g last
  refine ⟨v, w, .seq (.call a) (.call b), rw, ?_, ev, bytes⟩
  exact ⟨f.1.trans z.1, f.2.1.trans z.2.1, f.2.2.1.trans z.2.2.1,
    fun i hi => (f.2.2.2 i hi).trans (z.2.2.2 i (f.1 ▸ hi))⟩

private theorem mixed (w x : UInt64) (small : x.toNat < 16384) :
    ∃ t, (∀ y, runs native (mix w x) witness layout y ↔
      y = .ok ([measured w, measured x, measured x], t)) ∧
      t.events.back? = some ⟨.store, .result, 32, 8, x.toNat⟩ := by
  have ready := (closed (p := mix w x) ⟨trivial, small, trivial, trivial⟩ inhabited).1
  have hb : Short.backed witness layout.buffer (Short.width x).toNat := by
    unfold Short.width; split <;> exact ⟨by decide, by decide⟩
  obtain ⟨t, r, e, _⟩ := mix_success w x witness layout small rfl hb ⟨by decide, by decide⟩
  exact ⟨t, fun y => (pcode_equivalent _ _ ready y).trans (r y), e⟩

theorem strict_choice (w : UInt64) :
    let a := runs native (mix w 128)
    let b := runs native (.choice (mix w 128) (mix w 129))
    RefinesOn common a b ∧ ¬ RefinesOn common b a := by
  refine ⟨fun _ _ _ _ h => .inl h, ?_⟩
  intro rev
  obtain ⟨s, hs, es⟩ := mixed w 128 (by decide)
  obtain ⟨t, ht, et⟩ := mixed w 129 (by decide)
  have h := (hs _).mp (rev _ _ inhabited _ (.inr ((ht _).mpr rfl)))
  have eq := (Prod.mk.inj (Except.ok.inj h)).2
  rw [eq, es] at et
  cases et

theorem overlong (rep : Represents witness m) :
    ∃ t u, Reports .get witness m 2 t u ∧
      t.events.toList = [⟨.load, .buffer, 16, 1, 128⟩, ⟨.load, .buffer, 17, 1, 0⟩, ⟨.store, .result, 32, 8, 0⟩] ∧
      ∀ i, i < 8 → Short.byteAt? t (32 + i) = some 0 := by
  obtain ⟨n, t, u, ran, ok, _⟩ := physical inhabited.2.1 rep
  obtain ⟨v, hv, _, bytes⟩ := Short.get_two witness layout 128 0 rfl ⟨by decide, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  rw [Short.get_eq _ _ (allowed inhabited.2.1)] at hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (ok.symm.trans hv))
  refine ⟨t, u, ran, ?_, ?_⟩
  · have tape : (Short.getSpec witness layout).toOption.map (fun z => z.2.events.toList) =
        some [⟨.load, .buffer, 16, 1, 128⟩, ⟨.load, .buffer, 17, 1, 0⟩, ⟨.store, .result, 32, 8, 0⟩] := rfl
    rw [hv] at tape
    exact Option.some.inj tape
  · simpa [layout] using bytes

end Silmaril.Proofs.Machine.X86.SqliteVarint
