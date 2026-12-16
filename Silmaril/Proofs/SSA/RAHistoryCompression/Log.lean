module

public import Silmaril.SSA.RAHistoryCompression.Defs

public section

namespace SSA.RAF.Proofs

variable {A : Type} {j : Log A} {J K : Archive A} {U V W Z : RA.View A}
  {x : A} {v : Val A} {a s t : ℕ}

theorem reads_iff (hb : j.bounded) (he : j.tip ≠ none) :
    j.reads s v W ↔ s = j.na ∧ j.tip = some (.data v, W) := by
  constructor
  · rintro ⟨r, hr, hs, hall⟩
    have := hall _ he
    have := hb r (by rw [hr]; exact Option.some_ne_none _)
    have hh : r = j.na := by omega
    exact ⟨by omega, by simpa only [Log.tip, ← hh] using hr⟩
  · rintro ⟨rfl, hv⟩
    exact ⟨_, hv, le_rfl, hb⟩

theorem writes_iff (hb : j.bounded) (he : j.tip ≠ none) :
    j.writes s t ↔ j.na ≤ s ∧ j.na < t := by
  constructor
  · exact fun h => ⟨h.2.1, h.2.2 _ he⟩
  · exact fun ⟨hs, ht⟩ => ⟨by omega, hs, fun _ h => (hb _ h).trans_lt ht⟩

theorem raceII_iff (hb : j.bounded) (he : j.tip ≠ none) :
    (∃ t, j.msgs.msg t ≠ none ∧ s < t) ↔ s < j.na :=
  ⟨fun ⟨_, ht, h⟩ => h.trans_le (hb _ ht), fun h => ⟨j.na, he, h⟩⟩

theorem view_bound (h : Justified J U) (hb : (J x).bounded) : U.ts x ≤ (J x).na := by
  by_cases he : U.ts x = 0
  · omega
  · obtain ⟨p, W, hw, _⟩ := h x he
    exact hb _ (by rw [hw]; exact Option.some_ne_none _)

theorem not_dead (h : j.live) : ¬ j.dead := by
  rintro ⟨W, he⟩
  obtain ⟨v, Z, hv⟩ := h
  cases hv.symm.trans he

theorem tip_ne (h : j.live) : j.tip ≠ none := by
  obtain ⟨_, _, he⟩ := h
  rw [he]
  exact Option.some_ne_none _

theorem extends_refl (J : Archive A) : Extends J J :=
  ⟨fun _ _ _ => rfl, fun _ h => h⟩

theorem extends_trans {L : Archive A} (h : Extends J K) (k : Extends K L) : Extends J L :=
  ⟨fun x t ht => (k.keeps x t (by rwa [h.keeps x t ht])).trans (h.keeps x t ht),
    fun x hd => k.retired x (h.retired x hd)⟩

theorem justified_mono (h : Extends J K) (hv : Justified J U) : Justified K U := by
  intro x hx
  obtain ⟨p, W, he, hw⟩ := hv x hx
  exact ⟨p, W, (h.keeps x _ (by rw [he]; exact Option.some_ne_none _)).trans he, hw⟩

theorem views_mono (h : Extends J K) (hv : Views J U V) : Views K U V :=
  ⟨justified_mono h hv.justified, fun x hn => hv.clock x fun hx => hn (h.retired x hx)⟩

theorem cell_mono (h : Extends J K) {c : Option (Excl (RAV.Hist A))}
    (hc : CellMatch J j c) : CellMatch K j c := by
  cases hc with
  | vacant he hm => exact .vacant he hm
  | retired hd hm => exact .retired hd hm
  | current ht hn he hv hm => exact .current ht hn he (views_mono h hv) hm

theorem stamp_le {n m : ℕ} : stamp n ≤ stamp m ↔ n ≤ m := by
  unfold stamp
  split <;> split <;> omega

theorem live_clock (hr : Views J U V) (hb : (J x).bounded) (hl : (J x).live)
    (ht : 0 < t) (hn : (J x).na = t + 1) :
    V.ts x ≤ t ∧ ((J x).na ≤ U.ts x ↔ t ≤ V.ts x) := by
  have hu := view_bound hr.justified hb
  have he := hr.clock x (not_dead hl)
  have hs : (J x).na = stamp t := by simp [stamp, hn, Nat.ne_of_gt ht]
  rw [he, hs, stamp_le] at hu
  exact ⟨hu, by rw [he, hs, stamp_le]⟩

variable [DecidableEq A]

theorem views_join (h : Views J U V) (k : Views J W Z) : Views J (U ⊔ W) (V ⊔ Z) := by
  constructor
  · intro x hx
    rcases le_total (U.ts x) (W.ts x) with hl | hl
    · have he : (U ⊔ W).ts x = W.ts x := max_eq_right hl
      rw [he] at hx ⊢
      obtain ⟨p, T, he', hT⟩ := k.justified x hx
      exact ⟨p, T, he', hT.trans (RA.View.le_sup_right _ _)⟩
    · have he : (U ⊔ W).ts x = U.ts x := max_eq_left hl
      rw [he] at hx ⊢
      obtain ⟨p, T, he', hT⟩ := h.justified x hx
      exact ⟨p, T, he', hT.trans (RA.View.le_sup_left _ _)⟩
  · intro x hx
    change max (U.ts x) (W.ts x) = stamp (max (V.ts x) (Z.ts x))
    rw [h.clock x hx, k.clock x hx]
    rcases le_total (V.ts x) (Z.ts x) with hl | hl
    · rw [max_eq_right hl, max_eq_right (stamp_le.mpr hl)]
    · rw [max_eq_left hl, max_eq_left (stamp_le.mpr hl)]

@[simp] theorem set_twice (U : RA.View A) (x : A) (a t : ℕ) :
    (U.set x a).set x t = U.set x t := by
  apply RA.View.ext_ts
  funext y
  by_cases h : y = x <;> simp [RA.View.set_ts, h]

variable {p : Payload A}

@[simp] theorem push_at (J : Archive A) (U : RA.View A) (x : A) (t : ℕ) (p : Payload A) :
    push J U x t p x = ⟨(J x).msgs.add t (p, U.set x t), t⟩ :=
  Function.update_self ..

theorem push_other (J : Archive A) (U : RA.View A) {x y : A} (h : y ≠ x) (t : ℕ) (p : Payload A) :
    push J U x t p y = J y := Function.update_of_ne h ..

theorem push_bound (hw : (J x).writes s t) : (push J U x t p x).bounded := by
  rw [push_at]
  intro u hu
  by_cases he : u = t
  · exact he.le
  · simp only [RA.Hist.add_msg_ne _ _ he] at hu
    exact (hw.2.2 u hu).le

theorem push_grows (hw : (J x).writes s t) (hd : ¬(J x).dead) :
    Extends J (push J U x t p) := by
  constructor
  · intro y r hr
    by_cases he : y = x
    · subst y
      rw [push_at]
      exact RA.Hist.add_msg_ne _ _ (hw.2.2 r hr).ne
    · rw [push_other _ _ he]
  · intro y hy
    by_cases he : y = x
    · exact (hd (he ▸ hy)).elim
    · rwa [push_other _ _ he]

theorem justified_set (h : Justified K U) (hl : U.ts x ≤ t)
    (he : (K x).msgs.msg t = some (p, U.set x t)) : Justified K (U.set x t) := by
  intro y hy
  by_cases hh : y = x
  · subst y
    rw [RA.View.set_ts_self]
    exact ⟨p, _, he, le_rfl⟩
  · rw [RA.View.set_ts_ne _ _ hh] at hy ⊢
    obtain ⟨q, W, hq, hw⟩ := h y hy
    exact ⟨q, W, hq, hw.trans (RA.View.le_set hl)⟩

theorem alloc_times (hx : J x = .empty) :
    ((J x).writes (U.ts x) a ∧ (push J U x a .allocated x).writes ((U.set x a).ts x) t) ↔
      0 < a ∧ a < t := by
  have first : (J x).writes (U.ts x) a ↔ 0 < a := by simp [Log.writes, hx, Log.empty, RA.Hist.empty]
  constructor
  · rintro ⟨h, k⟩
    exact ⟨h.1, k.2.2 a (by simp)⟩
  · rintro ⟨ha, ht⟩
    have h := first.mpr ha
    refine ⟨h, (writes_iff (push_bound h) (by simp [Log.tip])).mpr ?_⟩
    simp [ht]

theorem init_grows (hx : J x = .empty) (ha : 0 < a) (ht : a < t) :
    Extends J (initAt J U x a t v) := by
  obtain ⟨hw, hk⟩ := (alloc_times (U := U) hx).mpr ⟨ha, ht⟩
  exact extends_trans (push_grows hw (by simp [Log.dead, Log.tip, hx, Log.empty, RA.Hist.empty]))
    (push_grows hk (by simp [Log.dead, Log.tip]))

end SSA.RAF.Proofs
