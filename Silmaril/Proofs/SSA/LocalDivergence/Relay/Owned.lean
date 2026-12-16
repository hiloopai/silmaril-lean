module

public import Silmaril.SSA.LocalDivergence.Relay.Owned.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Thms

/-! Worker resources and lock actions in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs.Owned
open Pool SepAlg
open scoped ProdAlg

variable {T T' : Tbl ℤ World Formula} {p p' r : PartR} {ℓ : ℤ}

section Lock
variable {q p₀ p₁ : PartR} {c : LCell Formula}

theorem acquire_split (h : TAct sem T p (.acquire ℓ r) T' p')
    (hj : Join p₀ (cell World ℓ c) p) :
    T.lk.val ℓ = some (c.fml, .free r) ∧ T' = T.lkIns ℓ (c.fml, .held) ∧
      ∃ p₁, Join p₀ (cell World ℓ (c.setHeld true)) p₁ ∧ Join p₁ r p' := by
  obtain ⟨d, e, z, hd, he, hl, he', hr, ht⟩ := h.acquire_inv
  obtain ⟨cp, hv, _⟩ := cell_sub (Sub.of_join_right hj)
  have hcd := (join_cell_fml he hv).symm.trans (join_cell_fml hj hv)
  rw [hcd] at hl ht
  have hp := cell_plain_of_set he he' hv hd
  have hc : c.held = false := by
    have hh := (cell_sub_fml (Sub.of_join_right hj) hv).2
    cases hb : c.held
    · rfl
    · simp [hp, hb] at hh
  have heq := join_func (cell_flip_part he hv (hd.trans hp.symm) true) he'
  exact ⟨hl, ht, z, heq ▸ cell_flip_part hj hv (hc.trans hp.symm) true, hr⟩

theorem release_split (h : TAct sem T p (.release ℓ r) T' p') (hc : c.held = true)
    (hj : Join p₀ (cell World ℓ c) p) (hr : q ∈ sem c.fml) (hk : Join q p₁ p₀) :
    r = q ∧ T.lk.val ℓ = some (c.fml, .held) ∧ T' = T.lkIns ℓ (c.fml, .free q) ∧
      Join p₁ (cell World ℓ (c.setHeld false)) p' := by
  obtain ⟨d, e, f, hd, he, hl, hs, hf, hf', ht⟩ := h.release_inv
  obtain ⟨cp, hv, _⟩ := cell_sub (Sub.of_join_right hj)
  rw [(join_cell_fml he hv).symm.trans (join_cell_fml hj hv)] at hl ht hs
  obtain ⟨u, hu, hu'⟩ := join_assoc hf he
  obtain ⟨v, hv, hv'⟩ := join_assoc hk hj
  have hrq := precise c.fml p r q hs hr (Sub.of_join_left hu') (Sub.of_join_left hv')
  subst r
  have huv := join_cancel (join_comm hu') (join_comm hv')
  subst u
  obtain ⟨cv, hvv, _⟩ := cell_sub (Sub.of_join_right hv)
  have hh := (cell_sub_fml (Sub.of_join_right hv) hvv).2 hc
  have heq := join_func (cell_flip_part hu hvv (hd.trans hh.symm) false) hf'
  exact ⟨rfl, hl, ht, heq ▸ cell_flip_part hv hvv (hc.trans hh.symm) false⟩

end Lock

variable {w : Worker} {i j n : ℕ} {b : Bool} {a : ℤ} {task : Task} {m : Msg} {k : Phase}

private theorem exchange {x y z xy : PartR} (h : Join x y xy) (h' : Join xy z p) :
    ∃ xz, Join x z xz ∧ Join xz y p := by
  obtain ⟨xz, hj, hj'⟩ := join_assoc (join_comm h) h'
  exact ⟨xz, hj, join_comm hj'⟩

private theorem base_seal (h : w.base i j b p) : Sub (sealPart w.id w.credit j) p := by
  obtain ⟨_, hs, hj⟩ := h
  exact hs.trans (Sub.of_join_left hj)

private theorem preparing_seal (h : w.preparing i j p) : Sub (sealPart w.id w.credit j) p := by
  obtain ⟨_, _, hs, hj⟩ := h
  exact (base_seal hs).trans (Sub.of_join_left hj)

theorem full (h : Owned w i k p) (hk : ∀ a n task ℓ, k ≠ .collect a n task ℓ) :
    Sub (sealPart w.id w.credit 0) p := by
  cases k with
  | take => exact base_seal h
  | look =>
    obtain ⟨_, _, hs, hj⟩ := h
    exact (base_seal hs).trans (Sub.of_join_left hj)
  | make => exact preparing_seal h.2
  | collect => exact (hk _ _ _ _ rfl).elim
  | write =>
    obtain ⟨_, hs, hj⟩ := h
    exact (preparing_seal hs).trans (Sub.of_join_left hj)
  | give =>
    obtain ⟨_, hs, hj⟩ := h
    exact (base_seal hs).trans (Sub.of_join_left hj)
  | blocked => exact h

theorem half (h : Owned w i k p) : Sub (sealPart w.id w.credit 1) p := by
  by_cases hc : ∃ a n task ℓ, k = .collect a n task ℓ
  · obtain ⟨a, n, task, ℓ, rfl⟩ := hc
    obtain ⟨_, hs, hj⟩ := h
    exact (preparing_seal hs).trans (Sub.of_join_left hj)
  · exact (Sub.of_join_left (join_seal w.id w.credit 0)).trans
      (full h (fun a n task ℓ e => hc ⟨a, n, task, ℓ, e⟩))

theorem take_split (h : Owned w i (.take task) p) :
    ∃ p₀, Join p₀ (handling wire i false) p ∧
      ∀ r ∈ sem .channel, ∀ p₁ p', Join p₀ (handling wire i true) p₁ → Join p₁ r p' →
        Owned w i (.look task) p' := by
  obtain ⟨p₀, hs, hj⟩ := h
  refine ⟨p₀, hj, ?_⟩
  rintro _ ⟨m, rfl⟩ p₁ p' h₁ h'
  exact ⟨m, p₁, ⟨p₀, hs, h₁⟩, h'⟩

private theorem issue_owned (h : w.preparing i 0 p) : Owned w i (issue w a n task) p := by
  unfold issue
  split_ifs with hp
  · refine ⟨?_, h⟩
    cases hc : w.credit <;> simpa [hc, permits] using hp
  · exact preparing_seal h

private theorem respond_owned (h : w.preparing i 0 p) : Owned w i (respond w task m) p := by
  unfold respond
  split
  · exact issue_owned h
  · exact ⟨p, h, join_emp _⟩
  · exact issue_owned h
  · exact ⟨p, h, join_emp _⟩
  · split
    · exact issue_owned h
    · exact preparing_seal h
  · exact preparing_seal h

theorem look_read (h : Owned w i (.look task) p) :
    ∃ m, p.1 = some ⟨m⟩ ∧ Sub (payload m) p ∧ Owned w i (respond w task m) p := by
  obtain ⟨m, q, ⟨s, hs, hw⟩, hj⟩ := h
  have hm := Sub.of_join_right hj
  refine ⟨m, payload_sub hm, hm, respond_owned ?_⟩
  -- Keep the previous attachment in the frame when the register is overwritten.
  obtain ⟨q', hq', hp⟩ := join_assoc' hj (join_comm (join_payload m))
  obtain ⟨s', hs', hw'⟩ := exchange hw hq'
  exact ⟨m, q', ⟨s', hs.trans (Sub.of_join_left hs'), hw'⟩, hp⟩

theorem make_split (h : Owned w i (.make a n task) p) :
    sealPart w.id w.credit 1 ∈ sem (.sign w.id a n) ∧
      ∃ p₀, Join (sealPart w.id w.credit 1) p₀ p ∧
        ∀ ℓ p', Join p₀ (cell World ℓ (LCell.full false (.sign w.id a n))) p' →
          Owned w i (.collect a n task ℓ) p' := by
  obtain ⟨ha, m, q, ⟨s, ⟨f, hs⟩, hw⟩, hm⟩ := h
  obtain ⟨s', hs', hj⟩ := join_assoc' hs (join_seal w.id w.credit 0)
  obtain ⟨q', hw', hj'⟩ := exchange hj hw
  obtain ⟨p₀, hm', hp⟩ := exchange hj' hm
  have h₀ : w.preparing i 1 p₀ := ⟨m, q', ⟨s', ⟨f, hs'⟩, hw'⟩, hm'⟩
  exact ⟨⟨w.credit, ha, rfl⟩, p₀, join_comm hp, fun _ _ hl => ⟨p₀, h₀, hl⟩⟩

private theorem restore_seal (h : w.preparing i 1 p) (hj : Join p (sealPart w.id w.credit 1) p') :
    w.preparing i 0 p' := by
  obtain ⟨m, q, ⟨s, ⟨f, hs⟩, hw⟩, hm⟩ := h
  obtain ⟨q', hj', hm'⟩ := exchange hm hj
  obtain ⟨s', hj'', hw'⟩ := exchange hw hj'
  obtain ⟨whole, hh, hs'⟩ := join_assoc hs hj''
  have he := join_func hh (join_seal w.id w.credit 0)
  subst whole
  exact ⟨m, q', ⟨s', ⟨f, hs'⟩, hw'⟩, hm'⟩

theorem collect_split (h : Owned w i (.collect a n task ℓ) p) :
    ∃ p₀, Join p₀ (cell World ℓ (LCell.full false (.sign w.id a n))) p ∧
      ∀ r ∈ sem (.sign w.id a n), ∀ p₁ p', Join p₀ (badge ℓ w.id a n) p₁ → Join p₁ r p' →
        r = sealPart w.id w.credit 1 ∧ Owned w i (.write (.proof ℓ w.id a n) task) p' := by
  obtain ⟨p₀, h₀, hj⟩ := h
  refine ⟨p₀, hj, ?_⟩
  rintro r ⟨c, _, rfl⟩ p₁ p' hb hr
  obtain ⟨q, hq, hq'⟩ := exchange hb hr
  have he := seal_agree ((preparing_seal h₀).trans (Sub.of_join_left hq)) (Sub.of_join_right hq)
  subst c
  exact ⟨rfl, q, restore_seal h₀ hq, hq'⟩

theorem write_update (h : Owned w i (.write m task) p) :
    p.1 ≠ none ∧ Owned w i (.give m task) (some ⟨m⟩, p.2) := by
  obtain ⟨q, ⟨old, s, hs, hj⟩, ha⟩ := h
  obtain ⟨he, hq⟩ := join_register.mp (join_comm hj.1)
  have hp : p.1 = some ⟨old⟩ := (join_register.mp (hq ▸ ha.1)).2
  have ht : q.2 = s.2 := join_func hj.2 (join_emp _)
  refine ⟨by simp [hp], s, hs, ?_, ?_⟩
  · exact join_comm (join_register.mpr ⟨he, rfl⟩)
  · exact ht ▸ ha.2

theorem give_split (h : Owned w i (.give m task) p) :
    ∃ p₀ p₁, Join p₀ (handling wire i true) p ∧ Join (payload m) p₁ p₀ ∧
      ∀ p', Join p₁ (handling wire i false) p' → Owned w i (.take task) p' := by
  obtain ⟨q, ⟨p₁, hs, hj⟩, hm⟩ := h
  obtain ⟨p₀, hr, hj'⟩ := exchange hj hm
  exact ⟨p₀, p₁, hj', join_comm hr, fun _ h' => ⟨p₁, hs, h'⟩⟩

theorem take_act (h : Owned w i (.take task) p) (hg : T.Good sem)
    (hs : TAct sem T p (.acquire wire r) T' p') :
    T.lk.val wire = some (.channel, .free r) ∧ T' = T.lkIns wire (.channel, .held) ∧
      Sub r p' ∧ Owned w i (.look task) p' := by
  obtain ⟨p₀, hj, hk⟩ := take_split h
  obtain ⟨hl, ht, p₁, h₁, h'⟩ := acquire_split hs hj
  exact ⟨hl, ht, Sub.of_join_right h', hk r (hg.free _ _ _ hl) p₁ p' h₁ h'⟩

theorem make_act (h : Owned w i (.make a n task) p)
    (hs : TAct sem T p (.newlock ℓ (.sign w.id a n) r) T' p') :
    r = sealPart w.id w.credit 1 ∧ Owned w i (.collect a n task ℓ) p' := by
  obtain ⟨hr, p₀, hj, hk⟩ := make_split h
  obtain ⟨q, hp, _, hr', hj', h', _⟩ := hs.newlock_inv
  have he := hp p _ _ hr' hr (Sub.of_join_left hj') (Sub.of_join_left hj)
  subst r
  have hq := join_cancel (join_comm hj') (join_comm hj)
  subst q
  exact ⟨rfl, hk ℓ p' h'⟩

theorem collect_act (h : Owned w i (.collect a n task ℓ) p) (hg : T.Good sem)
    (hs : TAct sem T p (.acquire ℓ r) T' p') :
    T.lk.val ℓ = some (.sign w.id a n, .free r) ∧ T' = T.lkIns ℓ (.sign w.id a n, .held) ∧
      r = sealPart w.id w.credit 1 ∧ Owned w i (.write (.proof ℓ w.id a n) task) p' := by
  obtain ⟨p₀, hj, hk⟩ := collect_split h
  obtain ⟨hl, ht, p₁, h₁, h'⟩ := acquire_split hs hj
  exact ⟨hl, ht, hk r (hg.free _ _ _ hl) p₁ p' h₁ h'⟩

theorem give_act (h : Owned w i (.give m task) p)
    (hs : TAct sem T p (.release wire r) T' p') :
    r = payload m ∧ T.lk.val wire = some (.channel, .held) ∧
      T' = T.lkIns wire (.channel, .free (payload m)) ∧ Owned w i (.take task) p' := by
  obtain ⟨p₀, p₁, hj, hr, hk⟩ := give_split h
  obtain ⟨he, hl, ht, h'⟩ := release_split hs (c := fraction i true .channel) rfl hj ⟨m, rfl⟩ hr
  exact ⟨he, hl, ht, hk p' h'⟩

end SSA.LocalDivergence.Relay.Proofs.Owned
