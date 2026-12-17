module

public import Silmaril.Proofs.SSA.AcquireChoice.Replay
public import Silmaril.Proofs.SSA.AcquireChoice.Continuation

/-!
# Redirecting a wait to a live holder at the same level

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §10.2 X5(c)–(d),
revision `aa55df56b101537cecd84b3411535fad12ca07fb`. Independent Silmaril proof.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/acquire-choice.md`.
-/

@[expose] public section

namespace SSA.Pool.AcquireChoice.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

section Descent

open SC.Pool (Awaited)

variable {σ τ : Config} {k i t : ℕ} {D : Finset ℕ} {p g x y : Resource} {c : Code}

theorem gate_entry {σ : Config} (ft : FitsAt sem σ (start k i) y) :
    ∃ e, σ.lk.val k = some (gate i, e) := by
  obtain ⟨_, _, j⟩ := ft.prod.take Cfg.env_mem_slots
  have sub : Sub (cell World k (outer i false)) y := Sub.of_join_left j
  obtain ⟨d, ed, _⟩ := cell_sub sub
  have fd := (cell_sub_fml sub ed).1
  rw [ft.agree.cells] at ed
  rcases hk : σ.lk.val k with _ | ⟨U, e⟩ <;> rw [hk] at ed
  · cases ed
  have : U = gate i := (congrArg LCell.fml (Option.some.inj ed)).trans fd
  subst U
  exact ⟨e, rfl⟩

theorem held_awaited {R : Formula} (ok : Ready D τ) (ft : FitsAt sem τ g y) (hg : NoHeld g)
    (he : τ.lk.val k = some (R, .held)) : Awaited lvl τ (lvl R) := by
  have here : y.2.2.1.val k = some (LCell.full true R) := by rw [ft.agree.cells, he]; rfl
  obtain ⟨s, mem, d, ed, dt, df⟩ := ft.prod.held here rfl
  by_cases thread : ∃ a, s = Slot.thr a
  · obtain ⟨a, rfl⟩ := thread
    obtain ⟨⟨u, v⟩, hu⟩ := FMap.mem_dom_iff.mp (Cfg.thr_mem_slots.mp mem)
    rw [Cfg.part_thr_of hu] at ed
    exact .inr ⟨a, u, v, k, d, hu, ed, dt, congrArg lvl df⟩
  have nh := ok.cl.choose_spec.noHeld_slot hg s (fun a eq => thread ⟨a, eq⟩)
  rw [nh k d ed] at dt
  cases dt

/-- If a thread owns an inner share, the outer lock must be held. Neither admissible payload of a
free outer lock could coexist with that share in this world. -/
theorem inner_barrier (sync : Sync i σ τ) (ft : FitsAt sem τ (start k i) y)
    (ok : Ready D τ) (ht : τ.pool.val t = some (c, p)) {cl : LCell Formula} {u : Resource}
    (j : Join u (cell World i cl) p) : Awaited lvl τ (lvl cl.fml) := by
  obtain ⟨_, eq, _⟩ := lock_of_cell ft ht j
  have id : cl.fml = hi := congrArg Prod.fst (Option.some.inj (eq.symm.trans sync.dst))
  rw [id]
  obtain ⟨e, he⟩ := gate_entry ft
  cases e with
  | held => exact held_awaited (R := gate i) ok ft (noHeld_cell_iff.mpr rfl) he
  | free r =>
    obtain ⟨b, rfl⟩ := ft.good.free _ _ _ he
    have thread := Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)
    have lock := Cfg.lock_mem_slots.mpr (FMap.mem_dom_of_eq_some he)
    obtain ⟨_, _, _, j₁, _, j₂⟩ := BigJoin.take2 thread lock (by simp) ft.prod
    rw [Cfg.part_thr_of ht] at j₂
    rw [Cfg.part_lock_of he] at j₁
    obtain ⟨z, jz, _⟩ := join_assoc' j₂ j₁
    change Join p (parcel i b) z at jz
    obtain ⟨v, hv, _⟩ := join_assoc j jz
    have atKey := hv.2.2.1 i
    change OJoin ((FMap.single i cl).val i) ((FMap.single i (inner b)).val i) _ at atKey
    rw [FMap.val_single_self, FMap.val_single_self] at atKey
    obtain ⟨_, hc, _⟩ := OJoin.some_some_iff.mp atKey
    cases b
    · have bad : hi = lo := id.symm.trans hc.1
      cases bad
    · exact (LCell.not_cjoin_full hc).elim

/-- An inner wait is redirected to the outer holder at the same high level. All other waits
transfer directly. No assertion that the high pool is dead is needed. -/
theorem shadow_wait (sync : Sync i σ τ) (ft : FitsAt sem τ (start k i) y) (heap : x.1 = y.1)
    (ok : Ready D τ) (ht : τ.pool.val t = some (c, p))
    {Q Sp K m O} (hs : machine.SafeDTotRev True sem lvl Q Sp K c p m O) (w : Waits machine D σ x c) :
    ∃ n, Below n m O ∧ Awaited lvl τ n := by
  have ordinary (hw : Waits machine D τ y c) :=
    ok.cl.choose_spec.waits (noHeld_cell_iff.mpr rfl) ft ht hw hs.unfold
  cases w with
  | act eq hn ha => rw [heap] at hn ha; exact ordinary (.act eq hn ha)
  | join eq hr => exact ordinary (.join eq (sync.running hr))
  | @acquire l κ R eq hl =>
    by_cases same : l = i
    · subst l
      obtain ⟨cl, _, _, j, hb, _⟩ := hs.unfold.acquire i κ eq
      exact ⟨_, hb trivial, inner_barrier sync ft ok ht j⟩
    exact ordinary (.acquire eq (sync.taken same hl))

/-- Use the decreasing-level argument of Krishnaswami’s PoolTotClDead on the redirected
dependencies. No identification of the principal with a particular holder is needed. -/
theorem excludes_dead (sync : Sync i σ τ) (fit : FitsAt sem σ g x)
    (ft : FitsAt sem τ (start k i) y) (heap : x.1 = y.1)
    (ok : Ready D τ) (low : Ready D σ) (live : σ.pool.dom ≠ ∅) :
    ¬ (sys machine sem (Observer g)).Dead (D, σ, .unit) := by
  intro dead
  have wait (a : ℕ) (u : Code) (v : Resource) (ha : τ.pool.val a = some (u, v)) : Waits machine D σ x u := by
    obtain ⟨_, h⟩ := partner (sync.code a).symm ha
    exact waits_of_dead dead fit low.nofault h
  have descent : ∀ n, ¬ Awaited lvl τ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro (⟨a, u, v, R, ha, tok, rfl⟩ | ⟨a, u, v, _, cl, ha, hcl, held, rfl⟩)
      · obtain ⟨_, _, _, _, _, _, _, hp, _, hs⟩ := ok.live _ _ _ ha
        obtain ⟨l, hb, aw⟩ := shadow_wait sync ft heap ok ha hs (wait _ _ _ ha)
        rw [hp.level _ tok] at hb
        exact ih l (WithTop.coe_lt_coe.mp hb.1) aw
      · obtain ⟨_, _, _, _, _, _, _, _, inv, hs⟩ := ok.live _ _ _ ha
        obtain ⟨l, hb, aw⟩ := shadow_wait sync ft heap ok ha hs (wait _ _ _ ha)
        exact ih l (hb.2 _ (inv.mem hcl held)) aw
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr live
  obtain ⟨⟨u, v⟩, ht⟩ := FMap.mem_dom_iff.mp ht
  obtain ⟨_, ha⟩ := partner (sync.code t) ht
  obtain ⟨_, _, _, _, _, _, _, _, _, hs⟩ := ok.live _ _ _ ha
  obtain ⟨l, _, aw⟩ := shadow_wait sync ft heap ok ha hs (wait _ _ _ ha)
  exact descent l aw

end Descent

section Reach

variable {σ τ σ' : Config} {i k t : ℕ} {D D' B : Finset ℕ} {g h x y : Resource}

/-- Both pools remain totally safe. The high pool has the same live trees and supplies the held-
lock obligations used in the descent. -/
def Paired (g : Resource) (k i : ℕ) (D : Finset ℕ) (σ : Config) : Prop :=
  ∃ τ x y, FitsAt sem σ g x ∧ FitsAt sem τ (start k i) y ∧ x.1 = y.1 ∧ Sync i σ τ ∧
    Ready D σ ∧ Ready D τ ∧ Knows D τ (start k i)

theorem Paired.step (pa : Paired g k i D σ) (st : GStep machine sem g D σ B D' σ') :
    Paired g k i D' σ' := by
  obtain ⟨τ, x, y, fit, ft, heap, sync, low, ok, kn⟩ := pa
  cases st with
  | @mk _ t B N z hf s fresh =>
    obtain rfl := hf.prod.func fit.prod
    have hd := fresh.mono_right Finset.subset_union_left
    obtain ⟨τ', a, b, ss, fa, fb, eq, ps⟩ := replay sync fit ft heap kn ok s hd
    refine ⟨τ', a, b, fa, fb, eq, ps, (low.step fit s hd).mono Finset.subset_union_left,
      (ok.step ft ss hd).mono Finset.subset_union_left, ?_⟩
    rw [heap] at fresh ⊢
    exact Known.step (E := Observer (start k i)) (M := machine) (sem := sem) Heap.w1
      (s := (D, τ, PUnit.unit)) (s' := (_, τ', PUnit.unit))
      kn (EStep.mk (part := (Observer (start k i)).part) (q := .unit) ft ss fresh)

theorem Paired.run (pa : Paired g k i D σ) (r : RunG machine sem g D σ B D' σ') :
    Paired g k i D' σ' := by
  induction r with
  | refl => exact pa
  | step s _ ih => exact ih (pa.step s)

theorem Paired.not_stuck (pa : Paired g k i D σ) : ¬ StuckAt machine sem (Observer g) D σ .unit .unit := by
  rintro ⟨D', σ', r, live, dead⟩
  obtain ⟨_, hr⟩ := reach_still_iff.mp r
  obtain ⟨_, _, _, f1, f2, eq, ps, low, ok, _⟩ := pa.run hr
  exact excludes_dead ps f1 f2 eq ok low live dead

theorem Ready.one {K : Finset ℕ} (sub : K ⊆ D) {w : Code} {T : Tbl ℕ World Formula} {m : WithTop ℕ}
    (total : safe True k i K w (start k i) m ∅) (jobs : ∀ a, T.th.val a = none)
    (good : T.Good sem) : Ready D (Cfg.one T t w (start k i) none) := by
  let u : Config := Cfg.one T t w (start k i) none
  have fx : Fixed (post k i) (fun _ _ => ∅) := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have inv : HeldInv lvl (start k i) ∅ := (noHeld_cell_iff.mpr rfl).heldInv
  have hp : SC.Pool.ThrPost sem lvl none (post k i) (fun _ _ => ∅) m :=
    ⟨fun _ _ _ h => ⟨h.1, rfl⟩, fun _ _ _ h => h.elim, fun _ e => nomatch e⟩
  have live : ∀ a c p, u.pool.val a = some (c, p) → Live D (u.tok.val a) c p := by
    intro a c p ha
    change (FMap.single t (w, start k i)).val a = _ at ha
    by_cases e : a = t
    · subst a
      rw [FMap.val_single_self] at ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha)
      exact ⟨_, _, _, _, _, sub, fx, hp, inv, total⟩
    rw [FMap.val_single_of_ne e] at ha; cases ha
  obtain ⟨β, hβ⟩ := SC.Pool.totCl_stage machine sem lvl Unit
  refine ⟨live, fun _ => β, ?_, ?_, ?_, ?_, ?_, noHeld_emp⟩
  · intro j v r hj
    obtain ⟨A, L, U, n, J, hu, fix, pr, iv, hs⟩ := live _ _ _ hj
    exact ⟨A, L, U, n, J, hu, hβ _ _ _ _ _ _ _ (fix.cl hs), iv, pr⟩
  · intro a R he; cases (jobs a).symm.trans he
  · exact fun a R r he => noHeld _ _ (good.free a R r he)
  · exact fun a R r he => noHeld _ _ (good.stopped a R r he)
  · intro a x r hr; cases hr

end Reach

end
end SSA.Pool.AcquireChoice.Proofs
