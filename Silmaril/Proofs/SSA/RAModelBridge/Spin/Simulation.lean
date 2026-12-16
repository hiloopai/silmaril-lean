module

public import Silmaril.Proofs.SSA.RAModelBridge.Spin.Words

public section

/-! Two-way simulation after erasing failed CAS probes. -/
namespace SSA.RAModelBridge.Spin.Proofs
open Nom
open scoped Pointwise
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c d : State A X} {a b : Config A X} {B : Finset A}
  {s s' : Scheduler A X} {m m' : Memory A} {ws ws' : FMap A (Word A)}

private def overlay (s : Scheduler A X) (ws : FMap A (Word A)) : Scheduler A X :=
  St.mk s.main s.thr (ws.mapVal Word.state)

private theorem keep (he : s.lk = ws.mapVal Word.state) : overlay s ws = s := by
  rw [overlay, ← he, St.eta]

private theorem insert_word (he : s.lk = ws.mapVal Word.state) (ℓ : A) (w : Word A) :
    overlay s (ws.insert ℓ w) = s.setLock ℓ w.state := by
  unfold overlay St.setLock
  rw [he]
  congr 1
  apply FMap.ext_val
  funext x
  by_cases e : x = ℓ <;> simp [e]

private theorem erase_word (he : s.lk = ws.mapVal Word.state) (ℓ : A) :
    overlay s (ws.erase ℓ) = s.dropLock ℓ := by
  unfold overlay St.dropLock
  rw [he]
  congr 1
  apply FMap.ext_val
  funext x
  by_cases e : x = ℓ <;> simp [e]

theorem decode_encode (a : Config A X) : (encode a).decode = a := by
  have he : a.pool.lk = (a.pool.lk.mapVal (Word.ofState (A := A))).mapVal Word.state := by
    apply FMap.ext_val
    funext x
    simp only [FMap.val_mapVal]
    cases a.pool.lk.val x with
    | none => rfl
    | some b => cases b <;> rfl
  exact congrArg (fun s => Config.mk s a.mem a.known) (keep he)

theorem word_iff {ℓ : A} {l : LockSt} (he : s.lk = ws.mapVal Word.state) :
    s.lk.val ℓ = some l ↔ ∃ w, ws.val ℓ = some w ∧ w.state = l := by
  rw [he, FMap.val_mapVal, Option.map_eq_some_iff]

private theorem turn_project (he : s.lk = ws.mapVal Word.state)
    (hs : Turn root ws s m B s' m' ws') : Move root s m B (overlay s' ws') m' := by
  cases hs with
  | base ht ha hd =>
    rw [keep (by rw [St.lk_setTree, he])]
    exact .base ht ha hd
  | fork ht hd hf =>
    rw [keep (by rw [St.lk_addThr, St.lk_setTree, he])]
    exact .fork ht hd hf
  | join ht h =>
    rw [keep (by rw [St.lk_dropThr, St.lk_setTree, he])]
    exact .join ht h
  | detach ht h =>
    rw [keep (by rw [St.lk_detach, St.lk_setTree, he])]
    exact .detach ht h
  | newlock ht hd hf =>
    rw [insert_word (by rw [St.lk_setTree, he])]
    exact .newlock ht hd hf
  | acquire ht hw hp =>
    obtain ⟨hs, hv, _⟩ := probe_true_iff.mp hp
    rw [lift_inj hv, insert_word (by rw [St.lk_setTree, he])]
    exact .acquire ht ((word_iff he).mpr ⟨_, hw, hs⟩)
  | release ht hw hp =>
    rw [insert_word (by rw [St.lk_setTree, he])]
    exact .release ht ((word_iff he).mpr ⟨_, hw, (put_iff.mp hp).1⟩)
  | destroy ht hw hf =>
    rw [erase_word (by rw [St.lk_setTree, he])]
    exact .destroy ht ((word_iff he).mpr ⟨_, hw, free_winner.mpr hf⟩)

private theorem turn_realize (he : s.lk = ws.mapVal Word.state)
    (hs : Move root s m B s' m') : ∃ u v, Turn root ws s m B u m' v ∧ overlay u v = s' := by
  cases hs with
  | base ht ha hd =>
    exact ⟨_, _, .base ht ha hd, keep (by rw [St.lk_setTree, he])⟩
  | fork ht hd hf =>
    exact ⟨_, _, .fork ht hd hf, keep (by rw [St.lk_addThr, St.lk_setTree, he])⟩
  | join ht h =>
    exact ⟨_, _, .join ht h, keep (by rw [St.lk_dropThr, St.lk_setTree, he])⟩
  | detach ht h =>
    exact ⟨_, _, .detach ht h, keep (by rw [St.lk_detach, St.lk_setTree, he])⟩
  | newlock ht hd hf =>
    exact ⟨_, _, .newlock ht hd hf, insert_word (by rw [St.lk_setTree, he]) _ _⟩
  | acquire ht hl =>
    obtain ⟨w, hw, hf⟩ := (word_iff he).mp hl
    refine ⟨_, _, .acquire ht hw (probe_true_iff.mpr ⟨hf, rfl, rfl⟩), ?_⟩
    exact insert_word (by rw [St.lk_setTree, he]) _ _
  | release ht hl =>
    obtain ⟨w, hw, hf⟩ := (word_iff he).mp hl
    refine ⟨_, _, .release (k := 0) ht hw (put_iff.mpr ⟨hf, 0, rfl, rfl⟩), ?_⟩
    exact insert_word (by rw [St.lk_setTree, he]) _ _
  | destroy ht hl =>
    obtain ⟨w, hw, hf⟩ := (word_iff he).mp hl
    exact ⟨_, _, .destroy ht hw (free_winner.mp hf), erase_word (by rw [St.lk_setTree, he]) _⟩

theorem advance_project (h : Advance root c B d) : RAModelBridge.Step root c.decode B d.decode := by
  obtain ⟨s, m, ws, ht, hd, rfl⟩ := h
  exact ⟨turn_project rfl ht, hd, rfl⟩

theorem advance_realize (h : RAModelBridge.Step root c.decode B b) :
    ∃ d, Advance root c B d ∧ d.decode = b := by
  obtain ⟨s, m, K⟩ := b
  obtain ⟨ht, hd, rfl⟩ := h
  obtain ⟨u, ws, hs, he⟩ := turn_realize (ws := c.words) rfl ht
  exact ⟨_, ⟨_, _, _, hs, hd, rfl⟩, congrArg (fun s => Config.mk s m (c.known ∪ B)) he⟩

theorem run_project (h : Run root c B d) : RAModelBridge.Run root c.decode B d.decode := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih =>
    rcases hs with ha | ⟨rfl, rfl, _⟩
    · exact .step (advance_project ha) ih
    · rwa [Finset.empty_union]

private theorem lift_run (h : RAModelBridge.Run root a B b) (he : c.decode = a) :
    ∃ d, Run root c B d ∧ d.decode = b := by
  induction h generalizing c with
  | refl => exact ⟨_, .refl _, he⟩
  | step hs _ ih =>
    obtain ⟨e, hstep, he⟩ := advance_realize (c := c) (he.symm ▸ hs)
    obtain ⟨d, hr, hd⟩ := ih he
    exact ⟨d, .step (.inl hstep) hr, hd⟩

theorem run_iff : (∃ d, Run root c B d ∧ d.decode = b) ↔ RAModelBridge.Run root c.decode B b :=
  ⟨fun ⟨_, hr, he⟩ => he ▸ run_project hr, fun h => lift_run h rfl⟩

theorem exits_iff {x : X} :
    (∃ d, Exits root c B x d ∧ d.decode = b) ↔ RAModelBridge.Exits root c.decode B x b := by
  constructor
  · rintro ⟨d, ⟨hr, he⟩, rfl⟩
    exact ⟨run_project hr, he⟩
  · rintro ⟨hr, he⟩
    obtain ⟨d, hrun, rfl⟩ := run_iff.mpr hr
    exact ⟨_, ⟨hrun, he⟩, rfl⟩

end
end SSA.RAModelBridge.Spin.Proofs
