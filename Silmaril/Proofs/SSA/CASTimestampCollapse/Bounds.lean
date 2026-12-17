module

public import Silmaril.SSA.CASTimestampCollapse.Initialization.Defs

/-! Tracking old and new publications through physical RA instructions. -/

public section
namespace SSA.CASTimestampCollapse.Proofs

open Nom RAV
variable {A : Type} {m : Mem A} {v : Views A} {V : RA.View A} {l : A} {t : ℕ}

private theorem raise {s : ℕ} (b : Bounded v m l s) (h : s ≤ t) : Bounded v m l t :=
  ⟨fun i => (b.thread i).trans h, fun a => (b.lock a).trans h,
   fun a j e r f g => (b.message a j e r f g).trans h⟩

/-- The pool still has its old views. The acting thread will install V next. -/
@[expose] def Pending (v : Views A) (m : Mem A) (V : RA.View A) : Prop :=
  ∀ l h, m.val l = some ⟨h⟩ → Bounded v m l h.lastTs ∧ V.ts l ≤ h.lastTs

variable [DecidableEq A] {j : Hist A} {a : A} {x : Val A}

theorem acquire (p : Pending v m V) (e : m.val a = some ⟨j⟩) {f : Val A × RA.View A}
    (hr : j.msg t = some f) : Pending v m (V ⊔ f.2) := by
  intro l h eq
  obtain ⟨b, u⟩ := p l h eq
  exact ⟨b, max_le u (b.message a j e t f hr)⟩

theorem remove (p : Pending v m V) (a : A) : Pending v (FMap.erase m a) V := by
  have old : ∀ l h, (FMap.erase m a).val l = some ⟨h⟩ → m.val l = some ⟨h⟩ := by
    intro l h eq
    by_cases e : l = a
    · subst l
      simp at eq
    · rwa [FMap.val_erase_of_ne _ e] at eq
  intro l h eq
  obtain ⟨b, u⟩ := p l h (old l h eq)
  exact ⟨⟨b.thread, b.lock, fun k j e => b.message k j (old k j e)⟩, u⟩

private theorem publish (p : Pending v m V) (b : Bounded v m a t) (last : j.lastTs = t)
    (entry : ∀ s f, j.msg s = some f → f.2 = V.set a t ∨
      ∃ h, m.val a = some ⟨h⟩ ∧ h.msg s = some f) :
    Pending v (m.insert a ⟨j⟩) (V.set a t) := by
  intro l h eq
  have prior : Bounded v m l h.lastTs ∧ (V.set a t).ts l ≤ h.lastTs := by
    by_cases e : l = a
    · subst l
      rw [FMap.val_insert_self] at eq
      cases Option.some.inj eq
      rw [last, RA.View.set_ts_self]
      exact ⟨b, le_rfl⟩
    · rw [FMap.val_insert_of_ne _ e] at eq
      rw [RA.View.set_ts_ne _ _ e]
      exact p _ _ eq
  obtain ⟨z, u⟩ := prior
  refine ⟨⟨z.thread, z.lock, ?_⟩, u⟩
  intro k g e s f hr
  by_cases ne : k = a
  · subst k
    rw [FMap.val_insert_self] at e
    cases Option.some.inj e
    rcases entry s f hr with fresh | ⟨h', old, msg⟩
    · rw [fresh]; exact u
    · exact z.message a h' old s f msg
  · rw [FMap.val_insert_of_ne _ ne] at e
    exact z.message k g e s f hr

private theorem replace (p : Pending v m V) (b : Bounded v m a t) (ht : 0 < t) :
    Pending v (wr m a t ht x V) (V.set a t) := by
  apply publish p b (Hist.lastTs_one ..)
  intro s f hr
  rw [Hist.one_msg] at hr
  split at hr
  · exact .inl (congrArg Prod.snd (Option.some.inj hr).symm)
  · cases hr

theorem overwrite (p : Pending v m V) (e : m.val a = some ⟨j⟩) (ht : 0 < t)
    (later : j.lastTs < t) : Pending v (wr m a t ht x V) (V.set a t) :=
  replace p (raise (p _ _ e).1 later.le) ht

theorem append (p : Pending v m V) (e : m.val a = some ⟨j⟩) :
    let W := Atomic.casVw a V j.last j.lastTs
    Pending v (m.insert a ⟨j.add (j.lastTs + 1) (Nat.succ_pos _) (x, W)⟩) W := by
  have q := acquire p e j.msg_lastTs
  have later := Nat.lt_succ_self j.lastTs
  have eq : Atomic.casVw a V j.last j.lastTs = (V ⊔ j.last.2).set a (j.lastTs + 1) :=
    RA.View.sup_pt_eq_set ((q _ _ e).2.trans later.le)
  dsimp only
  rw [eq]
  apply publish q (raise (q _ _ e).1 later.le) (Hist.lastTs_add _ _ later)
  intro s f hr
  rw [Hist.add_msg] at hr
  split at hr
  · exact .inl (congrArg Prod.snd (Option.some.inj hr).symm)
  · exact .inr ⟨j, e, hr⟩

variable [Infinite A]

theorem allocate (p : Pending v m V) (hv : a ∉ supp v) (hm : a ∉ supp m) (ht : 0 < t) :
    Pending v (wr m a t ht x V) (V.set a t) := by
  apply replace p _ ht
  constructor
  · intro i
    rw [RA.View.ts_eq_zero (fun ha => hv (v.supp_view_subset i ha))]
    exact Nat.zero_le _
  · intro k
    rw [RA.View.ts_eq_zero (fun ha => hv (v.supp_lock_subset k ha))]
    exact Nat.zero_le _
  · intro k h e s f hr
    have sub : supp (𝔸 := A) f.2 ⊆ supp f := by rw [supp_prod]; exact Finset.subset_union_right
    have incl := sub.trans ((Hist.supp_msg_subset hr).trans (supp_hist_subset e))
    rw [RA.View.ts_eq_zero (fun ha => hm (incl ha))]
    exact Nat.zero_le _

end SSA.CASTimestampCollapse.Proofs
