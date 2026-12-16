module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.History

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V] {C : Clock A}
  {x τ : A} {U U' M M' : View A} {H K : Hist A V} {w u w' : Store A V}

theorem cells_shape {a b : Option (Cell A V)} (p : Cells C x a b) :
    (a = none ↔ b = none) ∧
    ((∃ U, a = some (.view U)) ↔ ∃ U, b = some (.view U)) ∧
    ((∃ H, a = some (.hist H)) ↔ ∃ H, b = some (.hist H)) := by
  cases p <;> simp

theorem tracks_absent (e : Tracks C w u) (a : w.val x = none) : ∀ t, C.time x t = t := by
  have p := e x
  rw [(cells_shape p).1.mp a, a] at p
  cases p with | absent plain => exact plain

private theorem fixView {π : FinPerm A} (fix : ∀ a ∈ supp w, π a = a)
    {c : Cell A V} (key : w.val x = some c) (v : c.HasView U) (b : Behind C U U') :
    π • U' = U' := by
  apply View.smul_eq_self _ fix
  intro a nz
  apply supp_hasView key v
  apply View.ts_ne_zero_mem_supp
  intro z
  have le := (b a).1
  rw [z, C.zero] at le
  exact nz (Nat.eq_zero_of_le_zero le)

private theorem payload {v : V} {t : ℕ} (key : w.val x = some (.hist H))
    (msg : H.msg t = some (v, U)) : supp (𝔸 := A) v ⊆ supp w := by
  refine supp_subset fun π fix => ?_
  have fixH := Cell.hist_fix (Store.smul_val_fix (fun a ha => fix a ha) key)
  exact congrArg Prod.fst (Hist.smul_msg_fix fixH msg)

/-- No bound name fresh for the implementation can be hidden in an extra message. -/
theorem tracks_support (e : Tracks C w u) : supp (𝔸 := A) u ⊆ supp w := by
  refine supp_subset fun π f => ?_
  have fix : ∀ a ∈ supp w, π a = a := fun a ha => f a ha
  apply Store.ext_val
  funext a
  rw [Store.smul_val]
  by_cases ha : a ∈ supp w
  · rw [inv_fix (fix a ha)]
    have p := e a
    generalize key : w.val a = c at p
    generalize u.val a = d at *
    cases p with
    | absent => rfl
    | view _ b => exact congrArg (fun X => some (.view X : Cell A V)) (fixView fix key rfl b)
    | @hist H K h =>
      suffices hK : π • K = K from congrArg (fun X => some (.hist X : Cell A V)) hK
      apply Hist.ext_msg
      funext s
      rw [Hist.smul_msg]
      cases out : K.msg s with
      | none => rfl
      | some m =>
        obtain ⟨v, U'⟩ := m
        obtain ⟨t, z, U, msg, sub, b⟩ := h.cover out
        have hv : π • v = v := smul_eq_of_fixes_supp fun y hy =>
          fix y (Finset.insert_subset ha (payload key msg) (sub hy))
        have hu := fixView fix key ⟨t, z, msg⟩ b
        exact congrArg some (Prod.ext hv hu)
  · have fresh : ∀ y ∉ supp w, u.val y = none :=
      fun y hy => (cells_shape (e y)).1.mp (Store.val_eq_none hy)
    rw [fresh a ha, fresh _ (inv_not_mem fix ha)]
    rfl

private theorem wf_read_shape (hw : WF w) :
    (∃ U H t m, w.val τ = some (.view U) ∧ w.val x = some (.hist H) ∧
      U.ts x ≤ t ∧ H.msg t = some m) ↔
    (∃ U, w.val τ = some (.view U)) ∧ (∃ H, w.val x = some (.hist H)) := by
  constructor
  · rintro ⟨U, H, _, _, a, b, _⟩
    exact ⟨⟨U, a⟩, ⟨H, b⟩⟩
  · rintro ⟨⟨U, a⟩, ⟨H, b⟩⟩
    exact read_ne_none_iff.mp (read_ne_none_of_wf hw a b)

/-- Enabledness depends only on cell kinds in the well-formed machine. -/
theorem tracks_enabled {w u : WStore A V} (e : Tracks C w.val u.val) (a : (raSig A V).Act) :
    (raW A V).step a w ≠ none ↔ (raW A V).step a u ≠ none := by
  have view := fun x => (cells_shape (e x)).2.1
  have hist := fun x => (cells_shape (e x)).2.2
  change ((raMachine A V).sub _).step a w ≠ none ↔ ((raMachine A V).sub _).step a u ≠ none
  rw [sub_step_ne_none, sub_step_ne_none]
  obtain ⟨k, arg⟩ := a
  cases k with
  | read =>
    obtain ⟨τ, x⟩ := arg
    rw [read_ne_none_iff, read_ne_none_iff, wf_read_shape w.property, wf_read_shape u.property,
      view τ, hist x]
  | cas =>
    obtain ⟨τ, x, v, v'⟩ := arg
    rw [cas_ne_none_iff, cas_ne_none_iff, wf_read_shape w.property, wf_read_shape u.property,
      view τ, hist x]
  | write =>
    obtain ⟨τ, x, v⟩ := arg
    rw [write_ne_none_iff, write_ne_none_iff]
    simp only [exists_and_left, exists_and_right, view τ, hist x]
  | join =>
    obtain ⟨τ, x⟩ := arg
    rw [join_ne_none_iff, join_ne_none_iff]
    simp only [exists_and_left, exists_and_right, view τ, view x]
  | fork => rw [fork_ne_none_iff, fork_ne_none_iff, view arg]
  | alloc =>
    obtain ⟨τ, v⟩ := arg
    rw [alloc_ne_none_iff, alloc_ne_none_iff, view τ]
  | ch => exact iff_of_true (by intro e; cases e) (by intro e; cases e)

end Silmaril.Proofs.SSA.RAMovingFrame
