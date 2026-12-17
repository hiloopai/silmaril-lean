module

public import Silmaril.SSA.PoolScripts.History.Defs
import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.Proofs.SSA.PoolScripts.Names

public section
namespace SSA.PoolScripts.Proofs

universe u
open Nom Pool PoolTraces.History
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  {w : Script A W F X} {D : Finset A} {allow : FinPerm A → Prop}
  {π ρ : FinPerm A} {n i : ℕ}

theorem cursor_agree (hv : Visible w D) (live : ∀ j < n, w.active j)
    (he : π • w.atPos D n = ρ • w.atPos D n) (le : i ≤ n) :
    π • w.atPos D i = ρ • w.atPos D i := by
  have frame : Supports (↑(w.seen D i) : Set A) (w.frame i) := by
    cases i with
    | zero => exact hv.initial
    | succ j => exact hv.part j (live j le)
  exact eq_on (supports_at frame) (fun a ha => agrees he a (seen_mono w D le ha))

theorem history_agree (hv : Visible w D) (live : ∀ j < n, w.active j)
    (he : π • w.atPos D n = ρ • w.atPos D n) :
    (w.history D allow n).map (Event.rename π) = (w.history D allow n).map (Event.rename ρ) := by
  apply List.map_congr_left
  intro e hm
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  have lt := List.mem_range.mp hi
  have src := cursor_agree hv live he lt.le
  have dst := cursor_agree hv live he (Nat.succ_le_of_lt lt)
  obtain ⟨made, lbl⟩ := event_agrees hv (live _ lt) dst
  simp only [Event.rename, Script.readEvent]
  erw [src, dst, made, lbl]
  rfl

omit [DecidableEq A] [Infinite A] in
theorem history_id {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] (l : List (Event E)) :
    l.map (Event.rename (1 : FinPerm A)) = l := by
  have eq : Event.rename (E := E) (1 : FinPerm A) = id := by
    funext e
    simp only [Event.rename, one_smul, map_id, id_eq]
  rw [eq, List.map_id]

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}

private theorem follow (hv : Visible w D) {l : List (Event (w.env D allow))}
    {a b : Whole S (w.env D allow)} (h : Along M sem (w.env D allow) l a b)
    (h₀ : a.2.2 = w.atPos D 0) :
    ∃ n π, b.2.2 = π • w.atPos D n ∧ (∀ j < n, w.active j) ∧
      l = (w.history D allow n).map (Event.rename π) := by
  induction h with
  | refl => exact ⟨0, 1, h₀.trans (one_smul _ _).symm, fun _ hj => (Nat.not_lt_zero _ hj).elim, rfl⟩
  | step _ hstep ih =>
    cases hstep
    exact ih h₀
  | move e _ hmove ih =>
    cases hmove with
    | mk hf read mv fit disj =>
      obtain ⟨rd, eq⟩ := read
      obtain ⟨src, made, label, mark, dst⟩ := e
      cases rd with
      | mk k ρ hk _ =>
        obtain ⟨m, π, he, on, hl⟩ := ih h₀
        have len : k = m := congrArg Cursor.pos he
        subst m
        refine ⟨k+1, ρ, rfl, fun j hj => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj)).elim
          (on j) (fun e => e.symm ▸ hk), ?_⟩
        rw [hl, history_agree hv on he.symm]
        simp only [Script.history, List.range_succ, List.map_append, List.map_cons, List.map_nil]
        rw [eq]
        rfl

theorem history_eq (hv : Visible w D) {l : List (Event (w.env D allow))}
    (h : Along M sem (w.env D allow) l (s.withEnv (w.atPos D 0)) (t.withEnv (π • w.atPos D n))) :
    (∀ j < n, w.active j) ∧ l = (w.history D allow n).map (Event.rename π) := by
  obtain ⟨m, ρ, he, on, hl⟩ := follow hv h rfl
  have len : n = m := congrArg Cursor.pos he
  subst m
  exact ⟨on, hl.trans (history_agree hv on he.symm)⟩

theorem reach_history_iff (hv : Visible w D) :
    (sys M sem (w.env D allow)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv (π • w.atPos D n)) ↔
      Along M sem (w.env D allow) ((w.history D allow n).map (Event.rename π))
        (s.withEnv (w.atPos D 0)) (t.withEnv (π • w.atPos D n)) := by
  rw [PoolTraces.History.reach_iff]
  constructor
  · rintro ⟨l, h⟩
    exact (history_eq hv h).2 ▸ h
  · exact fun h => ⟨_, h⟩

theorem reach_literal_iff (hv : Visible w D) :
    (sys M sem (w.env D allow)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv (w.atPos D n)) ↔
      Along M sem (w.env D allow) (w.history D allow n)
        (s.withEnv (w.atPos D 0)) (t.withEnv (w.atPos D n)) := by
  simpa only [one_smul, history_id] using
    (reach_history_iff (M := M) (sem := sem) (allow := allow) (s := s) (t := t) (n := n) (π := 1) hv)

end SSA.PoolScripts.Proofs
