module

public import Silmaril.SSA.SSAClosurePaths.Effects.Defs
public import Silmaril.Proofs.SSA.SSAClosurePaths.Plan

/-! Project away silent letters without changing the order of completed effects. -/

public section

namespace SSA.Closure.Paths.Proofs

open Source

variable {M : Schema} {I : Runtime M} {A B : Type} {R : M.T} {Γ : Ctx M.sig}

private def Logs (p : Plan I A) (l : List (Event I)) (a : A) :=
  ∃ w, p.Exec w a ∧ w.filterMap id = l

variable (l : List (Event I)) (p : Plan I A) (a : A)

private theorem logs_done (b : A) : Logs (.done a) l b ↔ l = [] ∧ b = a := by
  simp [Logs, Plan.done_iff, and_comm, eq_comm]

private theorem logs_tick : Logs p.tick l a ↔ Logs p l a := by
  simp [Logs, Plan.tick_iff]

private theorem logs_bind (f : A → Plan I B) (b : B) :
    Logs (p.bind f) l b ↔ ∃ a u v, Logs p u a ∧ Logs (f a) v b ∧ u ++ v = l := by
  constructor
  · rintro ⟨w, h, rfl⟩
    obtain ⟨z, u, v, hu, hv, rfl⟩ := Plan.bind_iff.mp h
    exact ⟨z, _, _, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, List.filterMap_append.symm⟩
  · rintro ⟨_, _, _, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ++ v, hu.bind hv, List.filterMap_append⟩

private theorem logs_arm : Logs (arm p) l a ↔ Logs p l a := by
  simp [arm, logs_tick, logs_bind, logs_done]

private theorem logs_select {X : Type} {x : X} {s : List X} (i : At s x) :
    Logs (select i p) l a ↔ Logs p l a := by
  induction i with
  | here => exact logs_arm _ _ _
  | there _ ih => exact (logs_arm _ _ _).trans ih

theorem body_logs (b : Body M R Γ) (γ : I.ctx Γ) (z : Outcome I R) :
    (∃ w, (body I b γ).Exec w z ∧ w.filterMap id = l) ↔ observed I b γ l z := by
  change Logs _ _ _ ↔ _
  induction b generalizing l with
  | ret _ | call _ _ => exact logs_done _ _ _
  | abort v => exact (I.model.interpP v.tm γ).elim
  | label _ _ _ i | let_ _ _ i | pop _ _ _ i | letpair _ _ i => exact i l _
  | case a _ _ i j =>
    rw [body, logs_arm, observed]
    cases I.model.interpP a.tm γ
    · exact i l _
    · exact j l _
  | eop f a b i =>
    rw [body, observed]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y, v, rfl, h⟩ := Plan.ask_iff.mp hw
      exact ⟨y, _, rfl, (i _ _).mp ⟨v, h, rfl⟩⟩
    · rintro ⟨y, _, rfl, h⟩
      obtain ⟨w, hw, rfl⟩ := (i _ _).mpr h
      exact ⟨_, .ask y hw, rfl⟩

private theorem logs_finish (t : Plan I (Outcome I R)) (y : Option (Call M I.ground)) :
    Logs (t.bind (finish I)) l (.inr y) ↔ ∃ c, y = some c ∧ Logs t l (.inr c) := by
  rw [logs_bind]
  constructor
  · rintro ⟨v | c, u, s, h, j, rfl⟩
    · simp [finish, logs_tick, logs_done] at j
    · obtain ⟨rfl, eq⟩ := (logs_done _ _ _).mp ((logs_tick _ _ _).mp j)
      exact ⟨c, Sum.inr.inj eq, by simpa using h⟩
  · rintro ⟨c, rfl, h⟩
    exact ⟨.inr c, l, [], h, ⟨_, .tick (.done _), rfl⟩, List.append_nil _⟩

theorem activation_logs (P : Program M Γ R) (γ : I.ctx Γ) (d : Call M I.ground) (z : Outcome I R) :
    (∃ w, (activate I P d).Exec w z ∧ w.filterMap id = l) ↔ observedAt I P γ (some d) l z := by
  cases d with
  | enter i e a => exact (logs_select l _ z i).trans (body_logs l _ _ z)

theorem step_logs (P : Program M Γ R) (γ : I.ctx Γ) (x y : Option (Call M I.ground)) :
    (∃ w, (machine I P γ).Step x w y ∧ w.filterMap id = l) ↔
      ∃ c, y = some c ∧ observedAt I P γ x l (.inr c) := by
  cases x with
  | none =>
    exact (logs_finish l _ y).trans
      (exists_congr fun c => and_congr_right fun _ => body_logs _ _ _ (.inr c))
  | some d =>
    exact (logs_finish l _ y).trans
      (exists_congr fun c => and_congr_right fun _ => activation_logs l P γ d (.inr c))

end SSA.Closure.Paths.Proofs
