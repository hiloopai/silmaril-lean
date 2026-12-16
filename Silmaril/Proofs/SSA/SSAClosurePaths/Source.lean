module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Plan
public import Silmaril.SSA.SSAClosurePaths.Source.Defs

/-! Erasing the schedule gives exactly the original CPS execution rules. -/

public section

namespace SSA.Closure.Paths.Proofs

open Source

variable {M : Schema} {I : Runtime M} {A B : Type}

private def can (p : Plan I A) (a : A) : Prop := ∃ w, p.Exec w a

private theorem can_done (a b : A) : can (Plan.done a : Plan I A) b ↔ b = a := by
  simp [can, Plan.done_iff]

private theorem can_tick (p : Plan I A) (a : A) : can p.tick a ↔ can p a := by
  simp [can, Plan.tick_iff]

private theorem can_ask (q : Query I) (k : Reply I q → Plan I A) (a : A) :
    can (.ask q k) a ↔ ∃ y, can (k y) a := by
  simp [can, Plan.ask_iff]

private theorem can_bind (p : Plan I A) (f : A → Plan I B) (b : B) :
    can (p.bind f) b ↔ ∃ a, can p a ∧ can (f a) b := by
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨a, u, v, hu, hv, _⟩ := Plan.bind_iff.mp h
    exact ⟨a, ⟨u, hu⟩, ⟨v, hv⟩⟩
  · rintro ⟨a, ⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨u ++ v, hu.bind hv⟩

private theorem can_arm (p : Plan I A) (a : A) : can (arm p) a ↔ can p a := by
  simp [arm, can_tick, can_bind, can_done]

private theorem can_select {X : Type} {x : X} {s : List X}
    (i : At s x) (p : Plan I A) (a : A) : can (select i p) a ↔ can p a := by
  induction i with
  | here => exact can_arm _ _
  | there _ ih => exact (can_arm _ _).trans ih

variable (I) {R : M.T} {Γ : Ctx M.sig}

theorem body_exec (b : Body M R Γ) (γ : I.ctx Γ) (v : Outcome I R) :
    (∃ w, (body I b γ).Exec w v) ↔ v ∈ b.eval I γ := by
  change can _ _ ↔ _
  induction b with
  | ret _ | call _ _ => exact can_done _ _
  | abort v => exact (I.model.interpP v.tm γ).elim
  | label _ _ _ i | let_ _ _ i | pop _ _ _ i | letpair _ _ i => exact i _
  | case a _ _ i j =>
    rw [body, can_arm, Body.eval]
    cases I.model.interpP a.tm γ
    · exact i _
    · exact j _
  | eop f a b i =>
    rw [body, can_ask, Body.eval]
    constructor
    · rintro ⟨⟨y, hy⟩, h⟩; exact ⟨y, hy, (i _).mp h⟩
    · rintro ⟨y, hy, h⟩; exact ⟨⟨y, hy⟩, (i _).mpr h⟩

variable (P : Program M Γ R) (γ : I.ctx Γ)

theorem activation_exec (c : Call M I.ground) (v : Outcome I R) :
    (∃ w, (activate I P c).Exec w v) ↔ v ∈ P.next I c := by
  cases c with
  | enter i e a => exact (can_select i _ v).trans (body_exec I _ _ v)

private theorem can_finish (p : Plan I (Outcome I R)) (y : Option (Call M I.ground)) :
    can (p.bind (finish I)) (.inr y) ↔ ∃ c, y = some c ∧ can p (.inr c) := by
  rw [can_bind]
  constructor
  · rintro ⟨z | c, h, j⟩
    · simp [finish, can_tick, can_done] at j
    · exact ⟨c, Sum.inr.inj ((can_done _ _).mp ((can_tick _ _).mp j)), h⟩
  · rintro ⟨c, rfl, h⟩
    exact ⟨.inr c, h, ⟨_, .tick (.done _)⟩⟩

theorem source_step (x y : Option (Call M I.ground)) :
    (∃ w, (machine I P γ).Step x w y) ↔
      ∃ c, y = some c ∧ Sum.inr c ∈ x.elim (P.main.eval I γ) (P.next I) := by
  cases x
  · exact (can_finish I _ y).trans
      (exists_congr fun c => and_congr_right fun _ => body_exec I _ _ (.inr c))
  · exact (can_finish I _ y).trans
      (exists_congr fun c => and_congr_right fun _ => activation_exec I _ _ (.inr c))

theorem source_forever : (machine I P γ).Forever none ↔ P.Infinite I γ := by
  unfold Machine.Forever Program.Infinite
  simp only [source_step]
  constructor
  · rintro ⟨x, e, h⟩
    choose c hc hnext using h
    exact ⟨c, by simpa [e] using hnext 0, fun n => by simpa [hc n] using hnext (n+1)⟩
  · rintro ⟨c, first, next⟩
    exact ⟨(fun | 0 => none | n+1 => some (c n)), rfl,
      fun | 0 => ⟨_, rfl, first⟩ | n+1 => ⟨_, rfl, next n⟩⟩

end SSA.Closure.Paths.Proofs
