module

public import Silmaril.SSA.LawsAudit.Labels.Defs

/-!
# When the label meet is a greatest lower bound

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md` §3.4.
See `NOTICES/KrishnaswamiSSA`. In the pinned order the grade test is
independent of the entry assertion.
-/

public section

namespace SSA.LawsAudit.Labels.Proofs

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {L M N : LTyR I Γ l}

private theorem grades {a b : Fx} (h : (a.both b).le a) (k : (a.both b).le b) : a = b := by
  cases a
  cases b
  simp only [Fx.le, Fx.both] at h k
  congr 1 <;> apply propext <;> tauto

private theorem necessary (h : SubD (L.meet M) L) (k : SubD (L.meet M) M) :
    SameGrades L M := by
  induction L with
  | top => cases M; trivial
  | arr A P a =>
    cases M
    cases h with
    | arr _ e =>
      cases k with
      | arr _ f => exact grades e f
  | prod _ _ left right =>
    cases M
    cases h with
    | prod hl hr =>
      cases k with
      | prod kl kr => exact ⟨left hl kl, right hr kr⟩

private theorem sufficient (e : SameGrades L M) : SubD N (L.meet M) ↔ SubD N L ∧ SubD N M := by
  induction L with
  | top => cases M; cases N; exact ⟨fun _ => ⟨.top, .top⟩, fun _ => .top⟩
  | arr A P a =>
    cases M with
    | arr _ Q b =>
      cases N with
      | arr _ R c =>
        change a = b at e
        subst b
        constructor
        · rintro ⟨f, g⟩
          have h : c.le a := Fx.le_iff.mpr fun π hπ => g.has (Fx.has_both.mpr ⟨hπ, hπ⟩)
          exact ⟨.arr (fun γ _ x => f γ (.inl x)) h, .arr (fun γ _ x => f γ (.inr x)) h⟩
        · rintro ⟨⟨f, g⟩, ⟨k, _⟩⟩
          exact .arr (fun γ _ x => x.elim (fun y => f γ y) (fun y => k γ y))
            (Fx.le_iff.mpr fun π hπ => g.has (Fx.has_both.mp hπ).1)
  | prod _ _ left right =>
    cases M
    cases N
    constructor
    · intro pair
      cases pair with
      | prod h k =>
        obtain ⟨a, b⟩ := (left e.1).mp h
        obtain ⟨c, d⟩ := (right e.2).mp k
        exact ⟨.prod a c, .prod b d⟩
    · rintro ⟨p, q⟩
      cases p with
      | prod a c =>
        cases q with
        | prod b d => exact .prod ((left e.1).mpr ⟨a, b⟩) ((right e.2).mpr ⟨c, d⟩)

/-- The exact criterion at every shape. If the grades differ, at least
one of the two projections of the proposed meet fails. -/
theorem meet_iff (L M : LTyR I Γ l) :
    (∀ N, SubD N (L.meet M) ↔ SubD N L ∧ SubD N M) ↔ SameGrades L M := by
  refine ⟨fun h => ?_, fun e _ => sufficient e⟩
  obtain ⟨h1, h2⟩ := (h _).mp (.refl _)
  exact necessary h1 h2

/-- The stronger claim of subtyping into any unenterable arrow fails. -/
theorem bottom_iff {A : S.Ty} (P : Assn I (A :: Γ)) (a b : Fx) :
    SubD (.arr A P a) (.arr A .bot b) ↔ a.le b := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · exact fun h => .arr (fun _ _ x => False.elim x) h

end SSA.LawsAudit.Labels.Proofs
