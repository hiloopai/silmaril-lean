module

public import Silmaril.SSA.BaseStructure.Standard.Thms

/-! Factor a regular typing at all uses of a label. -/

public section

namespace SSA.BasePreservation.Expansion.Proofs

open Ref Nom BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type}
  [NomSepAlg N W] {I : Model N S W} {Γ Δ : Ctx S} {l k : S.LTy} {X : S.CTy}
  {E : EffAlg I} {T : Specs I} {m : Mode}

local macro "ok" : term => `(by unfold Regular; decide)

private theorem meet_left : {k : S.LTy} → (L M : LTyR I Γ k) → SubD ((L.meet M).seq .none) (L.seq .none)
  | _, .arr _ _ _, .arr _ _ _ => .arr (fun _ _ h => .inl h) ⟨fun h => h.2.elim, fun h => h.2.elim, fun h => h.2.elim⟩
  | _, .prod L K, .prod M Q => .prod (meet_left L M) (meet_left K Q)
  | _, .top, .top => .top

private theorem meet_right : {k : S.LTy} → (L M : LTyR I Γ k) → SubD ((L.meet M).seq .none) (M.seq .none)
  | _, .arr _ _ _, .arr _ _ _ => .arr (fun _ _ h => .inr h) ⟨fun h => h.2.elim, fun h => h.2.elim, fun h => h.2.elim⟩
  | _, .prod L K, .prod M Q => .prod (meet_right L M) (meet_right K Q)
  | _, .top, .top => .top

private theorem reopen {A : S.Ty} : {k : S.LTy} → (M : LTyR I (A :: Γ) k) → SubD M.ex.wk M
  | _, .arr _ _ _ => .arr (fun γ _ h => ⟨γ.1.2, h⟩) (Fx.le_refl _)
  | _, .prod L M => .prod (reopen L) (reopen M)
  | _, .top => .top

private theorem weakest (k : S.LTy) : ∃ M : LTyR I Γ k, ∀ L, SubD L M := by
  induction k with
  | top => exact ⟨.top, fun L => by cases L; exact .top⟩
  | arr A =>
    refine ⟨.arr A .bot .none, fun L => ?_⟩
    cases L
    exact .arr (fun _ _ h => h.elim) (Fx.le_none _)
  | prod _ _ i j =>
    obtain ⟨M, hm⟩ := i
    obtain ⟨P, hp⟩ := j
    refine ⟨.prod M P, fun L => ?_⟩
    cases L
    exact .prod (hm _) (hp _)

private def Unused (T : Specs I) (E : EffAlg I) : {X : S.CTy} → RTm I Γ l X → Prop
  | .lab k, t => ∃ M : LTyR I Γ k, ∀ L, On T E Regular (.lab .tot L t M)
  | .reg, _ => True

private theorem unused (t : RTm I Γ l X) (ρ : Subst Γ Δ) : Unused T E (t.subst ρ) := by
  induction t generalizing Δ <;> try exact trivial
  case stoup l =>
    obtain ⟨M, h⟩ := weakest (Γ := Δ) (I := I) l
    exact ⟨M, fun L => .subLab ok (.stoup ok) (h L)⟩
  case top => exact ⟨.top, fun _ => .top ok⟩
  case fst ih =>
    obtain ⟨M, h⟩ := ih ρ
    cases M
    exact ⟨_, fun L => .fst ok (h L)⟩
  case snd ih =>
    obtain ⟨M, h⟩ := ih ρ
    cases M
    exact ⟨_, fun L => .snd ok (h L)⟩
  case pair ih jh =>
    obtain ⟨M, h⟩ := ih ρ
    obtain ⟨P, p⟩ := jh ρ
    exact ⟨_, fun L => .pair ok (h L) (p L)⟩
  case lam => exact ⟨_, fun _ => .lam ok (.bot ok)⟩
  case slet x _ _ ih jh =>
    cases x <;> try exact trivial
    obtain ⟨M, h⟩ := ih ρ
    obtain ⟨P, p⟩ := jh ρ
    exact ⟨P, fun L => .sletLab ok (h L) (p M)⟩
  case fix s t ih jh =>
    obtain ⟨K, h⟩ := ih ρ
    obtain ⟨M, p⟩ := jh (ρ.comp (Subst.ofRen (Ren.wk (A := .unit))))
    let less : I.ty .unit → I.ty .unit → Prop := fun _ _ => False
    have wf : WellFounded less := ⟨fun _ => .intro _ (fun _ e => e.elim)⟩
    refine ⟨M.ex, fun L => .fixTotal ok less (fun _ _ _ e => e) wf (h L) ?_⟩
    rw [wk_eq_subst, subst_subst]
    exact p _


private theorem unused_label (t : RTm I Γ l (.lab k)) (L : LTyR I Γ l) :
    ∃ K, On T E Regular (.lab m L t K) := by
  have d := unused (T := T) (E := E) t (Subst.ofRen (Ren.wk (A := .unit)))
  rw [← wk_eq_subst] at d
  obtain ⟨M, h⟩ := d
  have q : On T E Regular (.lab .tot L t M.ex) := .exLab ok (h L.wk)
  cases m
  · exact ⟨_, .forgetLab ok q⟩
  · exact ⟨_, q⟩
end SSA.BasePreservation.Expansion.Proofs
