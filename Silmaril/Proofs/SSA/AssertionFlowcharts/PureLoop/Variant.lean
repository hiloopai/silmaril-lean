module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Paths

public section

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {A B : S.Ty}

/-- An entire input and loop argument fit into one ghost parameter. -/
private theorem pack (I : Model N S W) (Γ : Ctx S) :
    ∃ (O : S.Ty) (f : I.env Γ → I.ty O),
      Function.Injective f ∧ ∀ (π : FinPerm N) x, f (π • x) = π • f x := by
  induction Γ with
  | nil => exact ⟨.unit, id, Function.injective_id, fun _ _ => rfl⟩
  | cons A Γ ih =>
    obtain ⟨O, f, inj, sm⟩ := ih
    refine ⟨.prod O A, fun x => (f x.1, x.2), ?_, ?_⟩
    · rintro ⟨γ, a⟩ ⟨δ, b⟩ h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Prod.ext (inj h₁) h₂
    · rintro π ⟨γ, a⟩
      exact congrArg (fun z => (z, π • a)) (sm π γ)

/-- Keep only the edges lying on terminating paths. This makes
the transition relation well founded, even when other inputs loop. -/
theorem variant (I : Model N S W) (v : Transition Γ A B) :
    ∃ (O : S.Ty) (f : I.env (A :: Γ) → I.ty O) (ρ : I.ty O → I.ty O → Prop),
      (∀ (π : FinPerm N) x, f (π • x) = π • f x) ∧
      (∀ (π : FinPerm N) m n, ρ m n → ρ (π • m) (π • n)) ∧ WellFounded ρ ∧
      ∀ γ y a b, Ends I v γ y a → I.val v (γ, a) = .inr b → ρ (f (γ, b)) (f (γ, a)) := by
  obtain ⟨O, f, inj, sm⟩ := pack I (A :: Γ)
  let ρ := fun m n => ∃ γ y a b, Ends I v γ y a ∧ I.val v (γ, a) = .inr b ∧
    m = f (γ, b) ∧ n = f (γ, a)
  refine ⟨O, f, ρ, sm, ?_, ?_, fun γ y a b h he => ⟨γ, y, a, b, h, he, rfl, rfl⟩⟩
  · rintro π _ _ ⟨γ, y, a, b, h, he, rfl, rfl⟩
    exact ⟨π • γ, π • y, π • a, π • b, smul_path π h,
      (I.val_smul π v (γ, a)).trans (congrArg (π • ·) he), (sm π _).symm, (sm π _).symm⟩
  · have acc {γ y a} (h : Ends I v γ y a) : Acc ρ (f (γ, a)) := by
      induction h with
      | exit he =>
        constructor
        rintro _ ⟨_, _, _, _, _, h, _, eq⟩
        rw [← inj eq, he] at h
        exact (Sum.inl_ne_inr h).elim
      | step he _ ih =>
        constructor
        rintro _ ⟨_, _, _, _, _, h, rfl, eq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (inj eq)
        rw [he] at h
        exact Sum.inr.inj h ▸ ih
    refine ⟨fun n => .intro n ?_⟩
    rintro _ ⟨γ, y, a, b, h, he, rfl, _⟩
    exact acc (next h he)

end Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs
