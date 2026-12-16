module

public import Silmaril.Proofs.SSA.RecordDerivations.Exchange

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

open Nom
variable {O Y : sig.Ty} {X : LTyR (model N) (Y :: Γ) l}
    {J : LTyR (model N) (Y :: Γ) j}
    (B : LTyR (model N) (O :: Y :: Γ) k)
    (ρ : (model N).ty O → (model N).ty O → Prop)
    (hρ : ∀ (π : FinPerm N) m n, ρ m n → ρ (π • m) (π • n))

/-- Keep the loop rank and hide the witness below it. -/
private noncomputable def under : LTyR (model N) (O :: Γ) k :=
  (B.map (fun δ : (model N).env (Y :: O :: Γ) => ((δ.1.1, δ.2), δ.1.2)) (fun _ _ => rfl)).ex

private theorem exchanged : (B.substS switch).ex = under B := by
  unfold under LTyR.substS
  have eq : (model N).substEnv (switch (Γ := Γ) (A := O) (Y := Y)) =
      (fun δ => ((δ.1.1, δ.2), δ.1.2)) := by
    funext ⟨⟨γ, x⟩, y⟩
    exact switch_apply γ x y
  simp only [eq]

private theorem above (X : LTyR (model N) (Y :: Γ) l) :
    under (X.wk (A := O)) = X.ex.wk := by
  induction X with
  | top | arr => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

private theorem both_hidden : (under B).ex = B.ex.ex := by
  induction B with
  | top => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b
  | arr =>
    simp only [under, LTyR.map, LTyR.ex]
    congr 1
    apply Assn.ext
    intro γ
    ext w
    exact ⟨fun ⟨o, y, h⟩ => ⟨y, o, h⟩, fun ⟨y, o, h⟩ => ⟨o, y, h⟩⟩

private theorem below_rank : under (B.lower ρ hρ) = (under B).lower ρ hρ := by
  induction B with
  | top => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b
  | arr =>
    simp only [under, LTyR.map, LTyR.ex, LTyR.lower]
    congr 1
    apply Assn.ext
    intro γ
    ext w
    exact ⟨fun ⟨y, m, h, p⟩ => ⟨m, h, y, p⟩, fun ⟨m, h, y, p⟩ => ⟨y, m, h, p⟩⟩

theorem unique {s : RTm (model N) Γ l (.lab j)} {a : RTm (model N) Γ (.prod j k) (.lab k)}
    (wf : WellFounded ρ)
    (body : Proven (.lab .part (.prod J.wk (B.lower ρ hρ)) a.wk.wk B))
    (loop : Proven (.lab .part X (RTm.fix s a).wk B.ex))
    (step : Holds X.ex u (a.ssubst (.pair s u)) B.ex.ex) :
    Holds X.ex u (.fix s a) B.ex.ex := by
  have f := der_subst (heapSubst N) body switch switch_supp
  change Proven (.lab .part ((J.wk.prod (B.lower ρ hρ)).substS switch)
    (a.wk.wk.subst switch) (B.substS switch)) at f
  rw [switch_pair] at f
  have d := hidden_type f
  rw [exchanged, exchanged] at d
  change Proven (.lab .part (.prod (under J.wk) (under (B.lower ρ hρ))) a.wk (under B)) at d
  rw [above, below_rank] at d
  have g := hidden_type loop
  rw [← both_hidden B] at g step ⊢
  exact .fixUnique ρ hρ wf d g step

end SSA.RecordDerivations.Proofs
