module
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified.Read

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified.Proofs
open Core
variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {D : TypeModel}

theorem eval_eq {a : Ty n} (M K : Model F) (δ : TyEnv n) (t : Term F Γ a)
    (same : Same M K δ t) (ρ : Env δ Γ) : t.eval M δ ρ = t.eval K δ ρ := by
  induction t with
  | var _ | bool _ => rfl
  | global r => exact same r (List.mem_singleton_self r)
  | lam t ih => funext x; exact ih same (ρ.push x)
  | app f x hf hx =>
    obtain ⟨sf, sx⟩ := List.forall_mem_append.mp same
    simp only [Term.eval, hf sf, hx sx]

theorem eval_iff (L : Operators F) (M : Model F) (δ : TyEnv n) (p : Law F Γ)
    (ok : p.logical L M δ) (ρ : Env δ Γ) :
    (p.term L).eval M δ ρ = true ↔ p.holds M δ ρ := by
  induction p with
  | eq l r => exact ok _ _
  | all a p ih =>
    exact (ok.1 _).trans (forall_congr' fun x => ih ok.2 (ρ.push x))

private theorem trace {a : Ty n} (t : Term F Γ a) (c u : Cursor F n) (k)
    (h : parse k d c = some (t.erase, u)) :
    c.refs = Lem.ToHOL.refs t ++ u.refs ∧ c.domains = Lem.ToHOL.domains t ++ u.domains := by
  induction t generalizing k c u <;> unfold parse at h <;> split at h <;>
    simp [Term.erase, Option.bind_eq_some_iff] at h
  all_goals
    simp [Lem.ToHOL.refs, Lem.ToHOL.domains]
    grind

theorem occurrences {key : Ref F n → Elaboration.Key} {rs ds xs} {p : Proposition F n}
    (h : raw? key rs ds xs = some p.erase) :
    Lem.ToHOL.refs p = rs ∧ Lem.ToHOL.domains p = ds := by
  unfold raw? at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨e, rest⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp at h
  split at h
  · cases Option.some.inj h
    rename_i e
    rw [e] at hr
    simpa [eq_comm] using trace p _ _ _ hr
  · contradiction

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified.Proofs
