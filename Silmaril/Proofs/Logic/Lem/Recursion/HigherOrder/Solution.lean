module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Targets
public import Silmaril.Logic.Lem.Recursion.Targets.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Proofs
open Core

section
universe u v
variable {A : Type u} {B : A → Type v}
  {Φ : ((x : A) → B x) → (x : A) → B x} {r : A → A → Prop}

theorem unique (wf : WellFounded r) (h : Local Φ r) {f g} (hf : f = Φ f) (hg : g = Φ g) : f = g := by
  funext x
  induction x using wf.induction with
  | h x ih => exact (congrFun hf x).trans ((h x f g ih).trans (congrFun hg x).symm)

theorem equation [DecidableRel r] (wf : WellFounded r) (h : Local Φ r) (pad : (x : A) → B x) :
    run Φ r wf pad = Φ (run Φ r wf pad) := by
  funext x
  unfold run
  rw [wf.fix_eq]
  apply h
  exact fun y hy => dite_eq_left hy
end

variable {D : TypeModel} {F : Fragment} {n k : Nat} {S : Signature n k} {δ : TyEnv n}
  (M : Model F)

private theorem agrees {d b} {Γ : Ctx n d} (u : Recursion.Body F S Γ b) (ρ : Env δ Γ)
    (f g : Table S δ Id) (P : Key S δ → Prop) (same : ∀ x, P x → f x = g x)
    (calls : u.calls M P ρ) : u.run M f ρ = u.run M g ρ := by
  induction u with
  | ret => rfl
  | branch p y z a b =>
    simp only [Recursion.Body.run, Recursion.Body.calls] at *
    split <;> rename_i e <;> simp only [e, ↓reduceIte] at calls
    · exact a ρ calls
    · exact b ρ calls
  | call i arg t ih =>
    rw [Recursion.Body.run, Recursion.Body.run, same _ calls.1]
    exact ih _ (calls.2 _)

theorem group_local (g : Group F S) {r : Key S δ → Key S δ → Prop} (less : g.Decreases M r) :
    Local (g.step (m := Id) M) r :=
  fun x f z same => agrees M (g.frame x).body (g.frame x).env f z _ same (less x)

variable {a b : Ty n} (u : Body F a b)

theorem targets_iff (N : Model (F.sum (Spine.decl (.arr a b)))) :
    ClosedTargets (sides u) N ↔ solutions u ⟨D, N.reduct Hom.left⟩ (N.reduct Hom.right) := by
  rw [closedTargets_iff]
  have atType (η : TyEnv n) :
      (sides u ()).1.value N η = (sides u ()).2.value N η ↔
        N _ (.inr .fresh) η = step u (N.reduct Hom.left) η (N _ (.inr .fresh) η) := by
    have hs : (Spine.self (.arr a b)).value N η = N _ (.inr .fresh) η :=
      eq_of_heq (Ref.eval_term _ _ N η _)
    unfold sides
    rw [hs, Term.value, Spine.bindSelf_eval]
    rfl
  exact ⟨fun h η => (atType η).mp (h () η), fun h _ η => (atType η).mpr (h η)⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Proofs
