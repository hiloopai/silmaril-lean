module

public import Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution.Proofs
open Core Machine

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F}
  (m : Machine.Inputs (O := O) M 0) (i : Imports (O := O) M)
  (δ : TyEnv 0) (s : Val δ Table) (x : Val δ V)

private def env : Env δ l.ctx := Fin.cases x (Fin.cases s (fun j => j.elim0))

theorem rigid_eq (h : (detBody m).value M δ x = true) :
    (body m i).value M δ s x = x := by
  obtain ⟨z, he⟩ := (determined m δ x).mp h
  let ρ := env δ s x
  have hm : (rigid m).pat.Matches δ x l ρ ρ := ⟨z, he, rfl⟩
  exact (atInput_iff m.resolver m.lists (.var 0) [rigid m, flex m i] δ ρ x).mpr (.inl ⟨0, .hit hm⟩)

variable (k : Nat)

private theorem apply_eq {a : Ty 0} (f : Closed F (OpTy a)) :
    (applyTo f).eval M δ ((env δ s x).push (a := Ty.nat) k) = f.value M δ k s := by
  let r : Indreln.Binders.Ren Fin.elim0 scope.ctx := fun j => j.elim0
  let σ : Env δ scope.ctx := (env δ s x).push (a := Ty.nat) k
  have e : r.pull σ = fun j => j.elim0 := funext fun j => j.elim0
  exact congrFun (congrFun ((Indreln.Binders.eval_rename M δ f r σ).trans (congrArg (f.eval M δ) e)) k) s

theorem flex_eq (h : (detBody m).value M δ x = false) (flexible : x = m.flex.1.value M δ k)
    (entry : Option (Val δ V)) (domain : i.member.value M δ k s = entry.isSome)
    (lookup : ∀ y, entry = some y → i.lookup.value M δ k s = i.just.1.value M δ y) :
    (body m i).value M δ s x = entry.getD x := by
  let ρ := env δ s x
  let σ : Env δ scope.ctx := ρ.push (a := Ty.nat) k
  have no : ¬ ∃ τ, (rigid m).pat.Matches δ x l ρ τ := by
    rintro ⟨_, z, e, _⟩
    exact Bool.noConfusion (h.symm.trans ((determined m δ x).mpr ⟨z, e⟩))
  have hm : (flex m i).pat.Matches δ x l ρ σ := ⟨k, flexible, rfl⟩
  have eq : (body m i).value M δ s x = (replace m i).eval M δ σ :=
    (atInput_iff m.resolver m.lists (.var 0) [rigid m, flex m i] δ ρ _).mpr
      (.inl ⟨1, .skip no (.hit hm)⟩)
  rw [eq]
  unfold replace branch
  simp only [Term.eval, Includes.eval]
  erw [apply_eq δ s x k i.member, domain]
  cases entry with
  | none => rfl
  | some y =>
    have hh : (payload i).pat.Matches δ ((applyTo i.lookup).eval M δ σ) scope σ (σ.push y) :=
      ⟨y, (apply_eq δ s x k i.lookup).trans (lookup y rfl), rfl⟩
    exact (atInput_iff m.resolver m.lists (applyTo i.lookup) [payload i] δ σ y).mpr (.inl ⟨0, .hit hh⟩)

end Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution.Proofs
