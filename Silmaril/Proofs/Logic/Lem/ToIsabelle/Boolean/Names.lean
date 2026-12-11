module

public import Silmaril.Logic.Lem.ToIsabelle.Boolean.Inline

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Boolean.Proofs

open Core
open Library.Boolean (world)
open HOLLight (initialSignature FreeEnv)

universe u

variable {d : Nat} {Γ : Ctx 0 d} {T : TypeModel}
  {M : HOLLight.Model.{u} initialSignature} {ρ : HOLLight.TypeValuation.{u}}

private theorem read_cast (i : Fin d) {a : Ty 0} (e : Γ i = a) (v : Val Fin.elim0 a)
    (xs : Env Fin.elim0 Γ) (hi : xs i = e.symm ▸ v) :
    (e ▸ (Term.var (F := world.frag) (Γ := Γ) i)).eval world.model Fin.elim0 xs = v := by
  cases e; exact hi

theorem source_exists (ν : FreeEnv M ρ) : ∃ xs : Env Fin.elim0 Γ, Names ν xs := by
  let xs : Env Fin.elim0 Γ := fun i =>
    if h : Γ i = .bool then h.symm ▸ (ν i.val .bool).down else ((Γ i).denote Fin.elim0).point
  refine ⟨xs, fun i h => ?_⟩
  have e := read_cast i h (ν i.val .bool).down xs (dite_eq_left h)
  exact congrArg ULift.up e.symm

theorem target_exists (xs : Env Fin.elim0 Γ) : ∃ ν : FreeEnv M ρ, Names ν xs := by
  let value (n : Nat) : Bool :=
    if hi : n < d then
      if h : Γ ⟨n, hi⟩ = .bool then (localTerm ⟨n, hi⟩ h).eval world.model Fin.elim0 xs else false
    else false
  let ν : FreeEnv M ρ := fun n A => match A with
    | .bool => ULift.up (value n)
    | a => Classical.choice (HOLLight.Value M ρ a).property
  refine ⟨ν, fun i h => ?_⟩
  change ULift.up (value i.val) = _
  simp only [value, dite_eq_left i.isLt]
  exact congrArg ULift.up (dite_eq_left h)

open Isabelle

theorem valid_iff {t : Term world.frag Γ .bool} (c : Inlined.{u} Γ t.erase) :
    Pure.Valid (Isabelle.HOL.expand M) c.sentence ↔ ∀ xs, t.eval (@world.model T) Fin.elim0 xs = true := by
  have ht := Term.erase_injective c.erases
  constructor
  · intro hv xs
    let ρ : HOLLight.TypeValuation.{u} := fun _ => HOLLight.Carrier.unit
    obtain ⟨ν, h⟩ := target_exists (M := M) (ρ := ρ) xs
    obtain ⟨z, hz, hj⟩ := hv ρ ν (fun _ => True)
    have eq := (c.eval M ρ ν xs h).unique hz
    rw [ht] at eq
    exact (congrArg ULift.down eq).trans hj
  · intro h ρ ν _
    obtain ⟨xs, hx⟩ := source_exists (T := T) (Γ := Γ) ν
    exact ⟨_, c.eval _ _ _ xs hx, ht.symm ▸ h xs⟩

end Silmaril.Logic.Lem.ToIsabelle.Boolean.Proofs
