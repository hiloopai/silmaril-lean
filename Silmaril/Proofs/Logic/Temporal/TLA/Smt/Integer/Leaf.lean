module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Defs

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer.Leaf

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.Smt.Integer
open Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf
open Resolution DataElab DataElab.Tagged
open Data.Tagged (Value)

universe u

theorem valid_statement {leaf : ByOnly} {policy : Policy.{u}} (valid : leaf.Valid policy) :
    leaf.statement.obligation.Valid policy := by
  intro v holds
  exact valid v fun f hf =>
    holds _ (List.mem_map_of_mem (List.mem_filter.mp hf).1)

theorem obligation_eq {leaf : ByOnly} {o : Obligation} (h : leaf.obligation = .ok o) :
    o = ⟨leaf.usable.map (·.term), leaf.statement.goal⟩ := by
  unfold ByOnly.obligation at h
  cases hc : leaf.check with
  | error e => simp [hc, bind, Except.bind] at h
  | ok _ =>
    simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    exact h.symm

theorem valid_of_obligation {leaf : ByOnly} {o : Obligation} {policy : Policy.{u}}
    (h : leaf.obligation = .ok o) (valid : o.Valid policy) : leaf.Valid policy := by
  obtain rfl := obligation_eq h
  intro v holds
  exact valid v fun t ht => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    exact holds f hf

theorem obligation_of_admit {leaf : ByOnly} {a : Admitted} (h : leaf.admit = .ok a) :
    leaf.obligation = .ok a.obligation := by
  unfold ByOnly.admit at h
  cases ho : leaf.obligation with
  | error e => simp [ho, bind, Except.bind] at h
  | ok o =>
    simp only [ho, bind, Except.bind] at h
    unfold Smt.Integer.admit at h
    split at h
    · simp only [Except.mapError, Except.ok.injEq] at h
      subst h
      rfl
    · simp [Except.mapError] at h

theorem scoped_valid_statement {leaf : Scoped} {policy : Policy.{u}} (valid : leaf.Valid policy) :
    leaf.statement.obligation.Valid policy := by
  intro v holds
  exact valid v fun f hf =>
    holds _ (List.mem_map_of_mem (List.mem_filter.mp hf).1)

theorem scoped_obligation_eq {leaf : Scoped} {o : Obligation} (h : leaf.obligation = .ok o) :
    o = ⟨leaf.usable.map (·.term), leaf.statement.goal⟩ := by
  unfold Scoped.obligation at h
  cases hc : leaf.check with
  | error e => simp [hc, bind, Except.bind] at h
  | ok _ =>
    simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    exact h.symm

theorem scoped_valid_of_obligation {leaf : Scoped} {o : Obligation} {policy : Policy.{u}}
    (h : leaf.obligation = .ok o) (valid : o.Valid policy) : leaf.Valid policy := by
  obtain rfl := scoped_obligation_eq h
  intro v holds
  exact valid v fun t ht => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    exact holds f hf

theorem scoped_obligation_of_admit {leaf : Scoped} {a : Admitted} (h : leaf.admit = .ok a) :
    leaf.obligation = .ok a.obligation := by
  unfold Scoped.admit at h
  cases ho : leaf.obligation with
  | error e => simp [ho, bind, Except.bind] at h
  | ok o =>
    simp only [ho, bind, Except.bind] at h
    unfold Smt.Integer.admit at h
    split at h
    · simp only [Except.mapError, Except.ok.injEq] at h
      subst h
      rfl
    · simp [Except.mapError] at h

end Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer.Leaf
