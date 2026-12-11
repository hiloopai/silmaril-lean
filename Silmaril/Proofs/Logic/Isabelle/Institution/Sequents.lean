module

public import Silmaril.Logic.Isabelle.Institution.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Institution

open Silmaril.Logic.HOLLight Silmaril.Logic.Isabelle
open Silmaril.Logic.Institution.Metatheory (HolSig)

universe u

variable {S : HolSig}

theorem chain_wellFormed (qs : List Tm) {p : Tm} (hp : HasType S.sig [] p .bool)
    (hq : ∀ q ∈ qs, HasType S.sig [] q .bool) : (HOL.chain qs p).WellFormed S [] := by
  induction qs with
  | nil => exact hp
  | cons q qs ih =>
    exact ⟨hq q (.head _), ih (fun r hr => hq r (.tail _ hr))⟩

theorem chain_holds (M : Pure.Model.{u} S) (hj : M.judge = Carrier.Truth)
    (ρ : TypeValuation.{u}) (ν : FreeEnv M.object ρ) (π : Nat → Prop)
    (qs : List Tm) (p : Tm) :
    Pure.Holds M ρ ν π BoundEnv.empty (HOL.chain qs p) ↔
      ((∀ q ∈ qs, Holds M.object ρ ν q) → Holds M.object ρ ν p) := by
  have atom (q : Tm) :
      Pure.Holds M ρ ν π BoundEnv.empty (.trueprop q) ↔ Holds M.object ρ ν q := by
    simp only [Pure.Holds, Holds, hj]
  induction qs with
  | nil => simp [HOL.chain, atom]
  | cons q qs ih =>
    exact (imp_congr (atom q) ih).trans (by simp only [List.forall_mem_cons, and_imp])

theorem sequent_valid (M : Pure.Model.{u} S) (hj : M.judge = Carrier.Truth)
    (s : Silmaril.Logic.Institution.Metatheory.HOL.Seq S) :
    (∀ ρ ν π, Pure.Holds M ρ ν π BoundEnv.empty (HOL.chain s.hyps.toList s.concl)) ↔
      Entails M.object s.hyps s.concl := by
  simp only [chain_holds M hj, Finset.mem_toList, Entails, HypsTrue]
  exact ⟨fun h ρ ν => h ρ ν (fun _ => True), fun h ρ ν _ => h ρ ν⟩

end Silmaril.Proofs.Logic.Isabelle.Institution
