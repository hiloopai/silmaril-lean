module

public import Silmaril.Automata.Cellular.Elementary.Rule110.Defs
import Silmaril.Automata.Cellular.Elementary.Thms

public section

namespace Silmaril.Proofs.Automata.Cellular.Elementary.Rule110

open Silmaril.Automata.Cellular.Elementary
open Silmaril.Automata.Cellular.Elementary.Rule110

private theorem step_apply (rule : LocalRule) (config : Config) (site : Int) :
    step rule config site = rule (config (site - 1)) (config site) (config (site + 1)) := rfl

private theorem ether_eq_of_emod_eq {a b : Int} (h : a % 14 = b % 14) : ether a = ether b := by
  simp only [ether, PeriodicWord.repeatFrom, Int.sub_zero]
  congr 1
  exact congrArg Int.toNat h

private theorem ether_at_residue (site offset : Int) :
    ether (site % 14 + offset) = ether (site + offset) :=
  ether_eq_of_emod_eq (Int.emod_add_emod site 14 offset)

private theorem ether_step_residues : ∀ i : Fin 14,
    step (localRule rule110) ether (i.val : Int) = ether ((i.val : Int) + 4) := by
  decide

theorem step_ether (site : Int) : step (localRule rule110) ether site = ether (site + 4) := by
  let residue : Fin 14 := ⟨(site % 14).toNat, by omega⟩
  have hresidue : (residue.val : Int) = site % 14 := Int.toNat_of_nonneg (by omega)
  have h := ether_step_residues residue
  rw [hresidue] at h
  have hc : ether (site % 14) = ether site := by simpa using ether_at_residue site 0
  simpa only [step_apply, Int.sub_eq_add_neg, hc, ether_at_residue] using h

theorem evolve_ether (time : Nat) (site : Int) :
    evolve (localRule rule110) time ether site = ether (site + 4 * (time : Int)) := by
  induction time generalizing site with
  | zero =>
    change ether site = _
    simp
  | succ time ih =>
    rw [evolve_add (localRule rule110) time 1]
    change step (localRule rule110) (evolve (localRule rule110) time ether) site = _
    simp only [step_apply, ih]
    rw [show site - 1 + 4 * (time : Int) = site + 4 * (time : Int) - 1 by omega,
      show site + 1 + 4 * (time : Int) = site + 4 * (time : Int) + 1 by omega]
    change step (localRule rule110) ether (site + 4 * (time : Int)) = _
    rw [step_ether, show site + 4 * (time : Int) + 4 = site + 4 * ((time + 1 : Nat) : Int) by omega]

theorem evolve_ether_add_seven (time : Nat) :
    evolve (localRule rule110) (time + 7) ether = evolve (localRule rule110) time ether := by
  funext site
  rw [evolve_ether, evolve_ether]
  apply ether_eq_of_emod_eq
  omega

end Silmaril.Proofs.Automata.Cellular.Elementary.Rule110
