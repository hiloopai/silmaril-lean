module

public import Silmaril.Wasm.Wax.Full.Conditions.BlockCertificate
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Partial
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.MixedRadix

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.TraversalInvariant

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions
open Silmaril.Proofs.Wasm.Wax.Full.Conditions.MixedRadix
open Silmaril.Proofs.Wasm.Wax.Full.Conditions.PartialEval

/- Production visits `vs.reverse` and prepends each selected assignment. For a
single appended variable, the node after selecting its region is the singleton
configuration below. Its descendants are the prefix decodings followed by that
singleton. The uniqueness premise is the production guard that prevents a
later prefix binding from being hidden by a duplicate name. -/

theorem no_prefix_shadow_of_unique
    (vs : Vars) (xi : String × VarInfo)
    (huniq : hasDuplicateNames (vs ++ [xi]) = false) :
    vs.lookup xi.1 = none := by
  induction vs with
  | nil => simp
  | cons p vs ih =>
    obtain ⟨x, i⟩ := p
    simp [hasDuplicateNames] at huniq
    have hneq : (xi.1 == x) = false := by simpa using huniq.1.2
    simp [List.lookup_cons, hneq, ih huniq.2]

theorem config_extends_production_digit
    (vs : Vars) (xi : String × VarInfo) (k d : Nat)
    (hk : k < combinations vs) (hd : d < (regions xi.2).length)
    (hname : vs.lookup xi.1 = none) :
    Config.Extends [(xi.1, (regions xi.2)[d]!)]
      (decode (vs ++ [xi]) (k + combinations vs * d)) := by
  rw [Silmaril.Proofs.Wasm.Wax.Full.Conditions.MixedRadix.decode_append_digit vs xi k d hk hd]
  intro x r hx
  have hxi : x = xi.1 ∧ r = (regions xi.2)[d]! := by
    by_cases h : x == xi.1
    · have heq : x = xi.1 := LawfulBEq.eq_of_beq h
      have hr : r = (regions xi.2)[d]! := by
        symm
        simpa [List.lookup_cons, h] using hx
      exact ⟨heq, hr⟩
    · simp [List.lookup_cons, h] at hx
  rcases hxi with ⟨rfl, rfl⟩
  have hnone : (decode vs k).lookup xi.1 = none := by
    rw [Silmaril.Proofs.Wasm.Wax.Full.Conditions.Complete.decode_eq]
    exact (decode_inv vs [] [] k
      (fun _ => ⟨fun _ => rfl, fun _ h => by cases h⟩) xi.1).1 hname
  rw [lookup_append_one]
  simp [hnone]

theorem config_extends_production_digit_of_unique
    (vs : Vars) (xi : String × VarInfo) (k d : Nat)
    (hk : k < combinations vs) (hd : d < (regions xi.2).length)
    (huniq : hasDuplicateNames (vs ++ [xi]) = false) :
    Config.Extends [(xi.1, (regions xi.2)[d]!)]
      (decode (vs ++ [xi]) (k + combinations vs * d)) :=
  config_extends_production_digit vs xi k d hk hd
    (no_prefix_shadow_of_unique vs xi huniq)

theorem fixedOutcomeBlockCertificate_of_production_digit
    (vs : Vars) (xi : String × VarInfo) (conds : List Cond) (d : Nat)
    (v : List Bool) (huniq : hasDuplicateNames (vs ++ [xi]) = false)
    (hd : d < (regions xi.2).length)
    (hfixed : fixedOutcomes conds [(xi.1, (regions xi.2)[d]!)] = some v) :
    FixedOutcomeBlockCertificate vs xi conds d
      [(xi.1, (regions xi.2)[d]!)] v := by
  refine ⟨hfixed, ?_⟩
  intro k hk
  exact config_extends_production_digit_of_unique vs xi k d (List.mem_range.mp hk) hd huniq

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.TraversalInvariant
