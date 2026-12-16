module

public import Silmaril.Dwarf.Bindings.Local.Defs
import Silmaril.Dwarf.Bindings.Thms
import Silmaril.Dwarf.Location.Thms

public section
namespace Silmaril.Proofs.Dwarf.Bindings.Local
open Silmaril.Dwarf Silmaril.Dwarf.Bindings

variable {α β ε δ : Type}

private theorem bind_ok (r : Except ε α) (f : α → Except ε β) (v : β) :
    (r >>= f) = .ok v ↔ ∃ x, r = .ok x ∧ f x = .ok v := by
  cases r <;> simp [bind, Except.bind]

private theorem mapError_ok (r : Except ε α) (f : ε → δ) (v : α) :
    r.mapError f = .ok v ↔ r = .ok v := by
  cases r <;> simp [Except.mapError]

theorem locationScope_iff (b : Binding) (pc : Nat) :
    (∃ s ∈ b.locationScope, s.Contains pc) ↔ (b.start.extent b.owner.code).Covers pc := by
  constructor
  · rintro ⟨s, h, inside⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    exact ⟨t, ht, inside⟩
  · rintro ⟨t, ht, inside⟩
    exact ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, inside⟩

theorem validateLocal_iff (rows : Result (List Binding)) (key : Key)
    (storage : DieId → Result Location.Locations) (m : Location.Machine) (fb : Option Nat)
    (truth : Result (Observation Location.Expected)) :
    validateLocal rows key storage m fb truth = .ok () ↔ LocalCorrect rows key storage m fb truth := by
  simp only [validateLocal, bind_ok, mapError_ok]
  constructor
  · rintro ⟨b, found, t, ht, ok⟩
    split at ok
    · contradiction
    next same =>
      simp only [bind_ok, mapError_ok] at ok
      obtain ⟨ls, hl, agrees, hv, ok⟩ := ok
      cases agrees
      · contradiction
      obtain ⟨xs, hr, valid, unique⟩ := (lookup_iff ..).mp found
      exact ⟨xs, b, t.value, ls, hr, valid, unique, lookup_active found,
        ht.trans (congrArg Except.ok (Classical.byContradiction same)), hl, (Location.verifyAtPC_iff ..).mp hv⟩
  · rintro ⟨xs, b, e, ls, hr, valid, unique, _, ht, hl, hv⟩
    refine ⟨b, (lookup_iff ..).mpr ⟨xs, hr, valid, unique⟩, b.observe e, ht, ?_⟩
    simp only [Binding.observe, ne_eq, not_true_eq_false, ↓reduceIte, bind_ok, mapError_ok]
    exact ⟨ls, hl, true, (Location.verifyAtPC_iff ..).mpr hv, rfl⟩

end Silmaril.Proofs.Dwarf.Bindings.Local
end
