module

public import Silmaril.Dwarf.Bindings.Inheritance.Defs
import Silmaril.Dwarf.Info.Thms

public section
namespace Silmaril.Proofs.Dwarf.Bindings.Inheritance
open Silmaril.Dwarf Silmaril.Dwarf.Bindings Silmaril.Dwarf.Bindings.Projection

variable {α β : Type} {cat : Info.Catalog} {t s : Info.Target}

private theorem bind_ok (x : Result α) (f : α → Result β) (v : β) :
    (x >>= f) = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp [bind, Except.bind]

private theorem next_sound {r : Info.Reference} (ok : nextSource cat t r = .ok s) :
    Info.Resolved cat t.owner.header.id r s ∧ s.owner.header.id.space = .info ∧
      s.die.tag = sourceTag t.die := by
  simp only [nextSource, bind_ok] at ok
  obtain ⟨u, hu, h⟩ := ok
  split at h
  · contradiction
  next space =>
    split at h
    · contradiction
    next tag =>
      obtain ⟨_, _, eq⟩ := (bind_ok ..).mp h
      cases eq
      cases e : cat.resolve t.owner.header.id r <;> simp [e, Except.mapError] at hu
      subst_vars
      exact ⟨Info.resolve_iff.mp e, by grind, by grind⟩

private theorem walk_sound {n : Nat} {seen : List DieId} {ps : List Info.Target}
    (ok : walk cat n seen t = .ok ps) :
    Follows cat t ps ∧ ((t :: ps).map identity).Nodup ∧
      ∀ x ∈ (t :: ps).map identity, x ∉ seen := by
  induction n generalizing t seen ps with
  | zero => contradiction
  | succ n ih =>
    simp only [walk] at ok
    split at ok
    · contradiction
    next fresh =>
      simp only [not_or, Decidable.not_not] at fresh
      obtain ⟨r, hr, h⟩ := (bind_ok ..).mp ok
      cases r with
      | none =>
        cases h
        exact ⟨.stop fresh.2 hr, by simp, by simpa using fresh.1⟩
      | some ref =>
        simp only [bind_ok] at h
        obtain ⟨s, hs, rest, hw, eq⟩ := h
        cases eq
        obtain ⟨tail, distinct, outside⟩ := ih hw
        obtain ⟨resolved, space, tag⟩ := next_sound hs
        refine ⟨.step fresh.2 hr resolved space tag tail, ?_, ?_⟩
        · apply List.nodup_cons.mpr
          exact ⟨fun h => outside _ h (by simp), distinct⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact fresh.1
          · exact fun h => outside x hx (List.mem_cons_of_mem _ h)

theorem chain_sound {ps : List Info.Target} (ok : chain cat t = .ok ps) :
    Follows cat t ps ∧ ((t :: ps).map identity).Nodup := by
  obtain ⟨h, unique, _⟩ := walk_sound ok
  exact ⟨h, unique⟩

theorem origin_sound (ok : origin cat t = .ok s) :
    ∃ ps, Follows cat t ps ∧ ((t :: ps).map identity).Nodup ∧ terminal t ps = s := by
  cases h : chain cat t <;> simp [origin, h, Except.map] at ok
  exact ⟨_, (chain_sound h).1, (chain_sound h).2, ok⟩

end Silmaril.Proofs.Dwarf.Bindings.Inheritance
end
