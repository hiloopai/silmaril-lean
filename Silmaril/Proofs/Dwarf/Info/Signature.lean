module

public import Silmaril.Dwarf.Info.Signature
import Silmaril.Proofs.Dwarf.Info.Links
import Silmaril.Proofs.Dwarf.Info.Strings

public section
namespace Silmaril.Proofs.Dwarf.Info

open Silmaril.Dwarf.Info

private theorem bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
    (ok : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => contradiction
  | ok a => exact ⟨a, rfl, ok⟩

theorem scalar_sound {cat : Catalog} {id : UnitId} {d : Die} {s : Scalar}
    (ok : cat.scalar id d = .ok s) : HasScalar cat id d s := by
  unfold Catalog.scalar at ok
  split at ok
  · rename_i a ha
    split at ok
    · rename_i r hr
      obtain ⟨t, ht, ok⟩ := bind_ok ok
      dsimp only at ok
      split at ok
      · rename_i tag
        split at ok
        · rename_i size hs
          split at ok
          · rename_i enc he
            split at ok
            · rename_i known
              cases ok
              exact ⟨a, r, t, ha, hr, resolve_sound ht, known, eq_of_beq tag, hs, he⟩
            · contradiction
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem parameters_sound {cat : Catalog} {id : UnitId} {ds : List Die} {ss : List Scalar}
    (ok : ds.mapM (cat.scalar id) = .ok ss) : Parameters cat id ds ss := by
  induction ds generalizing ss with
  | nil => cases ok; exact .nil
  | cons d ds ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨s, hs, rest⟩ := bind_ok ok
    obtain ⟨ls, hl, eq⟩ := bind_ok rest
    cases eq
    exact .cons (scalar_sound hs) (ih hl)

theorem signatureSource_sound {cat : Catalog} {f src : Target}
    (ok : cat.signatureSource f = .ok src) : SignatureSource cat f src := by
  unfold Catalog.signatureSource at ok
  split at ok
  · rename_i a ha
    split at ok
    · rename_i r hr
      obtain ⟨target, ht, tail⟩ := bind_ok ok
      split at tail
      · cases tail
        exact .inr ⟨a, r, ha, hr, resolve_sound ht, by assumption⟩
      · contradiction
    · contradiction
  · cases ok
    left
    constructor
    · cases he : f.die.attribute 0x31 <;> simp_all
    · rfl

theorem observe_sound {ctx : Context} {id : UnitId} {n : Nat} {sig : Signature}
    (ok : ctx.observe id n = .ok sig) : Agrees ctx id n sig := by
  unfold Context.observe at ok
  obtain ⟨f, hf, tail⟩ := bind_ok ok
  dsimp only at tail
  split at tail
  · rename_i definition
    obtain ⟨src, hs, tail⟩ := bind_ok tail
    obtain ⟨name, hn, tail⟩ := bind_ok tail
    obtain ⟨result, hr, tail⟩ := bind_ok tail
    obtain ⟨params, hp, eq⟩ := bind_ok tail
    cases eq
    refine ⟨f, src, resolve_sound hf, definition, signatureSource_sound hs, ?_,
            scalar_sound hr, parameters_sound hp⟩
    unfold Context.name at hn
    split at hn
    · exact ⟨_, by assumption, string_sound hn⟩
    · contradiction
  · contradiction

theorem validateSignature_sound {ctx : Context} {id : UnitId} {n : Nat} {sig : Signature}
    (ok : ctx.validateSignature id n sig = .ok ()) : Agrees ctx id n sig := by
  unfold Context.validateSignature at ok
  split at ok
  · contradiction
  · split at ok
    · subst sig
      exact observe_sound (by assumption)
    · contradiction

end Silmaril.Proofs.Dwarf.Info
