module

import Silmaril.Semantics.MaurerMachine

/-! Regression checks for the boundaries of the two comparison constructions.
A cell ranging freely over the naturals admits no Boolean readout. -/

namespace Silmaril.Proofs.Semantics.MaurerMachine

open Silmaril.Semantics.MaurerMachine CategoryTheory

private def counter : Computer where
  M := Unit
  B := Nat
  S := Set.univ
  O := {id}
  base_nontrivial := inferInstance
  splice _ _ _ _ := Set.mem_univ _
  finiteDiff _ _ := Set.toFinite _

private def value (n : Nat) : counter.State := ⟨fun _ => n, Set.mem_univ _⟩
private def idle : counter.Op := ⟨id, rfl⟩

private theorem noCell : ¬Nonempty counter.BooleanCell := by
  rintro ⟨r⟩
  let f : Bool → Nat := r.encoding
  obtain ⟨b, h⟩ := r.valid (value (f false + f true + 1))
  change f false + f true + 1 = f b at h
  cases b <;> omega

private theorem noCoveringExtension :
    ¬∃ H : Machine, H.computer = counter ∧ Function.Surjective H.op :=
  fun h => noCell ((counter.exists_covering_extension_iff.1 h).2 ⟨idle⟩)

private theorem paddedReply (s : counter.extend.State) :
    counter.extend.reply (counter.padOp (counter.defaultEncoding false) idle) s = false :=
  counter.extend_reply _ _

/-- The identity transformation performed once is distinct from doing nothing. -/
private theorem idle_ne_id (s : counter.StateObj) :
    (⟨[idle], rfl⟩ : s ⟶ s) ≠ 𝟙 s := by
  intro h
  have e : [idle] = [] := congrArg Word.Hom.word h
  cases e

end Silmaril.Proofs.Semantics.MaurerMachine
