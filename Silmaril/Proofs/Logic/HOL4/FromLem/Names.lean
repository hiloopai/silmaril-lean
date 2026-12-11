module

public import Silmaril.Logic.HOL4.FromLem.Assertion.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem

open Silmaril.Logic.Lem Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem

private theorem countable_heads : Countable Nominal := by
  let _ : Countable Char := Function.Injective.countable (f := Char.toNat)
    fun _ _ h => Char.ext (UInt32.toNat_inj.mp h)
  let _ : Countable String := Function.Injective.countable (f := String.toList)
    fun _ _ h => String.toList_injective h
  let _ : Countable Core.TypeCtor := Function.Injective.countable
    (f := fun c => (c.modulePath, c.name, c.arity, c.numArity)) (by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
      simpa using h)
  infer_instance

/-- Only a cardinality witness. No program prints these names. -/
private def slot (thy : String) (i : Nat) : QName :=
  ⟨thy, String.ofList (List.replicate (i + 1) 'a')⟩

private theorem slot_inj (thy : String) : Function.Injective (slot thy) := by
  intro i j eq
  have := congrArg (fun q => q.name.toList.length) eq
  simpa [slot] using this

theorem exists_library_fresh (n : Nat) :
    ∃ (O : TypeOps) (B : Library O), B.Separated ∧ Nonempty (Parameters B n) ∧
      ∀ q, q.thy ∉ ["LemTypes", "LemParameters", "num", "list", "pair"] → O q = none := by
  let _ := countable_heads
  obtain ⟨code, inj⟩ := exists_injective_nat Nominal
  let key := slot "LemTypes" ∘ code
  have hk := (slot_inj "LemTypes").comp inj
  let O : TypeOps := fun q =>
    if q.thy = "LemTypes" then Function.extend key (fun x => some x.1.arity) (fun _ => none) q
    else if q.thy = "LemParameters" ∨ q = ⟨"num", "num"⟩ then some 0
    else if q = ⟨"list", "list"⟩ then some 1
    else if q = ⟨"pair", "prod"⟩ then some 2
    else none
  let B : Library O :=
    { num := rfl, list := rfl, prod := rfl, name := key,
      arity := fun x => hk.extend_apply (fun y => some y.1.arity) (fun _ => none) x,
      external := fun _ => (by decide : "LemTypes" ≠ "min") }
  refine ⟨O, B, ⟨hk, ?_, ?_, ?_⟩, ⟨?_⟩, ?_⟩
  · exact fun _ h => (by decide : "LemTypes" ≠ "num") (congrArg QName.thy h)
  · exact fun _ h => (by decide : "LemTypes" ≠ "list") (congrArg QName.thy h)
  · exact fun _ h => (by decide : "LemTypes" ≠ "pair") (congrArg QName.thy h)
  · exact {
      key := fun i => slot "LemParameters" i.val
      visible := fun _ => rfl
      external := fun _ => (by decide : "LemParameters" ≠ "min")
      notNum := fun _ h => (by decide : "LemParameters" ≠ "num") (congrArg QName.thy h)
      notNamed := fun _ _ h => (by decide : "LemParameters" ≠ "LemTypes") (congrArg QName.thy h)
      injective := fun _ _ h => Fin.ext (slot_inj _ h) }
  · rintro ⟨thy, name⟩ h
    simp only [List.mem_cons, not_or] at h
    simp [O, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1]

end Silmaril.Proofs.Logic.HOL4.FromLem
