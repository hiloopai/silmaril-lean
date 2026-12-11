module

public import Silmaril.Logic.Lem.Library.Numbers.Conversions.Source.Defs
import all Silmaril.Logic.Lem.Library.Numbers.Conversions.Source.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs
import all Init.Data.Repr
import all Silmaril.Logic.Lem.Classes.Adapter.Defs

/-! # Equations of six closed conversions -/

namespace Silmaril.Logic.Lem.Library.Numbers.Conversions.Source.Proofs
open scoped Shallow

private def restore (w : Nat) (i : Int) :=
  let a := BitVec.ofNat w i.natAbs
  if decide (i < 0) then -a else a

private theorem restore_eq (w : Nat) : restore w = BitVec.ofInt w := by
  funext i
  simpa only [restore, decide_eq_true_eq] using signedMagnitude w i

set_option maxRecDepth 40000 in
private theorem code (p : Profile) :
    (read p fromInteger32, read p fromInteger64, read p fromInt32, read p fromInt64,
        read p narrow, read p widen) =
      (some (restore 32), some (restore 64), some (restore 32), some (restore 64),
        some (fun (x : BitVec 64) => restore 32 x.toInt),
        some (fun (x : BitVec 32) => restore 64 x.toInt)) := by
  cases p <;> lem_rfl

attribute [local irreducible] linked

public theorem equations (p : Profile) (e : Op D) (he : e ∈ conversions) :
    read p e = some e.value := by
  have h := code p
  simp only [restore_eq] at h
  obtain ⟨i, h⟩ := Prod.mk.inj h
  obtain ⟨j, h⟩ := Prod.mk.inj h
  obtain ⟨a, h⟩ := Prod.mk.inj h
  obtain ⟨b, h⟩ := Prod.mk.inj h
  obtain ⟨x, y⟩ := Prod.mk.inj h
  simp only [conversions, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

public theorem realized (p : Profile) :
    ∃ d, linked p = .ok d ∧ ∀ e ∈ conversions, e.Realized d.world.frame := by
  cases h : linked p with
  | error err =>
    have bad := equations p fromInteger32 (.head _)
    rw [read, h] at bad
    cases bad
  | ok d =>
    refine ⟨d, rfl, fun e he => Op.realized_of_read ?_⟩
    have eq := equations p e he
    rw [read, h] at eq
    exact eq

end Silmaril.Logic.Lem.Library.Numbers.Conversions.Source.Proofs
