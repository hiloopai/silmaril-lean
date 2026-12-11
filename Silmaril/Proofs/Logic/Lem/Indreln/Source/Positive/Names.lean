module

public import Silmaril.Logic.Lem.Indreln.Source.Positive.Batch

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Positive.Proofs
variable {T : Core.TypeModel} {L : Dialect T} {t w s d pub} (b : Batch L t w s d pub)

theorem lookup (i : Fin b.ms.length) : b.lookup (b.key i) = some (b.symbol i) := by
  unfold Batch.lookup
  cases h : (List.finRange b.ms.length).find? (fun j => b.key j == b.key i) with
  | none => exact False.elim (List.find?_eq_none.mp h i (List.mem_finRange i) (by simp))
  | some j =>
    have hk := List.find?_some h
    have eq : b.key j = b.key i := eq_of_beq hk
    have names : memberNames b.ms j = memberNames b.ms i :=
      List.singleton_inj.mp (List.append_cancel_left eq)
    have nd : (List.ofFn (memberNames b.ms)).Nodup := by
      change (List.ofFn ((fun x : Surface.Relation => x.name.val) ∘ b.ms.get)).Nodup
      rw [← List.map_ofFn, List.ofFn_get]
      exact b.group.members
    exact congrArg (fun x => some (b.symbol x)) (List.nodup_ofFn.mp nd names)

end Silmaril.Logic.Lem.Indreln.Source.Positive.Proofs
