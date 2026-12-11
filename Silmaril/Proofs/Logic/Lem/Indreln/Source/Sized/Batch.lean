module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Batch

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized.Proofs
variable {D : Core.TypeModel} {L : Dialect D} {t w s d pub} (b : Batch L t w s d pub)

theorem unique {Y Z} (h : b.Specifies Y) (k : b.Specifies Z) : Y = Z := by
  funext ty ⟨v, c⟩ δ
  cases c with
  | rel i =>
    have eq := applyPred_ext fun xs => (h v δ i xs).trans (k v δ i xs).symm
    rw [Headers.read, Headers.read] at eq
    exact eq

theorem member_lookup {ms : List Surface.Relation} (members : (ms.map (·.name.val)).Nodup)
    {α : Type} (scope : Elaboration.Scope) (val : Fin ms.length → α) (i : Fin ms.length) :
    let key := fun j => scope.key (memberNames ms j)
    ((List.finRange ms.length).map fun j => (key j, val j)).lookup (key i) = some (val i) := by
  intro key
  have nd : (List.ofFn (memberNames ms)).Nodup := by
    change (List.ofFn ((fun x : Surface.Relation => x.name.val) ∘ ms.get)).Nodup
    rw [← List.map_ofFn, List.ofFn_get]
    exact members
  have inj : Function.Injective key := fun _ _ h =>
    List.nodup_ofFn.mp nd (List.singleton_inj.mp (List.append_cancel_left h))
  suffices ∀ js : List (Fin ms.length), i ∈ js →
      (js.map fun j => (key j, val j)).lookup (key i) = some (val i) from
    this _ (List.mem_finRange i)
  intro js
  induction js with
  | nil => simp
  | cons j js ih =>
    by_cases h : i = j
    · subst j; simp
    · have ne : (key i == key j) = false := beq_eq_false_iff_ne.mpr (fun e => h (inj e))
      simpa [List.lookup_cons, ne, h] using ih

end Silmaril.Logic.Lem.Indreln.Source.Sized.Proofs
