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

theorem lookup (i : Fin b.ms.length) : b.families.lookup (b.key i) = some (b.header.family i) := by
  obtain ⟨v⟩ := b.family.populated
  have nd : (List.ofFn (memberNames b.ms)).Nodup := by
    change (List.ofFn ((fun x : Surface.Relation => x.name.val) ∘ b.ms.get)).Nodup
    rw [← List.map_ofFn, List.ofFn_get]
    exact (b.family.group v).members
  have inj : Function.Injective b.key := fun _ _ h =>
    List.nodup_ofFn.mp nd (List.singleton_inj.mp (List.append_cancel_left h))
  suffices ∀ js : List (Fin b.ms.length), i ∈ js →
      (js.map fun j => (b.key j, b.header.family j)).lookup (b.key i) = some (b.header.family i) from
    this _ (List.mem_finRange i)
  intro js
  induction js with
  | nil => simp
  | cons j js ih =>
    by_cases h : i = j
    · subst j; simp
    · have ne : (b.key i == b.key j) = false := beq_eq_false_iff_ne.mpr (fun e => h (inj e))
      simpa [List.lookup_cons, ne, h] using ih

end Silmaril.Logic.Lem.Indreln.Source.Sized.Proofs
