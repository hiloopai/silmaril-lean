module

public import Silmaril.Logic.HOL4.Definition.Parallel.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4

open Silmaril.Logic Silmaril.Logic.HOL4

variable {O : TypeOps} {S : Signature O} {I : Type} (ds : I → Definition S) (M : Model S)

private noncomputable def atKey (c : Instance O 0) : Value M.families c.type := by
  classical
  exact if h : ∃ i, (ds i).key = c.key then ((ds h.choose).expand M).total c else M.total c

private theorem old_key {q : QName} {s : Scheme O} (h : S.lookup q = some s) (σ : Fin s.params → Ty O 0) :
    atKey ds M ⟨q, s, σ⟩ = M.value q s h σ := by
  have absent : ¬∃ i, (ds i).key = q := by
    rintro ⟨i, rfl⟩
    rw [(ds i).fresh] at h
    cases h
  exact (dite_eq_right absent).trans (dite_eq_left h)

/-- Give each independent expansion its own names in one ambient kernel. -/
theorem parallel_models (distinct : Function.Injective (fun i => (ds i).key)) :
    ∃ K : KernelModel O, K.restrict S = M ∧ ∀ i, K.restrict (ds i).target = (ds i).expand M := by
  let _ := M.families.toHOL
  let K : KernelModel O := ⟨M.families, { denote := fun | .const c, _, h => h.symm ▸ atKey ds M c }⟩
  refine ⟨K, ?_, ?_⟩
  · cases M
    unfold KernelModel.restrict
    congr 1
    funext q s h σ
    exact old_key ds _ h σ
  · intro i
    unfold KernelModel.restrict Definition.expand FreshName.assign
    congr 1
    funext q s h σ
    change atKey ds M ⟨q, s, σ⟩ = ((ds i).expand M).value q s h σ
    by_cases same : q = (ds i).key
    · have found : ∃ j, (ds j).key = q := ⟨i, same.symm⟩
      have only : found.choose = i := distinct (found.choose_spec.trans same)
      have take : atKey ds M ⟨q, s, σ⟩ = ((ds found.choose).expand M).total ⟨q, s, σ⟩ :=
        dite_eq_left found
      rw [only] at take
      exact take.trans (dite_eq_left h)
    · have old : S.lookup q = some s := by
        simpa [Definition.target, FreshName.declare, Definition.name, same] using h
      have keep : ((ds i).expand M).value q s h = M.value q s old := dite_eq_right same
      exact (old_key ds M old σ).trans (congrFun keep.symm σ)

theorem parallel_conservative (distinct : Function.Injective (fun i => (ds i).key))
    (E : Set (Sentence S)) (p : Sentence S) :
    (kernelRoom O).Entails (Definition.parallelTheory ds E) p.lower ↔ (room S).Entails E p := by
  constructor
  · intro h ⟨N⟩ adm
    obtain ⟨K, parent, child⟩ := parallel_models ds N distinct
    have valid : ∀ t ∈ Definition.parallelTheory ds E, (kernelRoom O).Sat (.mk K) t := by
      rintro _ (⟨t, ht, rfl⟩ | ⟨i, σ, rfl⟩)
      · rw [sat_lower, parent]; exact adm t ht
      · rw [sat_lower, child i]; exact (ds i).expand_models N σ
    have hp := (sat_lower K p).mp (h (.mk K) valid)
    rwa [parent] at hp
  · intro h ⟨K⟩ adm
    apply (sat_lower K p).mpr
    apply h (.mk (K.restrict S))
    intro t ht
    exact (sat_lower K t).mp (adm t.lower (.inl ⟨t, ht, rfl⟩))

end Silmaril.Proofs.Logic.HOL4
