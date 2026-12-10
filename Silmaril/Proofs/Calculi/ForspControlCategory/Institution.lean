module

public import Silmaril.Calculi.ForspControlCategory.Institution.Defs

/-! # Independent observations coincide in every exact profile -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Proofs

open CategoryTheory ForspControl Silmaril.Logic.Institution
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Region)
open Silmaril.Isotope.LambdaSSA.Semantics (extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)

variable {α Φ Ψ Ω : Type}

theorem native_reduct (M : Native α Ψ) (f : Φ → Ψ) (r : Region Φ) :
    M.behavior (r.mapInstr f) = (M.reduct f).behavior r :=
  Set.ext fun _ => Eval.mapInstr_iff f (fun _ _ _ _ _ => Iff.rfl)

theorem profile_reduct (M : Profile α Ψ) (f : Φ → Ψ) :
    (M.reduct f).model = M.model.reduct (alphabetMap α f) := by
  unfold Profile.model Profile.reduct ForspCategory.Model.reduct
  rw [alphabetMap_comp]
  rfl

theorem behavior_entry (M : Profile α Φ) (r : Region Φ) :
    M.model.behavior (compileEntry r) = M.native.behavior r := by
  refine Eq.trans ?_ (native_reduct M.base M.names r)
  apply Set.ext
  rintro ⟨⟨x, s⟩, ⟨k, v, t⟩⟩
  change (∃ st out, st = ⟨library, [box x], s⟩ ∧
    ForspCategory.denote rules M.rel (ForspCategory.rename (alphabetMap α M.names) (compileEntry r))
      st out ∧ out = .ok ⟨library, [box (transfer k v)], t⟩) ↔ _
  rw [rename_entry]
  constructor
  · rintro ⟨_, _, rfl, h, rfl⟩
    obtain ⟨l, y, u, run, eq⟩ := (entry_iff M.exact _).mp h
    simp only [Forsp.Store.mk.injEq, List.cons.injEq, box, Forsp.Obj.data.injEq,
      Data.val.injEq, true_and, and_true] at eq
    obtain ⟨h, rfl⟩ := eq
    have h' := congrArg decode h
    simp only [decode_transfer, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact run
  · intro h
    exact ⟨_, _, rfl, (entry_iff (xs := []) M.exact _).mpr ⟨k, v, t, h, rfl⟩, rfl⟩

theorem native_sat (M : Native α Ψ) (f : Φ → Ψ) (φ : Sentence Φ) :
    M.Sat (translate f φ) ↔ (M.reduct f).Sat φ := by
  cases φ <;> simp only [translate, Observational.Sentence.map, Native.Sat,
    Observational.Sentence.Holds, native_reduct] <;> rfl

theorem compile_sat (M : Profile α Φ) (φ : Sentence Φ) :
    M.model.Sat (compileSentence α φ) ↔ M.native.Sat φ := by
  cases φ <;> simp only [compileSentence, Observational.Sentence.map, ForspCategory.Model.Sat,
    Native.Sat, Observational.Sentence.Holds, behavior_entry] <;> rfl

theorem translate_id : translate (id : Φ → Φ) = id := by
  funext φ
  cases φ <;> simp [translate, Observational.Sentence.map]

theorem translate_comp (f : Φ → Ψ) (g : Ψ → Ω) : translate (g ∘ f) = translate g ∘ translate f := by
  funext φ
  cases φ <;> simp [translate, Observational.Sentence.map, Region.mapInstr_comp]

theorem natural (f : Φ → Ψ) :
    compileSentence α ∘ translate f = ForspCategory.translate (alphabetMap α f) ∘ compileSentence α := by
  funext φ
  cases φ <;> simp [translate, compileSentence, ForspCategory.translate, Observational.Sentence.map,
    rename_entry]

end Silmaril.Calculi.ForspControlCategory.Proofs
