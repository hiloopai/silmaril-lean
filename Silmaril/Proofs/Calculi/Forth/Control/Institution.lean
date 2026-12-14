module

public import Silmaril.Calculi.Forth.Control.Institution.Defs
public import Silmaril.Calculi.Forth.Control.Category.Thms

/-! # Compare the independent SSA and Forth judgments -/

public section
namespace Silmaril.Calculi.Forth.Control.Proofs

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.Isotope.LambdaSSA (Region)
open ForspControlCategory (Entries sourceRel)

variable {α Φ Ψ : Type} {m n : Nat}

theorem model_reduct (M : Profile α Ψ) (f : Φ → Ψ) :
    (M.reduct f).model = M.model.reduct (alphabetMap α f) := by
  unfold Profile.model Profile.reduct Institution.Model.reduct
  rw [alphabetMap_comp]
  rfl

theorem natural (f : Φ → Ψ) :
    compileSentence α ∘ ForspControlCategory.translate f =
      Institution.translate (alphabetMap α f) ∘ compileSentence α := by
  funext φ
  cases φ <;> simp [compileSentence, ForspControlCategory.translate, Institution.translate,
    Observational.Sentence.map, rename_entry]

variable (M : Profile α Φ)

theorem behavior_entry (r : Region Φ) :
    M.model.behavior (entries α) (entry r) = M.native.behavior r := by
  apply Set.ext
  rintro ⟨⟨x, s⟩, k, y, t⟩
  change M.target.base.W at s t
  change Effects.Exec rules M.target.rel (.start (Alphabet.mapCode (alphabetMap α M.names) (entry r))
    [.val x] s) (.ok ⟨[.jump k y], t⟩) ↔ _
  rw [rename_entry, entry_at M.target.exact]
  exact Isotope.LambdaSSA.Semantics.Region.Eval.mapInstr_iff M.names (fun _ _ _ _ _ => Iff.rfl)

theorem satisfaction (φ : ForspControlCategory.Sentence Φ) :
    M.model.Sat (entries α) (compileSentence α φ) ↔ M.native.Sat φ := by
  cases φ <;> simp only [compileSentence, Institution.Model.Sat, Observational.Sentence.map,
    Observational.Sentence.Holds, ForspControlCategory.Native.Sat, behavior_entry] <;> rfl

theorem behavior_compile (a : Entries Φ m) :
    M.model.behavior (ports α m n) (compile a) = (sourceRel M.native.input M.native.instr a n).rel := by
  apply Set.ext
  rintro ⟨⟨i, x, s⟩, j, y, t⟩
  change M.target.base.W at s t
  change Effects.Exec rules M.target.rel (.start (Alphabet.mapCode (alphabetMap α M.names) (compile a))
    [.jump i.val x] s) (.ok ⟨[.jump j.val y], t⟩) ↔ _
  rw [rename_compile, compile_at M.target.exact _ i]
  exact Isotope.LambdaSSA.Semantics.Region.Eval.mapInstr_iff M.names (fun _ _ _ _ _ => Iff.rfl)

variable {a : Entries Φ m} {b : Entries Φ n} {l : Nat}
open ForspControlCategory (Bounded link)

theorem realizes_compile (h : Bounded M.native.input M.native.instr a n) :
    Realizes M.target.rel (Alphabet.mapCode M.model.names (compile a))
      (sourceRel M.native.input M.native.instr a n) := by
  let a' := fun i => (a i).mapInstr M.names
  have bound : Bounded M.target.base.input M.target.base.instr a' n :=
    fun i x s k y t ev => h i x s k y t
      ((Isotope.LambdaSSA.Semantics.Region.Eval.mapInstr_iff M.names (fun _ _ _ _ _ => Iff.rfl)).mp ev)
  have ok := Control.compile_realizes M.target.exact bound
  have eq : targetRel M.target.rel (Alphabet.mapCode M.model.names (compile a)) m n =
      sourceRel M.native.input M.native.instr a n := RelCat.Hom.ext _ _ (behavior_compile M a)
  rw [← eq]
  change Realizes M.target.rel (Alphabet.mapCode (alphabetMap α M.names) (compile a))
    (targetRel M.target.rel (Alphabet.mapCode (alphabetMap α M.names) (compile a)) m n)
  rw [rename_compile, ok.eq]
  exact ok

theorem link_eq (ha : Bounded M.native.input M.native.instr a n)
    (hb : Bounded M.native.input M.native.instr b l) :
    M.model.Sat (ports α m l) (.eq (compile (link a b)) (compile a ++ compile b)) := by
  change M.model.behavior (ports α m l) _ = _
  rw [behavior_compile M, ForspControlCategory.source_link ha]
  change _ = (targetRel M.target.rel (Alphabet.mapCode M.model.names (compile a ++ compile b)) m l).rel
  rw [Alphabet.mapCode_append]
  exact congrArg (fun f => f.rel) ((realizes_compile M ha).append (realizes_compile M hb)).eq.symm

end Silmaril.Calculi.Forth.Control.Proofs
