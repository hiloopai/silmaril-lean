module

public import Silmaril.Calculi.ForspTypedCategory.Defs
public import Silmaril.Calculi.ForspTyped.Thms

/-! # Typed erasure lands at an instruction boundary -/

namespace Silmaril.Calculi.ForspTypedCategory.Proofs

open CategoryTheory ForspTyped
open Forsp.Reference (Value Prim)
open Partial (Boundary)

variable {Γ Δ : Ctx} {s t : Shape} {A B C : Interface}

private theorem ref_name {x : String} {a : Ty} (r : Ref Γ x a) (h : Valid Γ) :
    x ≠ "quote" := by
  induction r with
  | here => exact fun eq => h.1 (by rw [eq]; exact .head _)
  | there _ _ ih => exact ih h.2

private theorem op_name (o : Op s t) : o.name ≠ "quote" := by
  cases o <;> simp only [Op.name] <;> decide

private def prepend (xs : List Value) (k : Value) : Value :=
  xs.foldr (fun x rest => .pair x rest) k

private theorem spells (p : Code Γ s Δ t) (h : Valid Γ) :
    Valid Δ ∧ ∃ xs : List Value, p.emit = prepend xs ∧
      ∀ ys, Boundary "quote" ys → Boundary "quote" (xs ++ ys) := by
  induction p with
  | skip => exact ⟨h, [], rfl, fun _ hy => hy⟩
  | seq f g ih ig =>
    obtain ⟨valid, xs, hf, bx⟩ := ih h
    obtain ⟨valid', ys, hg, bys⟩ := ig valid
    refine ⟨valid', xs ++ ys, ?_, fun zs hz => ?_⟩
    · funext k
      simp only [Code.emit, hf, hg, prepend, List.foldr_append]
    · rw [List.append_assoc]; exact bx _ (bys _ hz)
  | num n => exact ⟨h, [.data n], rfl, fun _ hy => .word (by simp) hy⟩
  | quote v => exact ⟨h, [.sym "quote", v.erase], rfl, fun _ hy => .quote hy⟩
  | bind key ok =>
    exact ⟨⟨ok, h⟩, [.sym "quote", .sym key, .sym "pop"], rfl,
      fun _ hy => .quote (.word (by simp) hy)⟩
  | @get _ _ key _ _ =>
    exact ⟨h, [.sym "quote", .sym key, .sym "push"], rfl,
      fun _ hy => .quote (.word (by simp) hy)⟩
  | word r _ | call r =>
    exact ⟨h, [.sym _], rfl, fun _ hy => .word (fun eq => ref_name r h (Forsp.Obj.sym.inj eq)) hy⟩
  | op o =>
    exact ⟨h, [.sym o.name], rfl, fun _ hy => .word (fun eq => op_name o (Forsp.Obj.sym.inj eq)) hy⟩
  | thunk block ih =>
    obtain ⟨_, xs, he, _⟩ := ih h
    have ne : block.erase ≠ .sym "quote" := by
      rw [Code.erase, he]
      cases xs <;> simp [prepend]
    exact ⟨h, [block.erase], rfl, fun _ hy => .word ne hy⟩

public theorem valid_output (p : Code Γ s Δ t) (h : Valid Γ) : Valid Δ :=
  (spells p h).1

private theorem spine_prepend (xs : List Value) (k : Value) :
    spine (prepend xs k) = xs ++ spine k := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem presentation (f : Arrow A B) :
    f.emit = prepend f.words ∧ Boundary "quote" f.words := by
  obtain ⟨p, hp, _⟩ := f.realized
  obtain ⟨_, xs, he, hb⟩ := spells p A.valid
  have eq : f.words = xs := by
    simp only [Arrow.words, Arrow.erase, ← hp, he, spine_prepend, spine, List.append_nil]
  rw [eq]
  exact ⟨hp.symm.trans he, by simpa using hb [] .nil⟩

public theorem balanced (f : Arrow A B) : Boundary "quote" f.words :=
  (presentation f).2

public theorem body_eq (f : Arrow A B) : f.erase = .list f.words :=
  congrFun (presentation f).1 .nil

public theorem comp_words (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).words = f.words ++ g.words := by
  change spine (f.emit g.erase) = _
  rw [(presentation f).1, spine_prepend]
  rfl

public theorem emit_inj (f g : Arrow A B) (h : f.erase = g.erase) : f.emit = g.emit := by
  rw [(presentation f).1, (presentation g).1, Arrow.words, Arrow.words, h]

end Silmaril.Calculi.ForspTypedCategory.Proofs
