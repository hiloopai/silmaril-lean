module

public import Silmaril.Logic.Lem.Reconstruction.Files

/-! # Recovery and composition over a registry and world -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Proofs
open Elaboration
variable {t : Surface.Target} {w u v : World} {reg mid out : Registry} {xs ys : List Surface.File}

theorem erase_files (s : Chain reg w xs out v) (h : s.Typed t) : eraseFiles (s.recover h) = s := by
  induction s with
  | nil => rfl
  | cons a rest ih =>
    change Chain.cons (eraseFile (a.recover h.1)) (eraseFiles (rest.recover h.2)) = _
    congr 1
    · exact a.erase_recover h.1
    · exact ih h.2

theorem recover_files (fs : Files t reg w xs out v) :
    (eraseFiles fs).recover (files_typed fs) = fs := by
  induction fs with
  | nil => rfl
  | cons a rest ih =>
    change Files.cons ((eraseFile a).recover (file_typed a)) ((eraseFiles rest).recover _) = _
    congr 1
    · exact recover_file a

theorem typed_append (s : Chain reg w xs mid u) (r : Chain mid u ys out v) :
    (s.append r).Typed t ↔ s.Typed t ∧ r.Typed t := by
  induction s with
  | nil => simp only [Chain.append, Chain.Typed, true_and]
  | cons a more ih =>
    change _ ∧ (more.append r).Typed t ↔ (_ ∧ more.Typed t) ∧ _
    rw [ih, and_assoc]

theorem cut (a : Chain reg w (xs ++ ys) out v) (h : a.Typed t) :
    ∃ mid u, ∃ (l : Chain reg w xs mid u) (r : Chain mid u ys out v),
      l.Typed t ∧ r.Typed t ∧ l.append r = a := by
  induction xs generalizing reg w with
  | nil => exact ⟨reg, w, .nil _ _, a, True.intro, h, rfl⟩
  | cons x xs ih =>
    cases a with
    | cons first tail =>
      obtain ⟨mid, u, l, r, lh, rh, eq⟩ := ih tail h.2
      exact ⟨mid, u, .cons first l, r, ⟨h.1, lh⟩, rh, congrArg (Chain.cons first) eq⟩

theorem erase_append (s : Files t reg w xs mid u) (r : Files t mid u ys out v) :
    eraseFiles (s.append r) = (eraseFiles s).append (eraseFiles r) := by
  induction s with
  | nil => rfl
  | cons a _ ih => exact congrArg (Chain.cons (eraseFile a)) (ih r)

end Silmaril.Logic.Lem.Reconstruction.Proofs
