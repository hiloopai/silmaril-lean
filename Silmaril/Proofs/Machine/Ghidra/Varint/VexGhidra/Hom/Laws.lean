module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Step
public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
open Vex

theorem append [DecidableEq α] (g : α → Node) (s : Node → α) (d : Node → β)
    (a b : List α) :
    translate g s d (a ++ b) =
      (translate g s d a).bind fun u => (translate g s d b).map (u ++ ·) := by
  induction a with
  | nil => simp [translate]
  | cons x xs ih =>
    simp only [List.cons_append, translate, ih]
    split <;> cases translate g s d xs <;> cases translate g s d b <;> rfl

private theorem image [DecidableEq α] (g : α → Node) (s : Node → α) (d : Node → β)
    (inv : ∀ x, g (s x) = x) (as : List α) (bs : List β) :
    translate g s d as = some bs ↔
      ∃ xs : List Node, (∀ x ∈ xs, x.valid) ∧ xs.map s = as ∧ xs.map d = bs := by
  constructor
  · induction as generalizing bs with
    | nil => intro h; exact ⟨[], by simp, rfl, Option.some.inj h⟩
    | cons a as ih =>
      simp only [translate]
      split
      · rename_i ok
        cases he : translate g s d as with
        | none => simp
        | some ys =>
          intro h
          obtain ⟨xs,hv,hs,hd⟩ := ih _ he
          exact ⟨g a :: xs, by simpa using And.intro ok.1 hv,
            by simp [ok.2, hs], by simpa [hd] using h⟩
      · simp
  · rintro ⟨xs,h,rfl,rfl⟩
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.forall_mem_cons] at h
      simp [translate, inv, h.1, ih h.2]

theorem forward : toCodec bs = some is ↔ Paired bs is := by
  apply image
  rintro ⟨p,k,a⟩
  cases a <;> rfl

theorem backward : toVex is = some bs ↔ Paired bs is := by
  have inv : ∀ x, guessC x.codec = x := by
    rintro ⟨p,k,a⟩
    cases a <;> rfl
  unfold toVex Paired
  rw [image _ _ _ inv]
  exact exists_congr fun _ => and_congr_right fun _ => and_comm

theorem program (h : Paired bs is) : Program regs bs is := by
  obtain ⟨xs,hv,rfl,rfl⟩ := h
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hv
    exact .cons (node x hv.1) (ih hv.2)
end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
