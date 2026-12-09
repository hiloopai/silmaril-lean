module

public import Silmaril.Machine.BPF.BTF.Wire

public section

namespace Silmaril.Proofs.Machine.BPF.BTF
open Silmaril.Machine.BPF.BTF Wire

theorem many {σ α : Type} (put : α → List σ) (get : Reader σ α)
    (xs : List α) (tail : List σ)
    (h : ∀ a ∈ xs, ∀ t, get (put a ++ t) = some (a, t)) :
    readMany get xs.length (xs.flatMap put ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [readMany, List.append_assoc, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem allRecords {α : Type} (put : α → Words) (get : Reader Nat α)
    (xs : List α) (fuel : Nat)
    (h : ∀ a ∈ xs, ∀ t, get (put a ++ t) = some (a, t))
    (pos : ∀ a, put a ≠ []) (enough : (xs.flatMap put).length ≤ fuel) :
    readAll get fuel (xs.flatMap put) = some xs := by
  induction xs generalizing fuel with
  | nil => simp [readAll]
  | cons a xs ih =>
    cases he : put a with
    | nil => exact False.elim (pos a he)
    | cons b bs =>
      simp only [List.flatMap_cons, he, List.length_append, List.length_cons] at enough
      cases fuel with
      | zero => omega
      | succ fuel =>
        have ha := h a (by simp) (xs.flatMap put)
        simp only [he, List.cons_append] at ha
        have ht := ih fuel (fun c hc => h c (by simp [hc])) (by omega)
        simp [he, readAll, ha, ht]

theorem word (e : Endian) (w : Nat) (tail : Bytes) (h : w < 0x100000000) :
    getWord e (putWord e w ++ tail) = some (w, tail) := by
  cases e <;> simp [putWord, getWord, joinWord] <;> omega

theorem words (e : Endian) (ws : Words) (tail : Bytes) (h : wordsFit ws) :
    readMany (getWord e) ws.length (putWords e ws ++ tail) = some (ws, tail) := by
  simp only [wordsFit, List.all_eq_true, decide_eq_true_eq] at h
  exact many _ _ _ _ (fun w hw t => word e w t (h w hw))

theorem pre (e : Endian) (tail : Bytes) :
    getPreamble (preamble e ++ tail) = some (e, tail) := by cases e <;> rfl

end Silmaril.Proofs.Machine.BPF.BTF
