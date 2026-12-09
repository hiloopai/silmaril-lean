module

public import Silmaril.Libc.Ptmalloc.ReusedArena.Defs

/-! Proofs of the publication theorems (`Silmaril.Libc.Ptmalloc.ReusedArena.Thms`). -/

public section

namespace Silmaril.Proofs.Libc.Ptmalloc.ReusedArena

open Silmaril.Libc.Ptmalloc.ReusedArena

theorem publish₁_closed {link : Addr → Addr} {pub : List Addr} {main a : Addr}
    (h : Closed link pub) (fresh : a ∉ pub) : Closed (publish₁ link main a) pub := by
  intro x hx
  have ne : x ≠ a := fun e => fresh (e ▸ hx)
  simp only [publish₁, setLink, ite_eq_right ne]
  exact h x hx

theorem publish₂_closed {link : Addr → Addr} {pub : List Addr} {main a : Addr}
    (h : Closed link pub) (hm : main ∈ pub) (fresh : a ∉ pub) :
    Closed (publish₂ link main a) (a :: pub) := by
  have ne : main ≠ a := fun e => fresh (e ▸ hm)
  intro x hx
  simp only [publish₂, publish₁, setLink]
  by_cases xm : x = main
  · simp [xm]
  · rw [ite_eq_right xm]
    by_cases xa : x = a
    · rw [ite_eq_left xa]
      exact List.mem_cons_of_mem _ (h main hm)
    · rw [ite_eq_right xa]
      rcases List.mem_cons.1 hx with e | hx
      · exact absurd e xa
      · exact List.mem_cons_of_mem _ (h x hx)

theorem publish₂_ring {link : Addr → Addr} {main a : Addr} {rest : List Addr}
    (hr : IsRing link (main :: rest)) (fresh : a ∉ main :: rest) :
    IsRing (publish₂ link main a) (main :: a :: rest) := by
  have nd := hr.nodup
  have am : a ≠ main := fun e => fresh (e ▸ List.mem_cons_self)
  have ar : a ∉ rest := fun m => fresh (List.mem_cons_of_mem _ m)
  have mr : main ∉ rest := (List.nodup_cons.1 nd).1
  refine ⟨List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨ar, (List.nodup_cons.1 nd).2⟩⟩,
    by simp, ?_⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨am.symm, mr⟩
  intro i hi
  simp only [List.length_cons] at hi ⊢
  have l2 : ∀ x, x ≠ main → x ≠ a → publish₂ link main a x = link x := by
    intro x xm xa
    simp [publish₂, publish₁, setLink, xm, xa]
  match i, hi with
  | 0, _ =>
    simp [publish₂, setLink, Nat.mod_eq_of_lt (show 1 < rest.length + 1 + 1 by omega)]
  | 1, _ =>
    have := hr.succ 0 (by simp)
    simp only [List.getElem_cons_zero, List.length_cons, Nat.zero_add] at this
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [show publish₂ link main a a = link main by simp [publish₂, publish₁, setLink, am], this]
    cases rest with
    | nil => simp
    | cons r rest =>
      have e2 : 2 % (rest.length + 1 + 1 + 1) = 2 := Nat.mod_eq_of_lt (by omega)
      have e1 : 1 % (rest.length + 1 + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      simp [e1, e2]
  | j + 2, hj =>
    have hj' : j + 1 < rest.length + 1 := by omega
    have := hr.succ (j + 1) hj'
    have x_ne_m : (main :: rest)[j + 1] ≠ main := by
      intro e
      have := List.Nodup.eq_of_getElem_eq nd hj' (j := 0) (by simp) (by simpa using e)
      omega
    have x_ne_a : (main :: rest)[j + 1] ≠ a := by
      intro e
      exact fresh (e ▸ List.getElem_mem _)
    simp only [List.getElem_cons_succ] at x_ne_m x_ne_a this ⊢
    rw [l2 _ x_ne_m x_ne_a, this]
    simp only [List.length_cons]
    by_cases last : j + 2 = rest.length + 1
    · have e1 : (j + 1 + 1) % (rest.length + 1) = 0 := by rw [last]; exact Nat.mod_self _
      have e2 : (j + 2 + 1) % (rest.length + 1 + 1) = 0 := by
        rw [show j + 2 + 1 = rest.length + 1 + 1 by omega]; exact Nat.mod_self _
      simp [e1, e2]
    · have e1 : (j + 1 + 1) % (rest.length + 1) = j + 2 := Nat.mod_eq_of_lt (by omega)
      have e2 : (j + 2 + 1) % (rest.length + 1 + 1) = j + 3 := Nat.mod_eq_of_lt (by omega)
      simp [e1, e2]

end Silmaril.Proofs.Libc.Ptmalloc.ReusedArena
