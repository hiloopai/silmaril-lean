module

public import Silmaril.Semantics.MaurerUB.Defs
public import Silmaril.Semantics.MaurerWP.Thms

public section

namespace Silmaril.Proofs.Semantics.MaurerUB

open Silmaril.Semantics Silmaril.Semantics.MaurerUB

universe u

theorem map_run {A B X Y : Type u} (m : MaurerWP.Model A X) (n : MaurerWP.Model B Y)
    (f : X → Y) (g : A → B) (h : ∀ a s, (m a s).map f = n (g a) (f s))
    (w : List A) (s : X) :
    (MaurerWP.run m w s).map f = MaurerWP.run n (w.map g) (f s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, MaurerWP.run_cons, MaurerWP.run_cons, ← h]
    cases m a s with
    | none => rfl
    | some t => exact ih t

variable (H : Machine.{u})

theorem replies_none_iff (w : List H.A) (s : H.State) :
    H.replies w s = none ↔ H.run w s = none := by
  induction w generalizing s with
  | nil => simp [Machine.replies, Machine.run]
  | cons a w ih =>
    cases e : H.step a s <;> simp [Machine.replies, Machine.run, MaurerWP.run_cons, e, ih]

theorem replies_append (v w : List H.A) (s t : H.State) (h : H.run v s = some t) :
    H.replies (v ++ w) s =
      (H.replies v s).bind (fun bs => (H.replies w t).map (bs ++ ·)) := by
  induction v generalizing s with
  | nil =>
    have : s = t := Option.some.inj h
    subst s
    simp [Machine.replies]
  | cons a v ih =>
    obtain ⟨x, e, r⟩ := (MaurerWP.run_cons_some ..).mp h
    simp only [List.cons_append, Machine.replies, e, Option.bind_some, ih x r]
    cases H.replies v x <;> cases H.replies w t <;> rfl

end Silmaril.Proofs.Semantics.MaurerUB
