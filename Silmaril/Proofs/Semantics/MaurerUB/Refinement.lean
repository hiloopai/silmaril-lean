module

public import Silmaril.Semantics.MaurerUB.Refinement.Defs
public import Silmaril.Semantics.MaurerUB.Thms
public import Silmaril.Semantics.MaurerWP.Footprint.Thms

public section

namespace Silmaril.Proofs.Semantics.MaurerUB

open Silmaril.Semantics Silmaril.Semantics.MaurerUB
universe u

variable (H : Machine.{u}) {m n : MaurerWP.Model H.computer.Op H.State}

theorem replies_refine (h : MaurerWP.Submodel m n) {w : List H.A} {s t : H.State}
    (r : (H.withStep m).run w s = some t) :
    (H.withStep n).replies w s = (H.withStep m).replies w s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨x, e, q⟩ := (MaurerWP.run_cons_some ..).mp r
    have e' : (H.withStep n).step a s = some x := h (H.op a) s x e
    change ((H.withStep n).step a s).bind _ = ((H.withStep m).step a s).bind _
    rw [e, e']
    exact congrArg (Option.map (H.read a x :: ·)) (ih q)

theorem lift_table {f : MaurerWP.Model H.A H.State} (h : H.Coherent f) :
    (H.withStep (H.liftTable f)).step = f := by
  funext a
  have e : ∃ b, H.op b = H.op a := ⟨a, rfl⟩
  change H.liftTable f (H.op a) = f a
  rw [Machine.liftTable, dite_eq_left e]
  exact h _ a e.choose_spec

theorem visits_op (w : List H.A) (s : H.State) (o : H.computer.Op) (x : H.State) :
    MaurerWP.Visits H.computer.step (w.map H.op) s o x ↔
      ∃ a, H.op a = o ∧ MaurerWP.Visits H.step w s a x := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
    simp only [List.map_cons, MaurerWP.visits_cons, ih]
    change (H.op b = o ∧ s = x) ∨ (∃ y, H.step b s = some y ∧ _) ↔ _
    constructor
    · rintro (⟨e, r⟩ | ⟨y, e, a, ha, v⟩)
      · exact ⟨b, e, .inl ⟨rfl, r⟩⟩
      · exact ⟨a, ha, .inr ⟨y, e, v⟩⟩
    · rintro ⟨a, ha, ⟨rfl, r⟩ | ⟨y, e, v⟩⟩
      · exact .inl ⟨ha, r⟩
      · exact .inr ⟨y, e, a, ha, v⟩

end Silmaril.Proofs.Semantics.MaurerUB
