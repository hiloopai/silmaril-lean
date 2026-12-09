module

public import Silmaril.Semantics.MaurerMachine.Defs
import Silmaril.Proofs.Semantics.MaurerMachine.Regions

/-! State, operation and finite execution laws. -/

public section

namespace Silmaril.Semantics.MaurerMachine

universe u

namespace Word

variable {X L Y K : Type u} (step : L → X → X)

@[simp] theorem run_nil (s : X) : run step [] s = s := rfl

@[simp] theorem run_cons (l : L) (w : List L) (s : X) :
    run step (l :: w) s = run step w (step l s) := rfl

theorem run_append (v w : List L) (s : X) :
    run step (v ++ w) s = run step w (run step v s) := List.foldl_append

theorem map_run (next : K → Y → Y) (f : X → Y) (g : L → K)
    (h : ∀ l s, f (step l s) = next (g l) (f s)) (w : List L) (s : X) :
    f (run step w s) = run next (w.map g) (f s) := by
  induction w generalizing s with
  | nil => rfl
  | cons l w ih => simp only [run_cons, List.map_cons, ih, h]

end Word

namespace Computer

variable (C : Computer.{u}) {Y : Type*}

theorem op_ext {a b : C.Op} (h : ∀ s, C.step a s = C.step b s) : a = b :=
  Subtype.ext (funext h)

@[simp] theorem run_nil (s : C.State) : C.run [] s = s := rfl

@[simp] theorem run_cons (o : C.Op) (w : List C.Op) (s : C.State) :
    C.run (o :: w) s = C.run w (C.step o s) := rfl

theorem run_append (v w : List C.Op) (s : C.State) :
    C.run (v ++ w) s = C.run w (C.run v s) := Word.run_append _ _ _ _

/-- Given a reference state, admissibility amounts to pointwise admissibility
and finite difference from that reference (Bergstra–Middelburg 2005, Prop. 1). -/
theorem mem_iff (s : C.State) (v : C.M → C.B) :
    v ∈ C.S ↔ (∀ m, ∃ t : C.State, t.val m = v m) ∧ {m | s.val m ≠ v m}.Finite :=
  Proofs.Semantics.MaurerMachine.mem_iff C s v

/-- Support is the least set of cells that determines the observation. -/
theorem support_subset_iff (g : C.State → Y) (I : Set C.M) :
    C.support g ⊆ I ↔ ∀ s t, C.Agree I s t → g s = g t :=
  Proofs.Semantics.MaurerMachine.support_subset_iff C g I

theorem support_determines (g : C.State → Y) (s t : C.State)
    (h : C.Agree (C.support g) s t) : g s = g t :=
  Proofs.Semantics.MaurerMachine.support_determines C g s t h

theorem frame (f : C.State → C.State) (s : C.State) {m : C.M}
    (h : m ∉ C.outputRegion f) : (f s).val m = s.val m :=
  Classical.byContradiction fun hn => h ⟨s, hn⟩

theorem outputRegion_subset_iff (f : C.State → C.State) (W : Set C.M) :
    C.outputRegion f ⊆ W ↔ ∀ s m, m ∉ W → (f s).val m = s.val m := by
  refine ⟨fun h s m hm => C.frame f s (fun hx => hm (h hx)), ?_⟩
  rintro h m ⟨s, hn⟩
  exact Classical.byContradiction fun hm => hn (h s m hm)

theorem inputRegion_subset_iff (f : C.State → C.State) (I : Set C.M) :
    C.inputRegion f ⊆ I ↔ ∀ s t, C.Agree I s t → C.Agree (C.outputRegion f) (f s) (f t) :=
  Proofs.Semantics.MaurerMachine.inputRegion_subset_iff C f I

/-- Maurer's input/output theorem, for any transformation of admissible states. -/
theorem input_determines_output (f : C.State → C.State) (s t : C.State)
    (h : C.Agree (C.inputRegion f) s t) : C.Agree (C.outputRegion f) (f s) (f t) :=
  (C.inputRegion_subset_iff f _).1 (fun _ hx => hx) s t h

end Computer

namespace Machine

variable (H : Machine.{u})

theorem reply_spec (a : H.A) (s : H.State) :
    (H.step a s).val (H.cell a) = H.encode (H.reply a s) :=
  (H.reply_valid a (H.step a s)).choose_spec

theorem reply_eq_iff (a : H.A) (s : H.State) (b : Bool) :
    H.reply a s = b ↔ (H.step a s).val (H.cell a) = H.encode b := by
  rw [H.reply_spec, H.encode_injective.eq_iff]

@[simp] theorem replyDecide_eq [DecidableEq H.computer.B] (a : H.A) (s : H.State) :
    H.replyDecide a s = H.reply a s := by
  simp only [replyDecide, ← H.reply_eq_iff]
  cases H.reply a s <;> rfl

@[simp] theorem run_nil (s : H.State) : H.run [] s = s := rfl

@[simp] theorem run_cons (a : H.A) (w : List H.A) (s : H.State) :
    H.run (a :: w) s = H.run w (H.step a s) := rfl

theorem run_append (v w : List H.A) (s : H.State) :
    H.run (v ++ w) s = H.run w (H.run v s) := Word.run_append _ _ _ _

theorem run_eq (w : List H.A) (s : H.State) :
    H.run w s = H.computer.run (w.map H.op) s :=
  Word.map_run H.step H.computer.step id H.op (fun _ _ => rfl) w s

@[simp] theorem replies_length (w : List H.A) (s : H.State) :
    (H.replies w s).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp [replies, ih]

theorem replies_append (v w : List H.A) (s : H.State) :
    H.replies (v ++ w) s = H.replies v s ++ H.replies w (H.run v s) := by
  induction v generalizing s with
  | nil => rfl
  | cons a v ih => simp [replies, ih]

end Machine
end Silmaril.Semantics.MaurerMachine
