module

public import Silmaril.Logic.Hoare.Fragment.Behavior
import Silmaril.Proofs.Logic.Hoare.Fragment.Behavior

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment


universe u

namespace Behavior
variable {X Y Z E : Type u}

@[simp] theorem bind_done (m : Behavior X) : m.bind done = m :=
  Proofs.bind_done m

theorem bind_assoc (m : Behavior X) (k : X → Behavior Y) (g : Y → Behavior Z) :
    (m.bind k).bind g = m.bind (fun x => (k x).bind g) :=
  Proofs.bind_assoc m k g

theorem all_bind (m : Behavior X) (k : X → Behavior Y) (f n : Prop) (Q : Y → Prop) :
    (m.bind k).all f n Q ↔ m.all f n (fun x => (k x).all f n Q) :=
  Proofs.all_bind m k f n Q

theorem all_mono (m : Behavior X) (f n : Prop) {Q R : X → Prop}
    (h : ∀ x, Q x → R x) : m.all f n Q → m.all f n R :=
  Proofs.all_mono m f n h

theorem total_iff (m : Behavior X) (Q : X → Prop) :
    m.total Q ↔ m.liberal Q ∧ m.progress :=
  Proofs.total_iff m Q

theorem total_has_exit (m : Behavior X) {Q : X → Prop} (h : m.total Q) :
    ∃ x, some (.returned x) ∈ m.val.run ∧ Q x :=
  Proofs.total_has_exit m h

/-- An early exit carries its entire payload past the next fragment. -/
def route (k : X → Behavior (Y ⊕ E)) : X ⊕ E → Behavior (Y ⊕ E) :=
  Sum.elim k (fun e => done (.inr e))

def andThen (m : Behavior (X ⊕ E)) (k : X → Behavior (Y ⊕ E)) : Behavior (Y ⊕ E) :=
  m.bind (route k)

@[simp] theorem fallthrough (x : X) (k : X → Behavior (Y ⊕ E)) :
    (done (.inl x)).andThen k = k x := done_bind _ _

@[simp] theorem escape (e : E) (k : X → Behavior (Y ⊕ E)) :
    (done (.inr e)).andThen k = done (.inr e) := done_bind _ _

@[simp] theorem andThen_skip (m : Behavior (X ⊕ E)) :
    m.andThen (fun x => done (.inl x)) = m := by
  have e : route (E := E) (fun x : X => done (.inl x)) = done := by funext z; cases z <;> rfl
  rw [andThen, e, bind_done]

theorem andThen_assoc (m : Behavior (X ⊕ E)) (k : X → Behavior (Y ⊕ E))
    (g : Y → Behavior (Z ⊕ E)) :
    (m.andThen k).andThen g = m.andThen (fun x => (k x).andThen g) := by
  rw [andThen, andThen, bind_assoc]
  exact congrArg m.bind (funext fun z => by cases z <;> first | rfl | exact done_bind _ _)

/-- Backwards propagation uses the sequel at normal states and keeps
the original final postcondition for early exits. -/
def before (k : X → Behavior (Y ⊕ E)) (f n : Prop) (Q : Y ⊕ E → Prop) : X ⊕ E → Prop :=
  Sum.elim (fun x => (k x).all f n Q) (fun e => Q (.inr e))

theorem all_andThen (m : Behavior (X ⊕ E)) (k : X → Behavior (Y ⊕ E)) (f n : Prop)
    (Q : Y ⊕ E → Prop) : (m.andThen k).all f n Q ↔ m.all f n (before k f n Q) := by
  have e : (fun y => (route k y).all f n Q) = before k f n Q :=
    funext fun y => by cases y <;> first | rfl | exact propext (all_done _ _ _ _)
  rw [andThen, all_bind, e]

/-- Reconnect a family of named exits, whose argument types may differ.
Plain sequencing instead propagates every named exit unchanged. -/
def bindExit {K : Type u} {V : K → Type u} (m : Behavior (X ⊕ Sigma V))
    (k : X → Behavior Y) (g : ∀ e, V e → Behavior Y) : Behavior Y :=
  m.bind (Sum.elim k (fun z => g z.1 z.2))

/-- Use the same heterogeneous family for postconditions. -/
def exitPost {K : Type u} {V : K → Type u} (q : X → Prop) (r : ∀ e, V e → Prop) :
    X ⊕ Sigma V → Prop :=
  Sum.elim q (fun z => r z.1 z.2)

theorem all_bindExit {K : Type u} {V : K → Type u} (m : Behavior (X ⊕ Sigma V))
    (k : X → Behavior Y) (g : ∀ e, V e → Behavior Y) (f n : Prop) (Q : Y → Prop) :
    (m.bindExit k g).all f n Q ↔
      m.all f n (exitPost (fun x => (k x).all f n Q) (fun e v => (g e v).all f n Q)) := by
  rw [bindExit, all_bind]
  apply iff_of_eq
  exact congrArg (m.all f n) (funext fun z => by cases z <;> rfl)

end Behavior

end Silmaril.Logic.Hoare.Fragment
