module

public import Silmaril.SSA.RestrictiveExits.Uniform.Defs

/-! Finite walks with a bit recording whether the scheduler was consulted. -/

@[expose] public section
namespace SSA.HeapTest

variable {X Y Z : Type}

@[ext] structure Ans (X : Type) where
  out : Bool → X → Prop
  mark : Prop

namespace Ans

def ret (x : X) : Ans X := ⟨fun b y => b = false ∧ y = x, False⟩

def bind (a : Ans X) (f : X → Ans Y) : Ans Y :=
  ⟨fun b y => ∃ c d x, a.out c x ∧ (f x).out d y ∧ b = (c || d),
    a.mark ∨ ∃ c x, a.out c x ∧ (f x).mark⟩

@[simp] theorem ret_bind (x : X) (f : X → Ans Y) : (ret x).bind f = f x := by
  ext <;> simp [ret, bind, -Bool.exists_bool]

@[simp] theorem bind_ret (a : Ans X) : a.bind ret = a := by ext <;> simp [ret, bind]

theorem assoc (a : Ans X) (f : X → Ans Y) (g : Y → Ans Z) :
    (a.bind f).bind g = a.bind (fun x => (f x).bind g) := by
  ext
  · constructor
    · rintro ⟨_, e, y, ⟨c, d, x, h, i, rfl⟩, j, rfl⟩
      exact ⟨c, d || e, x, h, ⟨d, e, y, i, j, rfl⟩, Bool.or_assoc ..⟩
    · rintro ⟨c, _, x, h, ⟨d, e, y, i, j, rfl⟩, rfl⟩
      exact ⟨c || d, e, y, ⟨c, d, x, h, i, rfl⟩, j, (Bool.or_assoc ..).symm⟩
  · constructor
    · rintro ((h | ⟨c, x, h, i⟩) | ⟨_, y, ⟨c, d, x, h, i, _⟩, j⟩)
      · exact .inl h
      · exact .inr ⟨c, x, h, .inl i⟩
      · exact .inr ⟨c, x, h, .inr ⟨d, y, i, j⟩⟩
    · rintro (h | ⟨c, x, h, i | ⟨d, y, i, j⟩⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨c, x, h, i⟩)
      · exact .inr ⟨_, y, ⟨c, d, x, h, i, rfl⟩, j⟩

theorem congrBind {a : Ans X} {f g : X → Ans Y} (h : ∀ b x, a.out b x → f x = g x) :
    a.bind f = a.bind g := by
  ext <;> simp only [bind] <;> grind

def map (f : X → Y) (a : Ans X) : Ans Y := a.bind (ret ∘ f)

@[simp] theorem map_out {f : X → Y} {a : Ans X} {b y} :
    (a.map f).out b y ↔ ∃ x, a.out b x ∧ f x = y := by cases b <;> simp [map, bind, ret, eq_comm]

@[simp] theorem map_mark {f : X → Y} {a : Ans X} : (a.map f).mark ↔ a.mark := by
  simp [map, bind, ret]

@[simp] theorem map_bind (a : Ans X) (f : X → Y) (g : Y → Ans Z) :
    (a.map f).bind g = a.bind (fun x => g (f x)) := by simp [map, assoc]

end Ans

abbrev Edges (X : Type) := X → Bool → X → Prop

inductive Walk (r : Edges X) : Edges X
  | nil {x} : Walk r x false x
  | cons {x y z b c} : r x b y → Walk r y c z → Walk r x (b || c) z

variable {r s : Edges X} {x y z : X} {b c : Bool}

theorem Walk.single (h : r x b y) : Walk r x b y := by
  simpa using Walk.cons h .nil

theorem Walk.append (p : Walk r x b y) (q : Walk r y c z) : Walk r x (b || c) z := by
  induction p with
  | nil => exact q
  | cons h _ ih => rw [Bool.or_assoc]; exact .cons h (ih q)

theorem Walk.expand (p : Walk r x b y) (h : ∀ x b y, r x b y → Walk s x b y) : Walk s x b y := by
  induction p with
  | nil => exact .nil
  | cons a _ ih => exact (h _ _ _ a).append ih

/-- Infinite feedback in which scheduler events recur. -/
def Recur (r : Edges X) (x : X) : Prop :=
  ∃ P : X → Prop, P x ∧ ∀ y, P y → ∃ z, Walk r y true z ∧ P z

theorem Recur.step (h : Recur r x) : ∃ z, Walk r x true z ∧ Recur r z := by
  obtain ⟨P, i, j⟩ := h
  obtain ⟨z, k, l⟩ := j x i
  exact ⟨z, k, P, l, j⟩

theorem Recur.pre (h : Recur r y) (p : Walk r x b y) : Recur r x := by
  refine ⟨fun z => z = x ∨ Recur r z, .inl rfl, ?_⟩
  rintro _ (rfl | i)
  · obtain ⟨w, q, k⟩ := h.step
    exact ⟨w, by simpa using p.append q, .inr k⟩
  · obtain ⟨w, q, k⟩ := i.step
    exact ⟨w, q, .inr k⟩

theorem Recur.next (h : Recur r x) : ∃ b y, r x b y ∧ Recur r y := by
  obtain ⟨z, p, i⟩ := h.step
  generalize e : true = c at p
  cases p with
  | nil => cases e
  | cons a q => exact ⟨_, _, a, i.pre q⟩

theorem Recur.expand (h : Recur r x) (f : ∀ x b y, r x b y → Walk s x b y) : Recur s x := by
  refine ⟨Recur r, h, ?_⟩
  intro y i
  obtain ⟨z, p, j⟩ := i.step
  exact ⟨z, p.expand f, j⟩

end SSA.HeapTest
