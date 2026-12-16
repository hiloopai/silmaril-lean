module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Group

/-! Productive iteration obeys unfolding, parameter naturality and diagonal. -/

@[expose] public section
namespace SSA.HeapTest

open Ans

variable {X Y Z : Type}

def paths (a : Prop) (r : Edges X) (x : X) : Ans X :=
  ⟨Walk r x, a ∧ Recur r x⟩

private theorem group (a : Prop) (r s : Edges X) (x : X) :
    paths a (either r s) x = (paths a (chunk r s) x).bind (paths a r) := by
  ext
  · exact ⟨Walk.group, fun ⟨_, _, _, u, v, e⟩ => e ▸ (u.expand expandChunk).append v.inner⟩
  · constructor
    · rintro ⟨h, j⟩
      rcases recur_group j with ⟨b, y, p, i⟩ | i
      · exact .inr ⟨b, y, p, h, i⟩
      · exact .inl ⟨h, i⟩
    · rintro (⟨h, i⟩ | ⟨_, _, p, h, i⟩)
      · exact ⟨h, i.expand expandChunk⟩
      · exact ⟨h, (i.expand (fun _ _ _ e => .single (.inl e))).pre (Walk.expand p expandChunk)⟩

def back (f : X → Ans (Y ⊕ X)) : Edges X := fun x b y => (f x).out b (.inr y)

def done (f : X → Ans (Y ⊕ X)) (x : X) : Ans Y :=
  ⟨fun b y => (f x).out b (.inl y), (f x).mark⟩

def iter (a : Prop) (f : X → Ans (Y ⊕ X)) (x : X) : Ans Y :=
  (paths a (back f) x).bind (done f)

theorem unfold_iter (a : Prop) (f : X → Ans (Y ⊕ X)) (x : X) :
    iter a f x = (f x).bind (Sum.elim ret (iter a f)) := by
  ext
  · constructor
    · rintro ⟨c, d, y, p, h, rfl⟩
      cases p with
      | nil => exact ⟨d, false, .inl _, h, ⟨rfl, rfl⟩, by simp⟩
      | cons u v => exact ⟨_, _, .inr _, u, ⟨_, _, _, v, h, rfl⟩, Bool.or_assoc ..⟩
    · rintro ⟨c, d, i|i, h, j, rfl⟩
      · obtain ⟨rfl, rfl⟩ := j
        exact ⟨_, _, _, .nil, h, by simp⟩
      · obtain ⟨_, _, _, p, k, rfl⟩ := j
        exact ⟨_, _, _, .cons h p, k, (Bool.or_assoc ..).symm⟩
  · constructor
    · rintro (⟨h, i⟩ | ⟨b, y, p, h⟩)
      · obtain ⟨_, _, j, k⟩ := i.next
        exact .inr ⟨_, _, j, .inl ⟨h, k⟩⟩
      · cases p with
        | nil => exact .inl h
        | cons u v => exact .inr ⟨_, _, u, .inr ⟨_, _, v, h⟩⟩
    · rintro (h | ⟨b, i|i, h, j⟩)
      · exact .inr ⟨_, _, .nil, h⟩
      · exact j.elim
      · rcases j with ⟨k, l⟩ | ⟨_, _, p, k⟩
        · exact .inl ⟨k, l.pre (.single h)⟩
        · exact .inr ⟨_, _, .cons h p, k⟩

def left (g : Y → Ans Z) : Y ⊕ X → Ans (Z ⊕ X) :=
  Sum.elim (fun y => (g y).map .inl) (ret ∘ .inr)

theorem natural (a : Prop) (f : X → Ans (Y ⊕ X)) (g : Y → Ans Z) (x : X) :
    iter a (fun i => (f i).bind (left g)) x = (iter a f x).bind g := by
  let F := fun i => (f i).bind (left g)
  have e : back F = back f := by
    ext
    simp [back, F, Ans.bind, left, ret, -Bool.exists_bool, Sum.exists]
  have h : done F = fun i => (done f i).bind g := by
    ext <;> simp [done, F, Ans.bind, left, ret, -Bool.exists_bool, Sum.exists]
  change iter a F x = _
  rw [iter, e, h, iter, assoc]

def fold : (Y ⊕ X) ⊕ X → Y ⊕ X := Sum.elim id .inr

theorem diagonal (a : Prop) (f : X → Ans ((Y ⊕ X) ⊕ X)) (x : X) :
    iter a (iter a f) x = iter a (fun y => (f y).map fold) x := by
  let F := fun y => (f y).map fold
  have e : back F = either (back f) (back (done f)) := by
    ext
    simp [back, F, fold, Sum.exists, either, done, or_comm]
  have h : done F = done (done f) := by
    ext <;> simp [done, F, fold, Sum.exists]
  have j : back (iter a f) = chunk (back f) (back (done f)) := rfl
  have k : done (iter a f) = fun x => (paths a (back f) x).bind (done (done f)) := rfl
  change _ = iter a F x
  rw [iter, j, k, iter, e, h, group, assoc]

end SSA.HeapTest
