module

public import Silmaril.Prelude.ValueFamily.Algebra.Thms
public import Silmaril.Prelude.ValueFamily.Transport

/-! Compatibility with the core reindexing and carrier equivalences. -/

@[expose] public section
namespace Silmaril.ValueFamily

variable {A B : Type _} (F : A) (G : B) [Family.{_,0,0} F] [Family.{_,0,0} G]

def Pair.tupleEquiv : Tuple (Pair F G) ≃ Tuple F × Tuple G :=
  ⟨Pair.split, Pair.join, Pair.join_split, Pair.split_join⟩

def Pair.payloadEquiv : Payload (Pair F G) ≃ Payload F ⊕ Payload G where
  toFun
    | ⟨.inl s, x⟩ => .inl ⟨s, x⟩
    | ⟨.inr t, y⟩ => .inr ⟨t, y⟩
  invFun
    | .inl x => ⟨.inl x.1, x.2⟩
    | .inr y => ⟨.inr y.1, y.2⟩
  left_inv := by rintro ⟨s | t, v⟩ <;> rfl
  right_inv := by rintro (x | y) <;> rfl

variable {F G} {C D : Type _} {H : C} {K : D} [Family.{_,0,0} H] [Family.{_,0,0} K]

theorem push_pair (f : Push F G) (g : Push H K) (x : Payload (Pair F H)) :
    Pair.payloadEquiv G K (push (f.pair g) x) =
      Sum.map (push f) (push g) (Pair.payloadEquiv F H x) := by
  rcases x with ⟨s | t, v⟩ <;> rfl

def Reindex.toPush (e : Reindex F G) : Push F G :=
  Map.of e.tags fun t => (e.values t).toFun

def Reindex.toPull (e : Reindex F G) : Pull F G :=
  Map.of e.tags fun t => (e.values t).invFun

@[simp] theorem Reindex.toPush_refl : (Reindex.refl F).toPush = Map.id .push F := rfl
@[simp] theorem Reindex.toPull_refl : (Reindex.refl F).toPull = Map.id .pull F := rfl

theorem Reindex.toPush_trans (e : Reindex F G) (f : Reindex G H) :
    (e.trans f).toPush = f.toPush.comp e.toPush := rfl

theorem Reindex.toPull_trans (e : Reindex F G) (f : Reindex G H) :
    (e.trans f).toPull = f.toPull.comp e.toPull := rfl

theorem Reindex.push_eq (e : Reindex F G) (x : Payload F) :
    push e.toPush x = e.payloads x := rfl

theorem Reindex.pull_eq (e : Reindex F G) (x : Tuple G) :
    pull e.toPull x = e.tuples.symm x := rfl

end Silmaril.ValueFamily
