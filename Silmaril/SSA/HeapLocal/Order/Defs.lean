module

public import Silmaril.SSA.HeapLocal.Arrows.Defs

/-! # The flat order on partial local computations -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y Z : Obj A}

abbrev K (X Y : Obj A) := Arr true X Y

def zero (X Y : Obj A) : K X Y where
  toFun x := bottom Y (X.fp x)
  map_fp _ := rfl
  map_smul π x := Local.ext (X.fp_smul π x) rfl

/-- Graph of the defined part of an arrow. -/
def Hits (f : K X Y) (x : X) (r : Res A Y) : Prop := (f x).run = .inl r

def Below (f g : K X Y) : Prop := ∀ x r, Hits f x r → Hits g x r

def Increasing (f : ℕ → K X Y) : Prop := ∀ n, Below (f n) (f (n + 1))

/-- The union of the graphs. This characterizes suprema of increasing sequences. -/
def UnionGraph (f : ℕ → K X Y) (g : K X Y) : Prop :=
  ∀ x r, Hits g x r ↔ ∃ n, Hits (f n) x r

theorem below_refl (f : K X Y) : Below f f := fun _ _ h => h

theorem Below.trans {f g k : K X Y} (h : Below f g) (e : Below g k) : Below f k :=
  fun x r hx => e x r (h x r hx)

theorem zero_below (f : K X Y) : Below (zero X Y) f := fun _ _ h => by cases h

theorem Increasing.le {f : ℕ → K X Y} (hf : Increasing f) {n m : ℕ} (h : n ≤ m) : Below (f n) (f m) := by
  induction m, h using Nat.le_induction with
  | base => exact below_refl _
  | succ m _ ih => exact ih.trans (hf m)

theorem UnionGraph.upper {f : ℕ → K X Y} {g : K X Y} (h : UnionGraph f g) (n : ℕ) : Below (f n) g :=
  fun x r hx => (h x r).2 ⟨n, hx⟩

theorem UnionGraph.least {f : ℕ → K X Y} {g k : K X Y} (h : UnionGraph f g)
    (hk : ∀ n, Below (f n) k) : Below g k :=
  fun x r hx => ((h x r).1 hx).elim fun n e => hk n x r e

theorem below_copair {f f' : K X Z} {g g' : K Y Z} (hf : Below f f') (hg : Below g g') :
    Below (copair f g) (copair f' g') :=
  fun z => by cases z with | inl x => exact hf x | inr y => exact hg y

theorem UnionGraph.copair {f : ℕ → K X Z} {g : ℕ → K Y Z} {p : K X Z} {q : K Y Z}
    (hf : UnionGraph f p) (hg : UnionGraph g q) : UnionGraph (fun n => copair (f n) (g n)) (copair p q) :=
  fun z => by cases z with | inl x => exact hf x | inr y => exact hg y

theorem UnionGraph.const (f : K X Y) : UnionGraph (fun _ => f) f :=
  fun _ _ => ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

theorem UnionGraph.pre {f : ℕ → K Y Z} {p : K Y Z} (hf : UnionGraph f p) (u : Hom X Y) :
    UnionGraph (fun n => u.comp (f n)) (u.comp p) :=
  fun x r => hf (u x) r

/-- Select the first defined approximation at this input, or bottom if there is none. -/
noncomputable def limitAt (f : ℕ → K X Y) (x : X) : T true Y :=
  open Classical in
  if h : ∃ n, ∃ r, Hits (f n) x r then f (Nat.find h) x else bottom Y (X.fp x)

end Silmaril.SSA.HeapLocal
