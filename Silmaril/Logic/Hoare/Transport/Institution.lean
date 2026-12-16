module

public import Silmaril.Logic.Hoare.Transport.Category
public import Silmaril.Logic.Institution.Morphism
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The institution of implementations of a typed logic

A model of `S` is a refinement `S ⟶ M`. Its satisfaction tests the
translated triple in `M`. Model arrows are commuting triangles of
refinements. The reduct along `f` precomposes with `f`; it keeps the
implementation and every model arrow. This gives an iff even when
`f` does not reflect judgments between the distinguished logics.
-/

@[expose] public section

namespace Silmaril.Logic.Hoare.Transport

open CategoryTheory Institution

universe u v w a b

variable {S T : System.{u, v, w, a, b}}

def room (S : System.{u, v, w, a, b}) : Room where
  Sen := Sentence S
  Mod := Cat.of (Under S)
  Sat M s := (s.map M.hom).Valid

def corridor (f : S ⟶ T) : room S ⟶ room T where
  sen := Sentence.map f
  mod := Under.map f
  sat _ _ := Iff.rfl

def institution : System.{u, v, w, a, b} ⥤ Room where
  obj := room
  map := corridor
  map_id S := Room.hom_ext rfl (Under.mapId_eq S)
  map_comp f g := Room.hom_ext rfl (Under.mapComp_eq f g)

/-- Bundled form for a single universe. The room functor also permits mixed universes. -/
def bundled : Inst := ⟨System.{u, u, u, u, u}, institution⟩

/-- Model reduction composes the typed program and assertion translations. -/
theorem satisfaction (f : S ⟶ T) (M : Under T) (s : Sentence S) :
    (room T).Sat M (s.map f) ↔ (room S).Sat ((Under.map f).obj M) s :=
  (corridor f).sat M s

/-- Further refining an implementation preserves its judgments. -/
theorem model_map {M N : Under S} (k : M ⟶ N) {s : Sentence S}
    (h : (room S).Sat M s) : (room S).Sat N s := by
  change (s.map N.hom).Valid
  rw [← k.w, Sentence.map_comp]
  exact Sentence.Valid.map h k.right

/-- The identity implementation detects validity. Quantifying over
implementations introduces no additional unconditionally valid triples. -/
theorem valid_iff_all (s : Sentence S) : s.Valid ↔ ∀ M : Under S, (room S).Sat M s :=
  ⟨fun h M => h.map M.hom, fun h => h (Under.mk (𝟙 S))⟩

/-- Contrast institutional satisfaction with comparing the two base logics. -/
theorem exact_iff_base (f : S ⟶ T) :
    Exact f ↔ ∀ s : Sentence S, (s.map f).Valid ↔ s.Valid :=
  ⟨fun hf => hf.valid_iff, fun h =>
    ⟨fun {_ _ p c q} => (h ⟨false, p, c, q⟩).mp,
      fun {_ _ p c q} => (h ⟨true, p, c, q⟩).mp⟩⟩

end Silmaril.Logic.Hoare.Transport
