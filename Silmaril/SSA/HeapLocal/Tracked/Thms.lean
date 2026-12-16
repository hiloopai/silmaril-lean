module

public import Silmaril.SSA.HeapLocal.Tracked.Defs

/-! # Strong set-valued state on predicates, heap note §5.4 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Predicate

open _root_.SSA CategoryTheory
variable {W : Type} [SepAlg W] {X Y Z : Object W}

@[implicit_reducible] def T₁ (X : Object W) : Object W :=
  ⟨Prog W X, fun c => wp c X.holds⟩

def unit₁ (X : Object W) : Tracked X (T₁ X) := ⟨ret, wp_ret X.holds⟩

def extend₁ (f : Tracked X (T₁ Y)) : Tracked (T₁ X) (T₁ Y) :=
  ⟨fun c => bind c f, fun c => wp_bind c f _ _ f.track⟩

def triple (W : Type) [SepAlg W] : Calco2019.KleisliTriple (Object W) where
  obj := T₁
  unit := unit₁
  extend := extend₁
  unit_extend f := Tracked.ext fun x => ret_bind x f.app
  extend_unit _ := Tracked.ext bind_ret
  extend_comp f g := Tracked.ext fun c => bind_assoc c f.app g.app

def strength (X Y : Object W) : Tracked (pairObj X (T₁ Y)) (T₁ (pairObj X Y)) :=
  ⟨fun p => keep p.1 p.2, fun p => wp_keep p.2 _ _ p.1⟩

/-- The comparison monad on ordinary predicates valued in sets of resources. -/
def strongMonad (W : Type) [SepAlg W] : _root_.SSA.StrongMonad (Object W) where
  toMonad := (triple W).monad
  str := strength
  str_naturality f g := Tracked.ext fun p => (keep_natural f.app g.app p.1 p.2).symm
  str_leftUnitor _ := Tracked.ext fun p => keep_unitor p.2
  str_associator _ _ _ := Tracked.ext fun p => keep_assoc p.1.1 p.1.2 p.2
  str_eta _ _ := Tracked.ext fun p => keep_ret p.1 p.2
  str_mu X Y := by
    erw [(triple W).monad_extend (strength X Y)]
    exact Tracked.ext fun p => keep_bind p.1 p.2 id

end Silmaril.SSA.HeapLocal.Predicate
