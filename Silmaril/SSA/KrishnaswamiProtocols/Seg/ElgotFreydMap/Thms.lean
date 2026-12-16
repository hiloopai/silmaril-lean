module

public import Silmaril.SSA.KrishnaswamiProtocols.Seg.ElgotFreyd.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.Cat.FreydMap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/ElgotFreydMap.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# A morphism of complete Elgot monads is a map of their Freyd categories
(notes/concurrent/bridge.md 2.3, Morphisms, (Mo3))

For a morphism `F : M.Hom N` of complete Elgot monads on nominal sets (`Seg/Elgot.lean`):

* `ElgotMonad.Hom.toFreydMap F`: `f ↦ F ∘ f` is a map of the Freyd categories of
  `Seg/ElgotFreyd.lean`.  It is admissible since `F` keeps admissible maps; it keeps `J`,
  composition, the action and copairing since `F` keeps `ret` and `bind`.
* `ElgotMonad.Hom.toFreydMap_dagger`: it keeps `†`.
* `ElgotMonad.Hom.toIndexedMap F`, `toIndexedMap_iter`: so it is a map of the indexed Elgot Freyd
  categories that keeps iteration (`Cat/FreydMap.lean`).

The morphisms in Lean are `Machine.seg`, from the trees with finite support to the segments
(`Seg/SegHom.lean`), and `toRes`, from the trees to the outcomes (`Seg/Res.lean`); each gives
such a map by application.
-/

@[expose] public section

universe a u v w

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Nom

namespace ElgotMonad.Hom

variable {𝔸 : Type a} [DecidableEq 𝔸] {M : ElgotMonad.{a, u, v} 𝔸} {N : ElgotMonad.{a, u, w} 𝔸}
  (F : M.Hom N)

/-- `f ↦ F ∘ f`, on admissible maps. -/
def kmap {A B : NomCat.{a, u} 𝔸} (f : M.KHom A B) : N.KHom A B :=
  ⟨fun x => F.app (f.1 x), F.adm f.2⟩

/-- **A morphism of complete Elgot monads is a map of their Freyd categories.** -/
def toFreydMap : M.toFreyd.Map N.toFreyd where
  fwd f := F.kmap f
  fwd_J u := khom_ext fun x => F.app_ret (u.toFun x)
  fwd_comp f g := khom_ext fun x => F.app_bind (f.1 x) g.2
  fwd_act Δ {A B} f := khom_ext fun (p : Δ.carrier × A.carrier) =>
    (F.app_bind (f.1 p.2) (M.adm_pair p.1)).trans
      (congrArg (N.bind (F.app (f.1 p.2)))
        (funext fun y => F.app_ret ((p.1, y) : Δ.carrier × B.carrier)))
  fwd_copair {A B C} f g := khom_ext fun (z : A.carrier ⊕ B.carrier) => by
    cases z <;> rfl

open Distributive in
/-- It keeps `†`. -/
theorem toFreydMap_dagger {A B : NomCat.{a, u} 𝔸} (f : M.toElgotFreyd.Hom A (B ⊕ₒ A)) :
    F.toFreydMap.fwd (M.toElgotFreyd.dagger f) = N.toElgotFreyd.dagger (F.toFreydMap.fwd f) :=
  khom_ext fun x => F.app_dagger (X := A.carrier) (Y := B.carrier) x f.2

/-- A morphism of complete Elgot monads as a map of their indexed Elgot Freyd categories. -/
def toIndexedMap : M.toIndexed.toIndexedFreyd.Map N.toIndexed.toIndexedFreyd :=
  F.toFreydMap.toIndexed

open Distributive in
/-- It keeps iteration in a context. -/
theorem toIndexedMap_iter {Δ A B : NomCat.{a, u} 𝔸} (g : M.toIndexed.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    F.toIndexedMap.fwd (M.toIndexed.iter g) = N.toIndexed.iter (F.toIndexedMap.fwd g) :=
  Freyd.Map.toIndexed_iter (F := M.toElgotFreyd) (F' := N.toElgotFreyd) F.toFreydMap
    (fun f => F.toFreydMap_dagger f) g

/-- At a point: the map is `F` after the computation. -/
theorem toIndexedMap_apply {Δ A : NomCat.{a, u} 𝔸} (f : M.KHom Δ A) (x : Δ.carrier) :
    (F.toIndexedMap.fwd f : N.KHom Δ A).1 x = F.app (f.1 x) := rfl

end ElgotMonad.Hom

end SSA
