module

public import Silmaril.Logic.Halting.Thms
public import Silmaril.Logic.Institution.Morphism
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Institutions of halting problems

The generic institution renames problems and reindexes their witness families. A model
family fixes a collection of computation semantics. Its signatures name problems in
that family, so different names can refer to the same program and input. A translation
between model families additionally needs evidence about the computations themselves.
-/

@[expose] public section

namespace Silmaril.Logic.Halting

open CategoryTheory Silmaril.Logic.Institution

universe u v w

/-- Change of problem names in the core halting room. -/
def corridor {P Q : Type u} (f : P → Q) : room.{u, v} P ⟶ room.{u, v} Q :=
  ⟨Sentence.map f, Discrete.functor fun C => Discrete.mk (C.reduct f),
    fun C φ => Sentence.sat_map f C.as φ⟩

/-- Types of problems are signatures, with ordinary functions as signature maps. -/
def toRooms : Type u ⥤ Room.{u, max u (v + 1), max u (v + 1)} where
  obj := room.{u, v}
  map f := corridor.{u, v} f
  map_id _ := Room.hom_ext (funext fun φ => by cases φ <;> rfl)
    (Discrete.functor_ext fun _ => rfl)
  map_comp _ _ := Room.hom_ext (funext fun φ => by cases φ <;> rfl)
    (Discrete.functor_ext fun _ => rfl)

/-- The institution of all computation models on a signature. -/
def institution : Inst.{u + 1, u, u, max u (v + 1), max u (v + 1)} :=
  ⟨Type u, toRooms.{u, v}⟩

/-- A family of models, each interpreting the same native problem type. Models may carry
an evaluation profile or environment. A problem can contain dependent data such as the
typed arguments of a selected program export. -/
structure ModelFamily : Type (u + 1) where
  Problem : Type u
  Model : Type
  computation : Model → Computation.{u, 0} Problem

namespace ModelFamily

/-- Use one specified computation semantics. -/
def single {P : Type u} (C : Computation.{u, 0} P) : ModelFamily.{u} :=
  ⟨P, Unit, fun _ => C⟩

/-- Lift a problem type to a shared universe while keeping the models and witnesses.
For example a CSLib machine packages its state type, so its problem type lives
one universe above the type of lambda terms. -/
def lift (F : ModelFamily.{u}) : ModelFamily.{max u w} :=
  ⟨ULift.{w} F.Problem, F.Model, fun M => (F.computation M).reduct ULift.down⟩

variable (F : ModelFamily.{u})

/-- A signature consists of a type of names and a native problem for each name.
A signature morphism renames problems compatibly with this assignment. -/
abbrev Signature := Over F.Problem

/-- Assign a native problem to each name of a signature. -/
def signature {Name : Type u} (problem : Name → F.Problem) : F.Signature :=
  Over.mk (TypeCat.ofHom problem)

/-- At a signature, evaluate named problems in the chosen model. -/
def room (S : F.Signature) : Room.{u, 0, 0} :=
  ⟨Sentence S.left, Cat.of (Discrete F.Model),
    fun M φ => φ.Sat ((F.computation M.as).reduct S.hom)⟩

/-- Signature maps rename sentences and keep the same native model. -/
def corridor {S T : F.Signature} (f : S ⟶ T) : F.room S ⟶ F.room T where
  sen := Sentence.map f.left
  mod := 𝟭 _
  sat M φ :=
    (Sentence.sat_map f.left ((F.computation M.as).reduct T.hom) φ).trans
      (iff_of_eq (congrArg (fun g : S.left ⟶ F.Problem =>
        φ.Sat ((F.computation M.as).reduct g)) (Over.w f)))

/-- The institution of a native model family. -/
def institution : Inst.{u + 1, u, u, 0, 0} where
  Sign := F.Signature
  I :=
    { obj := F.room
      map := F.corridor
      map_id := fun _ => Room.hom_ext (funext fun φ => by cases φ <;> rfl) rfl
      map_comp := fun _ _ => Room.hom_ext (funext fun φ => by cases φ <;> rfl) rfl }

end ModelFamily

/-- A cross-model translation. The reduct interprets every target model as a source model.
Preservation and reflection of halting are required at every translated problem and model.
These hypotheses concern finite termination, with no requirement on equality of step counts. -/
structure Transport (F G : ModelFamily.{u}) where
  problem : F.Problem → G.Problem
  reduct : G.Model → F.Model
  halts_iff : ∀ M p, (G.computation M).Halts (problem p) ↔ (F.computation (reduct M)).Halts p

namespace Transport

variable {F G K : ModelFamily.{u}}

/-- Build transport from explicit maps on accepted witnesses in both directions. -/
def ofWitnesses (f : F.Problem → G.Problem) (r : G.Model → F.Model)
    (forward : ∀ M p, {w // (F.computation (r M)).accepts p w} →
      {w // (G.computation M).accepts (f p) w})
    (backward : ∀ M p, {w // (G.computation M).accepts (f p) w} →
      {w // (F.computation (r M)).accepts p w}) : Transport F G where
  problem := f
  reduct := r
  halts_iff M p :=
    ⟨fun ⟨w, hw⟩ => Exists.intro _ (backward M p ⟨w, hw⟩).property,
      fun ⟨w, hw⟩ => Exists.intro _ (forward M p ⟨w, hw⟩).property⟩

/-- Identity transport. -/
def id (F : ModelFamily.{u}) : Transport F F := ⟨_root_.id, _root_.id, fun _ _ => Iff.rfl⟩

/-- Problems compose forwards and model reducts compose backwards. -/
def comp (f : Transport F G) (g : Transport G K) : Transport F K :=
  ⟨g.problem ∘ f.problem, f.reduct ∘ g.reduct,
    fun M p => (g.halts_iff M (f.problem p)).trans (f.halts_iff (g.reduct M) p)⟩

/-- Lift a translation along with its two problem types. -/
def lift (f : Transport F G) : Transport F.lift.{u, w} G.lift.{u, w} :=
  ⟨fun p => ⟨f.problem p.down⟩, f.reduct, fun M p => f.halts_iff M p.down⟩

/-- The signature functor postcomposes the assignment of names to native problems. -/
def signatureFunctor (f : Transport F G) : F.Signature ⥤ G.Signature :=
  Over.map (TypeCat.ofHom f.problem)

/-- The corridor over a translated signature keeps the sentence names and reduces the
model using the supplied semantic transport. -/
def corridor (f : Transport F G) (S : F.Signature) :
    F.room S ⟶ G.room (f.signatureFunctor.obj S) where
  sen := _root_.id
  mod := Discrete.functor fun M => Discrete.mk (f.reduct M)
  sat M φ := by
    cases φ with
    | halts p => exact f.halts_iff M.as (S.hom p)
    | nonhalts p => exact not_congr (f.halts_iff M.as (S.hom p))

/-- A witness-backed edge for Hets. A Grothendieck arrow first follows the base
edge and then applies a signature morphism in the target family. -/
def coHom (f : Transport F G) : Inst.CoHom F.institution G.institution where
  Φ := f.signatureFunctor
  ρ :=
    { app := f.corridor
      naturality := fun _ _ _ => Room.hom_ext rfl (Discrete.functor_ext fun _ => rfl) }

end Transport

/-- Model families with witness-backed transport form the base category. -/
instance : Category.{u} ModelFamily.{u} where
  Hom := Transport
  id := Transport.id
  comp := Transport.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end Silmaril.Logic.Halting
