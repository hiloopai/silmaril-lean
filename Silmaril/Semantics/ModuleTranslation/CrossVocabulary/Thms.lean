module

public import Mathlib.CategoryTheory.Category.RelCat
public import Silmaril.Semantics.ModuleTranslation.CrossVocabulary.Defs
public import Silmaril.Semantics.ModuleTranslation.Thms
import Silmaril.Proofs.Semantics.ModuleTranslation.CrossVocabulary.Basic

@[expose] public section

namespace Silmaril.Semantics.ModuleTranslation.CrossVocabulary

open CategoryTheory

universe u

namespace Profile

variable {A B C : Type u}

theorem rel_mono {r q : SetRel A B} (h : r ≤ q) : rel r ≤ rel q :=
  fun _ ⟨hi, ho⟩ => ⟨hi.imp (fun _ _ mem => h mem), ho.imp (fun _ _ mem => h mem)⟩

theorem rel_graph (f : A → B) : rel f.graph = (map f).graph := Proofs.profile_rel_graph f

@[simp] theorem rel_id : rel (SetRel.id : SetRel A A) = SetRel.id := by
  have h : map (id : A → A) = id := funext fun ⟨ins, outs⟩ => by simp [map]
  rw [← Function.graph_id, rel_graph, h]
  exact Function.graph_id

/-- Independent type positions can always be filled by one intermediate profile. -/
theorem rel_comp (r : SetRel A B) (q : SetRel B C) :
    rel (r.comp q) = (rel r).comp (rel q) := Proofs.profile_rel_comp r q

end Profile

namespace Fiber

variable {P Q : Type u} {B : BodyFamily.{u,u} P} {C : BodyFamily.{u,u} Q}
  {support : SetRel P Q}

theorem atProfiles_supported (r : Fiber support B C) {s : P} {t : Q} {b : B s} {c : C t}
    (h : (b, c) ∈ Fiber.atProfiles r s t) : (s, t) ∈ support := r.property h

@[simp] theorem along_graph (f : P → Q) (lower : ∀ s, B s → C (f s)) :
    along f (graph f lower) = BodyFamily.graph (C := (BodyFamily.reindex f).obj C) lower :=
  Proofs.fiber_along_graph f lower

@[simp] theorem bot_atProfiles (s : P) (t : Q) :
    atProfiles (⊥ : Fiber support B C) s t = ⊥ := rfl

@[simp] theorem mem_top_atProfiles (s : P) (t : Q) (b : B s) (c : C t) :
    (b, c) ∈ atProfiles (⊤ : Fiber support B C) s t ↔ (s, t) ∈ support := Iff.rfl

@[simp] theorem sup_atProfiles (r q : Fiber support B C) (s : P) (t : Q) :
    atProfiles (r ⊔ q) s t = Fiber.atProfiles r s t ⊔ Fiber.atProfiles q s t := rfl

@[simp] theorem inf_atProfiles (r q : Fiber support B C) (s : P) (t : Q) :
    atProfiles (r ⊓ q) s t = Fiber.atProfiles r s t ⊓ Fiber.atProfiles q s t := rfl

@[simp] theorem iSup_atProfiles {ι : Sort*} (r : ι → Fiber support B C) (s : P) (t : Q) :
    atProfiles (⨆ i, r i) s t = ⨆ i, atProfiles (r i) s t :=
  Proofs.fiber_iSup_atProfiles r s t

/-- Fixed-interface lifting uses the existing module relation on the diagonal. -/
theorem module_rel_diagonal {Ty ABI Contract : Type u} {diagonal : SetRel P P}
    (I : Interface Ty P ABI Contract) (r : Fiber diagonal B B) (source target : Module I B) :
    (source, target) ∈ Module.rel (along id r) I ↔
      ∀ i, (⟨I.signature i, source.body i⟩, ⟨I.signature i, target.body i⟩) ∈ r.val := Iff.rfl

end Fiber

namespace Arrow

variable {A B C : Syntax.{u}}

@[ext] theorem ext {r q : Arrow A B}
    (ht : r.types = q.types) (hd : r.declarations.val = q.declarations.val)
    (hb : r.bodies.val = q.bodies.val) : r = q := Proofs.arrow_ext ht hd hb

def identity (A : Syntax.{u}) : Arrow A A where
  types := SetRel.id
  declarations := Fiber.weaken Profile.rel_id.symm.le (Fiber.identity A.Decl)
  bodies := Fiber.weaken Profile.rel_id.symm.le (Fiber.identity A.Body)

def compose (r : Arrow A B) (q : Arrow B C) : Arrow A C where
  types := r.types.comp q.types
  declarations := Fiber.weaken (Profile.rel_comp r.types q.types).symm.le
    (Fiber.compose r.declarations q.declarations)
  bodies := Fiber.weaken (Profile.rel_comp r.types q.types).symm.le
    (Fiber.compose r.bodies q.bodies)

instance : PartialOrder (Arrow A B) where
  le := Included
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩
  le_antisymm _ _ h k := ext (le_antisymm h.1 k.1) (le_antisymm h.2.1 k.2.1)
    (le_antisymm h.2.2 k.2.2)

theorem ofFiber_le_iff {r : SetRel A.Ty B.Ty} {p q : Over A B r} :
    ofFiber p ≤ ofFiber q ↔ p ≤ q :=
  ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩

/-- The graph of profile-indexed syntax maps over an actual sort map. -/
def graph (f : A.Ty → B.Ty) (decl : ∀ p, A.Decl p → B.Decl (Profile.map f p))
    (body : ∀ p, A.Body p → B.Body (Profile.map f p)) : Arrow A B where
  types := f.graph
  declarations := Fiber.weaken (Profile.rel_graph f).symm.le (Fiber.graph (Profile.map f) decl)
  bodies := Fiber.weaken (Profile.rel_graph f).symm.le (Fiber.graph (Profile.map f) body)

theorem graph_along (f : A.Ty → B.Ty) (decl : ∀ p, A.Decl p → B.Decl (Profile.map f p))
    (body : ∀ p, A.Body p → B.Body (Profile.map f p)) :
    Fiber.along (Profile.map f) (graph f decl body).bodies =
      BodyFamily.graph (C := (BodyFamily.reindex (Profile.map f)).obj B.Body) body :=
  Fiber.along_graph (Profile.map f) body

theorem compose_mono {r r' : Arrow A B} {q q' : Arrow B C} (hr : r ≤ r') (hq : q ≤ q') :
    r.compose q ≤ r'.compose q' :=
  ⟨SetRel.comp_subset_comp hr.1 hq.1, SetRel.comp_subset_comp hr.2.1 hq.2.1,
    SetRel.comp_subset_comp hr.2.2 hq.2.2⟩

theorem definition_mono {r q : Arrow A B} (h : r ≤ q) : r.definition ≤ q.definition :=
  fun _ ⟨decl, body⟩ => ⟨h.2.1 decl, h.2.2 body⟩

theorem definition_identity : (identity A).definition = SetRel.id :=
  Set.ext fun _ => Proofs.definition_id

/-- A composable pair of definition rows supplies a common intermediate profile. -/
theorem definition_comp_le (r : Arrow A B) (q : Arrow B C) :
    r.definition.comp q.definition ≤ (r.compose q).definition :=
  fun _ ⟨m, left, right⟩ => ⟨⟨⟨m.1, m.2.1⟩, left.1, right.1⟩,
    ⟨⟨m.1, m.2.2⟩, left.2, right.2⟩⟩

/-- A sort map determines the entire intermediate profile from the source profile. -/
theorem definition_comp_of_graph (r : Arrow A B) (q : Arrow B C) (f : A.Ty → B.Ty)
    (sorts : r.types = f.graph) : (r.compose q).definition ≤ r.definition.comp q.definition :=
  Proofs.definition_comp_of_unique r q _ rfl rfl (by
    rw [sorts, Profile.rel_graph]
    exact fun h k => h.symm.trans k)

end Arrow

instance : Category Syntax.{u} where
  Hom := Arrow
  id := Arrow.identity
  comp := Arrow.compose
  id_comp _ := Arrow.ext (SetRel.id_comp _) (SetRel.id_comp _) (SetRel.id_comp _)
  comp_id _ := Arrow.ext (SetRel.comp_id _) (SetRel.comp_id _) (SetRel.comp_id _)
  assoc _ _ _ := Arrow.ext (SetRel.comp_assoc ..) (SetRel.comp_assoc ..) (SetRel.comp_assoc ..)

instance {A B : Syntax.{u}} : PartialOrder (A ⟶ B) :=
  inferInstanceAs (PartialOrder (Arrow A B))

/-- Forget the syntactic and declaration relations. Type maps have graphs in
the codomain via Mathlib's `RelCat.graphFunctor`. -/
def Syntax.sorts : Syntax.{u} ⥤ RelCat.{u} where
  obj A := A.Ty
  map r := .ofRel r.types
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Bag

variable {shape : BagShape} {A B C : Syntax.{u}}

@[simp] theorem rel_identity : rel (shape := shape) (Arrow.identity A) = SetRel.id :=
  Proofs.bag_rel_id _ rfl rfl Arrow.definition_identity

theorem rel_mono {r q : Arrow A B} (h : r ≤ q) : rel (shape := shape) r ≤ rel q :=
  fun _ ⟨ht, hs, hi, he, hf⟩ => ⟨fun i => h.1 (ht i), fun i => h.1 (hs i),
    fun i => h.2.1 (hi i), fun i => h.2.1 (he i), fun i => Arrow.definition_mono h (hf i)⟩

/-- A join of whole-bag relations gives one alternative for the entire bag.
The pointwise join can use different alternatives at different rows. -/
theorem sup_rel_le {r : SetRel A.Ty B.Ty} (p q : Arrow.Over A B r) :
    rel (shape := shape) (Arrow.ofFiber p) ⊔ rel (Arrow.ofFiber q) ≤ rel (Arrow.ofFiber (p ⊔ q)) :=
  sup_le (rel_mono (Arrow.ofFiber_le_iff.mpr le_sup_left))
    (rel_mono (Arrow.ofFiber_le_iff.mpr le_sup_right))

/-- The middle bag supplies the declarations at the same slots as its bodies. -/
theorem rel_comp_le (r : Arrow A B) (q : Arrow B C) :
    (rel (shape := shape) r).comp (rel q) ≤ rel (r.compose q) :=
  fun _ ⟨mid, ⟨lt, ls, li, le, lf⟩, ⟨rt, rs, ri, re, rf⟩⟩ =>
    ⟨fun i => ⟨mid.types i, lt i, rt i⟩, fun i => ⟨mid.state i, ls i, rs i⟩,
     fun i => ⟨mid.imports i, li i, ri i⟩, fun i => ⟨mid.exports i, le i, re i⟩,
     fun i => Arrow.definition_comp_le r q ⟨mid.definitions i, lf i, rf i⟩⟩

/-- Exact composition for freely assembled rows if each composite definition
admits its declaration and body at one common middle profile. -/
theorem rel_comp_of (r : Arrow A B) (q : Arrow B C)
    (coherent : (r.compose q).definition ≤ r.definition.comp q.definition) :
    rel (shape := shape) (r.compose q) = (rel r).comp (rel q) :=
  Proofs.bag_rel_comp_of_row r q _ rfl rfl (le_antisymm coherent (Arrow.definition_comp_le r q))

/-- Exact composition when the first arrow's type correspondence is a graph. -/
theorem rel_comp_of_graph (r : Arrow A B) (q : Arrow B C) (f : A.Ty → B.Ty)
    (sorts : r.types = f.graph) :
    rel (shape := shape) (r.compose q) = (rel r).comp (rel q) :=
  rel_comp_of r q (Arrow.definition_comp_of_graph r q f sorts)

end Bag

end Silmaril.Semantics.ModuleTranslation.CrossVocabulary
