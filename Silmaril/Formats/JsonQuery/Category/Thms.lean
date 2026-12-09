module

public import Silmaril.Formats.JsonQuery.Category.Defs

/-!
# Theorems for `Silmaril.Formats.JsonQuery.Category`

* **Category laws** hold definitionally (`JsonVariant.category`, `JsonFormat.category`);
  `id_comp`, `comp_id` and `assoc` below restate them for readers.
* **Extensionality**: variant morphisms are determined by their AST translation
  (`JsonVariant.hom_ext`); format morphisms by their byte and variant parts
  (`JsonFormat.hom_ext`).
* **Denotation**: `JsonVariant.Hom.denote_comp` is the semantic triangle
  `Y.denote ∘ f.onAst = X.denote`.
* **Decoding squares** preserve success and failure (`JsonFormat.Hom.decode_eq_none_iff`,
  `JsonFormat.Hom.decode_isSome_iff`).
* **Induced byte-query commutation**: `JsonFormat.Hom.interpret_onBytes` and
  `JsonFormat.Hom.query_onBytes`.
* **Forgetful functors** `JsonFormat.toVariant` and `JsonFormat.bytes` act as expected
  and are jointly faithful (`JsonFormat.hom_ext_of_functors`).
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery

open CategoryTheory

universe uq uo v w

namespace JsonVariant

variable {Q : Type uq} {O : Type uo} {X Y Z W : JsonVariant.{uq, uo, v} Q O}

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.onAst = g.onAst) : f = g := by
  cases f; cases g; cases h; rfl

@[simp] theorem id_onAst (a : X.Ast) : (𝟙 X : X ⟶ X).onAst a = a := rfl

@[simp] theorem comp_onAst (f : X ⟶ Y) (g : Y ⟶ Z) (a : X.Ast) :
    (f ≫ g).onAst a = g.onAst (f.onAst a) := rfl

theorem id_comp (f : X ⟶ Y) : 𝟙 X ≫ f = f := rfl
theorem comp_id (f : X ⟶ Y) : f ≫ 𝟙 Y = f := rfl
theorem assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) : (f ≫ g) ≫ h = f ≫ (g ≫ h) := rfl

@[simp] theorem Hom.denote_apply (f : X ⟶ Y) (a : X.Ast) (q : Q) :
    Y.denote (f.onAst a) q = X.denote a q := f.denote_onAst a q

/-- The semantic triangle: translation followed by denotation is denotation. -/
theorem Hom.denote_comp (f : X ⟶ Y) : (fun a => Y.denote (f.onAst a)) = X.denote :=
  funext fun a => funext (f.denote_onAst a)

@[simp] theorem ast_obj (X : JsonVariant.{uq, uo, v} Q O) : ast.obj X = X.Ast := rfl

@[simp] theorem ast_map_apply (f : X ⟶ Y) (a : X.Ast) : ast.map f a = f.onAst a := rfl

end JsonVariant

namespace JsonFormat

variable {Q : Type uq} {O : Type uo} {F G H K : JsonFormat.{uq, uo, v, w} Q O}

@[ext] theorem hom_ext {f g : F ⟶ G} (hb : f.onBytes = g.onBytes)
    (hv : f.onVariant = g.onVariant) : f = g := by
  cases f; cases g; cases hb; cases hv; rfl

@[simp] theorem id_onBytes (b : F.Bytes) : (𝟙 F : F ⟶ F).onBytes b = b := rfl
@[simp] theorem id_onVariant : (𝟙 F : F ⟶ F).onVariant = 𝟙 F.variant := rfl

@[simp] theorem comp_onBytes (f : F ⟶ G) (g : G ⟶ H) (b : F.Bytes) :
    (f ≫ g).onBytes b = g.onBytes (f.onBytes b) := rfl

@[simp] theorem comp_onVariant (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).onVariant = f.onVariant ≫ g.onVariant := rfl

theorem id_comp (f : F ⟶ G) : 𝟙 F ≫ f = f := rfl
theorem comp_id (f : F ⟶ G) : f ≫ 𝟙 G = f := rfl
theorem assoc (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K) : (f ≫ g) ≫ h = f ≫ (g ≫ h) := rfl

/-! ### Decoding squares preserve success and failure -/

theorem Hom.decode_eq_none_iff (f : F ⟶ G) (b : F.Bytes) :
    G.decode (f.onBytes b) = none ↔ F.decode b = none := by
  rw [f.decode_onBytes, Option.map_eq_none_iff]

theorem Hom.decode_isSome_iff (f : F ⟶ G) (b : F.Bytes) :
    (G.decode (f.onBytes b)).isSome = (F.decode b).isSome := by
  rw [f.decode_onBytes, Option.isSome_map]

theorem Hom.decode_of_eq_some (f : F ⟶ G) {b : F.Bytes} {a : F.variant.Ast}
    (h : F.decode b = some a) : G.decode (f.onBytes b) = some (f.onVariant.onAst a) := by
  rw [f.decode_onBytes, h]; rfl

/-! ### Induced byte-query commutation -/

/-- The byte-level interpreters commute with every format morphism. -/
theorem Hom.interpret_onBytes (f : F ⟶ G) (b : F.Bytes) :
    G.interpret (f.onBytes b) = F.interpret b := by
  simp only [interpret, f.decode_onBytes, Option.map_map]
  exact congrArg (Option.map · (F.decode b)) f.onVariant.denote_comp

/-- Single-query form of `Hom.interpret_onBytes`. -/
theorem Hom.query_onBytes (f : F ⟶ G) (b : F.Bytes) (q : Q) :
    G.query (f.onBytes b) q = F.query b q := by
  simp only [query, f.decode_onBytes, Option.map_map, Function.comp_def,
    JsonVariant.Hom.denote_apply]

theorem interpret_eq_none_iff (F : JsonFormat.{uq, uo, v, w} Q O) (b : F.Bytes) :
    F.interpret b = none ↔ F.decode b = none := Option.map_eq_none_iff

theorem interpret_of_decode_eq_some {F : JsonFormat.{uq, uo, v, w} Q O} {b : F.Bytes}
    {a : F.variant.Ast} (h : F.decode b = some a) : F.interpret b = some (F.variant.denote a) := by
  rw [interpret, h]; rfl

theorem query_eq_map_interpret (F : JsonFormat.{uq, uo, v, w} Q O) (b : F.Bytes) (q : Q) :
    F.query b q = (F.interpret b).map (fun d => d q) := by
  simp only [query, interpret, Option.map_map, Function.comp_def]

/-! ### Forgetful functors -/

@[simp] theorem toVariant_obj (F : JsonFormat.{uq, uo, v, w} Q O) :
    toVariant.obj F = F.variant := rfl

@[simp] theorem toVariant_map (f : F ⟶ G) : toVariant.map f = f.onVariant := rfl

@[simp] theorem bytes_obj (F : JsonFormat.{uq, uo, v, w} Q O) : bytes.obj F = F.Bytes := rfl

@[simp] theorem bytes_map_apply (f : F ⟶ G) (b : F.Bytes) : bytes.map f b = f.onBytes b := rfl

/-- The byte and variant functors are jointly faithful. -/
theorem hom_ext_of_functors {f g : F ⟶ G} (hb : bytes.map f = bytes.map g)
    (hv : toVariant.map f = toVariant.map g) : f = g :=
  hom_ext (funext fun b => congrArg (fun h => h b) hb) hv

/-! ### Canonical reindexing -/

@[simp] theorem comap_decode (F : JsonFormat.{uq, uo, v, w} Q O) {B : Type w} (g : B → F.Bytes)
    (b : B) : (F.comap g).decode b = F.decode (g b) := rfl

@[simp] theorem map_decode (F : JsonFormat.{uq, uo, v, w} Q O) {Y : JsonVariant.{uq, uo, v} Q O}
    (h : F.variant ⟶ Y) (b : F.Bytes) : (F.map h).decode b = (F.decode b).map h.onAst := rfl

end JsonFormat

end Silmaril.Formats.JsonQuery
