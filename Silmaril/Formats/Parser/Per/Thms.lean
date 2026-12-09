module

public import Silmaril.Formats.Parser.Per.Defs
public import Silmaril.Formats.Parser.Erasure.Thms
public import Silmaril.Encoding.Per
public import Mathlib.Order.Setoid.Basic
import Silmaril.Proofs.Formats.Parser.Per

@[expose] public section

/-!
# Laws of the PERs induced by parsers

Statements for `Silmaril.Formats.Parser.Per.Defs`; long proofs are in
`Silmaril.Proofs.Formats.Parser.Per`.  The module docstring of the definitions
explains the choice between `ParseAST.per` (generated, covariant) and
`ParseAST.sameParses` (equal parse fibers).
-/

namespace Silmaril.Formats.Parser

open CategoryTheory

universe u u' v v'

/-! ## Bundled PERs -/

namespace CarrierPER

variable {S : Type u}

theorem le_iff {P Q : CarrierPER S} : P ≤ Q ↔ ∀ s t, P.rel s t → Q.rel s t := Iff.rfl

/-- For `S : Type`, the relation of a bundled PER is a `Silmaril.IsPartialEquivalence`. -/
theorem isPartialEquivalence {S : Type} (P : CarrierPER S) :
    Silmaril.IsPartialEquivalence P.rel :=
  ⟨P.symm, P.trans⟩

theorem rel_left_mem_dom (P : CarrierPER S) {s t : S} (h : P.rel s t) : s ∈ P.Dom :=
  P.trans h (P.symm h)

theorem rel_right_mem_dom (P : CarrierPER S) {s t : S} (h : P.rel s t) : t ∈ P.Dom :=
  P.trans (P.symm h) h

/-- A PER restricted to its domain is an equivalence relation. -/
def domSetoid (P : CarrierPER S) : Setoid P.Dom where
  r x y := P.rel x.1 y.1
  iseqv := ⟨fun x => x.2, fun h => P.symm h, fun h h' => P.trans h h'⟩

end CarrierPER

namespace PerObj

@[simp] theorem id_toFun (X : PerObj.{u}) : (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp] theorem comp_toFun {X Y Z : PerObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

@[ext] theorem hom_ext {X Y : PerObj.{u}} {f g : X ⟶ Y} (h : f.toFun = g.toFun) : f = g :=
  Hom.ext h

end PerObj

namespace ParseAST

variable {S : Type u} {S' : Type u'} {A : Type v} {B : Type v'}

/-! ## The generator -/

theorem sharesAST_symm {R : ParseAST S A} {s t : S} (h : SharesAST R s t) : SharesAST R t s :=
  Std.Symm.symm _ _ h

theorem sharesAST_refl_iff {R : ParseAST S A} {s : S} : SharesAST R s s ↔ s ∈ domain R :=
  Proofs.Formats.Parser.Per.sharesAST_refl_iff

/-- Raw common-output overlap is not transitive for a nondeterministic parser: three
inputs `0`, `1`, `2`, where `1` has two parses, one shared with `0` and one with `2`.
The generated PER relates `0` and `2`; equality of parse fibers separates `0` and `1`. -/
theorem sharesAST_not_transitive :
    ∃ R : ParseAST (Fin 3) Bool, SharesAST R 0 1 ∧ SharesAST R 1 2 ∧ ¬ SharesAST R 0 2 ∧
      per R 0 2 ∧ ¬ sameParses R 0 1 :=
  Proofs.Formats.Parser.Per.sharesAST_not_transitive

/-! ## The generated PER -/

theorem per_symm {R : ParseAST S A} {s t : S} (h : per R s t) : per R t s := Std.Symm.symm _ _ h

theorem per_trans {R : ParseAST S A} {s t r : S} (h : per R s t) (h' : per R t r) : per R s r :=
  IsTrans.trans _ _ _ h h'

@[simp] theorem perOf_rel (R : ParseAST S A) : (perOf R).rel = per R := rfl

/-- The generator: inputs with a common parse are related. -/
theorem sharesAST_le_per (R : ParseAST S A) : SharesAST R ≤ per R := fun _ _ h => .single h

theorem per_of_parse {R : ParseAST S A} {s t : S} {a : A} (hs : R s a) (ht : R t a) :
    per R s t :=
  .single ⟨a, hs, ht⟩

/-- Related inputs are valid: both lie in the parse domain. -/
theorem mem_domain_of_per {R : ParseAST S A} {s t : S} (h : per R s t) :
    s ∈ domain R ∧ t ∈ domain R :=
  Proofs.Formats.Parser.Per.mem_domain_of_per h

/-- An input is self-related exactly when it has a parse. -/
@[simp] theorem per_refl_iff {R : ParseAST S A} {s : S} : per R s s ↔ s ∈ domain R :=
  Proofs.Formats.Parser.Per.per_refl_iff

theorem perOf_dom (R : ParseAST S A) : (perOf R).Dom = domain R :=
  Set.ext fun _ => per_refl_iff

/-- An invalid input (no parse) is related to nothing. -/
theorem not_per_left_of_not_mem_domain {R : ParseAST S A} {s : S} (hs : s ∉ domain R) (t : S) :
    ¬ per R s t := fun h => hs (mem_domain_of_per h).1

theorem not_per_right_of_not_mem_domain {R : ParseAST S A} {t : S} (ht : t ∉ domain R) (s : S) :
    ¬ per R s t := fun h => ht (mem_domain_of_per h).2

/-- Leastness: `per R` is below every transitive relation containing the generator. -/
theorem per_le_of_sharesAST_le {R : ParseAST S A} {r : S → S → Prop} [IsTrans S r]
    (h : SharesAST R ≤ r) : per R ≤ r :=
  Relation.transGen_minimal h

theorem per_le_iff {R : ParseAST S A} {r : S → S → Prop} [IsTrans S r] :
    per R ≤ r ↔ SharesAST R ≤ r :=
  ⟨(sharesAST_le_per R).trans, per_le_of_sharesAST_le⟩

theorem perOf_le_iff {R : ParseAST S A} {P : CarrierPER S} :
    perOf R ≤ P ↔ SharesAST R ≤ P.rel :=
  haveI : IsTrans S P.rel := ⟨fun _ _ _ h h' => P.trans h h'⟩
  per_le_iff

/-- `perOf R` is the least PER containing `SharesAST R`. -/
theorem isLeast_perOf (R : ParseAST S A) :
    IsLeast {P : CarrierPER S | SharesAST R ≤ P.rel} (perOf R) :=
  ⟨sharesAST_le_per R, fun _ hP => perOf_le_iff.2 hP⟩

/-- Elimination: a property closed under the generator and under composition of
related pairs holds for every related pair. -/
theorem per_induction {R : ParseAST S A} {motive : S → S → Prop}
    (base : ∀ s t, SharesAST R s t → motive s t)
    (trans : ∀ s t r, per R s t → per R t r → motive s t → motive t r → motive s r)
    {s t : S} (h : per R s t) : motive s t :=
  Proofs.Formats.Parser.Per.per_induction base trans h

/-! ## The valid carrier subtype -/

/-- On the valid inputs `TaggedCar R`, the generated PER is an equivalence relation. -/
def domainSetoid (R : ParseAST S A) : Setoid (TaggedCar R) where
  r x y := per R x.1 y.1
  iseqv := ⟨fun x => per_refl_iff.2 x.2, per_symm, per_trans⟩

/-- On valid inputs, `per R` is the equivalence closure of sharing an AST. -/
theorem per_iff_eqvGen {R : ParseAST S A} (x y : TaggedCar R) :
    per R x.1 y.1 ↔ Relation.EqvGen (fun x y : TaggedCar R => SharesAST R x.1 y.1) x y :=
  Proofs.Formats.Parser.Per.per_iff_eqvGen x y

theorem domainSetoid_eq_eqvGen (R : ParseAST S A) :
    domainSetoid R = Relation.EqvGen.setoid (fun x y : TaggedCar R => SharesAST R x.1 y.1) :=
  Setoid.ext fun x y => per_iff_eqvGen x y

/-! ## Functional parsers: the kernel of a partial function -/

/-- For a functional parser the generator is already transitive. -/
theorem per_eq_sharesAST_of_functional {R : ParseAST S A} (hR : Functional R) :
    per R = SharesAST R :=
  Proofs.Formats.Parser.Per.per_eq_sharesAST_of_functional hR

/-- The PER of a partial function is its kernel on the inputs where it is defined. -/
theorem per_ofPartial (f : S → Option A) (s t : S) :
    per (ofPartial f) s t ↔ ∃ a, f s = some a ∧ f t = some a := by
  rw [per_eq_sharesAST_of_functional (ofPartial_functional f)]; rfl

/-- The PER of a total function is its kernel. -/
theorem per_graph (g : S → A) (s t : S) : per (graph g) s t ↔ g s = g t := by
  rw [per_eq_sharesAST_of_functional (graph_functional g)]
  exact ⟨fun ⟨_, hs, ht⟩ => hs.trans ht.symm, fun h => ⟨g t, h, rfl⟩⟩

theorem per_graph_eq_ker (g : S → A) : per (graph g) = ⇑(Setoid.ker g) :=
  funext fun s => funext fun t => propext ((per_graph g s t).trans Setoid.ker_def.symm)

/-- The identity parser relates each input to itself only. -/
theorem per_ident (s t : S) : per (ident : ParseAST S S) s t ↔ s = t := per_graph id s t

/-! ## Monotonicity and preservation by sound squares -/

theorem per_mono {R T : ParseAST S A} (h : R ≤ T) : per R ≤ per T :=
  Relation.TransGen.mono fun _ _ ⟨a, hs, ht⟩ => ⟨a, h _ _ hs, h _ _ ht⟩

/-- The generated PER as a monotone map from parsers to PERs on the same carrier. -/
def perOrderHom : ParseAST S A →o CarrierPER S where
  toFun := perOf
  monotone' _ _ h := per_mono h

/-- A sound square with carrier function `σ` carries related inputs to related inputs. -/
theorem per_map_of_square {R : ParseAST S A} {T : ParseAST S' B} {σ : S → S'} {f : A → B}
    (h : ∀ ⦃s a⦄, R s a → T (σ s) (f a)) {s t : S} (hst : per R s t) :
    per T (σ s) (σ t) :=
  Proofs.Formats.Parser.Per.per_map_of_square h hst

/-- Fixed carrier: a sound AST map gives an inclusion of PERs. -/
theorem per_le_of_sound {R : ParseAST S A} {T : ParseAST S B} {f : A → B} (h : Sound R T f) :
    per R ≤ per T :=
  fun _ _ => per_map_of_square (σ := id) h

theorem per_le_per_map (f : A → B) (R : ParseAST S A) : per R ≤ per (map f R) :=
  per_le_of_sound fun _ a h => ⟨a, h, rfl⟩

/-- Precomposition with a carrier function: related inputs have related images.  The
converse fails in general: a chain in the target may leave the image of `σ`. -/
theorem per_precomp {σ : S' → S} {T : ParseAST S A} {s t : S'} (h : per (precomp σ T) s t) :
    per T (σ s) (σ t) :=
  per_map_of_square (R := precomp σ T) (σ := σ) (f := id) (fun _ _ h => h) h

/-- Functional squares: the carrier function of a morphism of `Obj` preserves the PER. -/
theorem Hom.per_map {X Y : Obj.{u, v}} (f : X ⟶ Y) {s t : X.S} (h : per X.rel s t) :
    per Y.rel (f.carrier s) (f.carrier t) :=
  per_map_of_square f.sound h

/-- The generated PER is functorial on functional parser squares. -/
def perFunctor : Obj.{u, v} ⥤ PerObj.{u} where
  obj X := ⟨X.S, perOf X.rel⟩
  map f := ⟨f.carrier, fun _ _ h => Hom.per_map f h⟩

@[simp] theorem perFunctor_obj (X : Obj.{u, v}) : perFunctor.obj X = ⟨X.S, perOf X.rel⟩ := rfl

@[simp] theorem perFunctor_map_toFun {X Y : Obj.{u, v}} (f : X ⟶ Y) :
    (perFunctor.map f).toFun = f.carrier := rfl

theorem perFunctor_comp_forget : perFunctor.{u, v} ⋙ PerObj.forget = carrierFunctor := rfl

/-- At a fixed carrier, a sound AST map is an inclusion of generated PERs. -/
def CarrierObj.perFunctor (S : Type u) : CarrierObj.{u, v} S ⥤ CarrierPER S where
  obj X := perOf X.rel
  map f := homOfLE (per_le_of_sound f.sound)

/-- The fixed-carrier functor is the changing-carrier one restricted along the
identity-carrier inclusion. -/
theorem CarrierObj.incl_comp_perFunctor (S : Type u) :
    CarrierObj.incl.{u, v} S ⋙ ParseAST.perFunctor =
      CarrierObj.perFunctor S ⋙ CarrierPER.incl S := rfl

/-! ## Equality of nonempty parse fibers -/

theorem sameParses_iff {R : ParseAST S A} {s t : S} :
    sameParses R s t ↔ s ∈ domain R ∧ ∀ a, R s a ↔ R t a :=
  Proofs.Formats.Parser.Per.sameParses_iff

theorem sameParses_symm {R : ParseAST S A} {s t : S} (h : sameParses R s t) :
    sameParses R t s :=
  Proofs.Formats.Parser.Per.sameParses_symm h

theorem sameParses_trans {R : ParseAST S A} {s t r : S} (h : sameParses R s t)
    (h' : sameParses R t r) : sameParses R s r :=
  ⟨h.1, h.2.trans h'.2⟩

@[simp] theorem sameParses_refl_iff {R : ParseAST S A} {s : S} :
    sameParses R s s ↔ s ∈ domain R :=
  ⟨And.left, fun h => ⟨h, rfl⟩⟩

/-- Equality of nonempty parse fibers, bundled. -/
def sameParsesPER (R : ParseAST S A) : CarrierPER S :=
  ⟨sameParses R, fun _ _ => sameParses_symm, fun _ _ _ => sameParses_trans⟩

/-- Inputs with equal nonempty fibers share an AST, so they are related by `per R`. -/
theorem sameParses_le_per (R : ParseAST S A) : sameParses R ≤ per R :=
  fun _ _ h => Proofs.Formats.Parser.Per.sameParses_le_per h

theorem sameParsesPER_le_perOf (R : ParseAST S A) : sameParsesPER R ≤ perOf R :=
  sameParses_le_per R

/-- For a functional parser the two relations coincide. -/
theorem sameParses_eq_per_of_functional {R : ParseAST S A} (hR : Functional R) :
    sameParses R = per R :=
  le_antisymm (sameParses_le_per R)
    fun _ _ h => Proofs.Formats.Parser.Per.per_le_sameParses_of_functional hR h

/-- Exact AST images preserve equality of parse fibers. -/
theorem sameParses_map (f : A → B) {R : ParseAST S A} {s t : S} (h : sameParses R s t) :
    sameParses (map f R) s t :=
  Proofs.Formats.Parser.Per.sameParses_map f h

/-- Precomposition with a carrier function reflects and preserves fiber equality. -/
theorem sameParses_precomp_iff (σ : S' → S) (T : ParseAST S A) (s t : S') :
    sameParses (precomp σ T) s t ↔ sameParses T (σ s) (σ t) := Iff.rfl

/-- Sound maps (even inclusions at the identity AST map) need not preserve fiber
equality: adding a parse to one input separates it from another. -/
theorem sameParses_not_preserved_by_sound :
    ∃ R T : ParseAST Bool Bool, R ≤ T ∧ Sound R T id ∧ sameParses R false true ∧
      ¬ sameParses T false true :=
  Proofs.Formats.Parser.Per.sameParses_not_preserved_by_sound

/-! ## Agreement with `Silmaril.EncRel` -/

/-- For carriers and ASTs in `Type`, `per` is the PER `Silmaril.EncRel.per` of the
same relation read as an encoding relation. -/
theorem per_eq_encRel_per {S A : Type} (R : ParseAST S A) :
    per R = Silmaril.EncRel.per (R : Silmaril.EncRel S A) := rfl

end ParseAST

/-! ## Witness-carrying parsers -/

namespace ParseCST

variable {S A : Type u}

/-- The direct CST generator is the generator of the erased parser. -/
theorem sharesAST_support_iff {X : ParseCST S A} {s t : S} :
    ParseAST.SharesAST (support X) s t ↔ SameAST X s t :=
  Proofs.Formats.Parser.Per.sharesAST_support_iff

/-- `ParseCST.per X` is the transitive closure of the same-AST relation on trees. -/
theorem per_eq_transGen_sameAST (X : ParseCST S A) : per X = Relation.TransGen (SameAST X) := by
  unfold per ParseAST.per
  congr 1
  funext s t
  exact propext sharesAST_support_iff

theorem per_symm {X : ParseCST S A} {s t : S} (h : per X s t) : per X t s :=
  ParseAST.per_symm h

theorem per_trans {X : ParseCST S A} {s t r : S} (h : per X s t) (h' : per X t r) :
    per X s r :=
  ParseAST.per_trans h h'

/-- An input is self-related exactly when some tree yields it. -/
@[simp] theorem per_refl_iff {X : ParseCST S A} {s : S} : per X s s ↔ ∃ c, X.yield c = s :=
  ParseAST.per_refl_iff.trans ⟨fun ⟨_, c, hc, _⟩ => ⟨c, hc⟩, fun ⟨c, hc⟩ => ⟨_, c, hc, rfl⟩⟩

/-- On a canonical span, the PER is that of the relation. -/
@[simp] theorem per_ofRel (R : ParseAST S A) : per (ofRel R) = ParseAST.per R := by
  rw [per, support_ofRel]

@[simp] theorem sameParses_ofRel (R : ParseAST S A) :
    sameParses (ofRel R) = ParseAST.sameParses R := by
  rw [sameParses, support_ofRel]

/-- A span morphism (more witnesses) gives an inclusion of PERs. -/
theorem per_mono_of_hom {X Y : ParseCST S A} (f : X ⟶ Y) : per X ≤ per Y :=
  ParseAST.per_mono (support_mono f)

/-- Isomorphic spans have the same PER: multiplicities do not matter. -/
theorem per_eq_of_iso {X Y : ParseCST S A} (e : X ≅ Y) : per X = per Y := by
  rw [per, per, support_eq_of_iso e]

@[simp] theorem per_canonicalAST_obj (R : FixedAST S A) :
    per ((canonicalAST S A).obj R) = ParseAST.per R.rel :=
  per_ofRel _

@[simp] theorem per_canonical_obj (R : SupportRel S A) :
    per ((canonical S A).obj R) = ParseAST.per R.rel :=
  per_ofRel _

end ParseCST

namespace ParseCSTTotal

/-- The generated PER of witness-carrying parsers, through erasure. -/
def perFunctor : ParseCSTTotal.{u} ⥤ PerObj.{u} := erase ⋙ ParseAST.perFunctor

@[simp] theorem perFunctor_obj (X : ParseCSTTotal.{u}) :
    perFunctor.obj X = ⟨X.Src, ParseAST.perOf (ParseCST.support X.cst)⟩ := rfl

@[simp] theorem perFunctor_map_toFun {X Y : ParseCSTTotal.{u}} (f : X ⟶ Y) :
    (perFunctor.map f).toFun = f.src := rfl

/-- Canonical spans have the PER of their relation. -/
theorem perFunctor_obj_canonical (X : ParseAST.Obj.{u, u}) :
    perFunctor.obj (canonical.obj X) = ParseAST.perFunctor.obj X := by
  change (⟨X.S, ParseAST.perOf (ParseCST.support (ParseCST.ofRel X.rel))⟩ : PerObj) = _
  rw [ParseCST.support_ofRel]; rfl

end ParseCSTTotal

namespace ParseCSTOver

variable (S : Type u)

/-- At a fixed carrier, a witness morphism gives an inclusion of generated PERs. -/
def perFunctor : ParseCSTOver S ⥤ CarrierPER S := erase S ⋙ ParseAST.CarrierObj.perFunctor S

@[simp] theorem perFunctor_obj (X : ParseCSTOver S) :
    (perFunctor S).obj X = ParseAST.perOf (ParseCST.support X.cst) := rfl

theorem perFunctor_obj_canonical (X : ParseAST.CarrierObj.{u, u} S) :
    (perFunctor S).obj ((canonical S).obj X) = ParseAST.perOf X.rel := by
  change ParseAST.perOf (ParseCST.support (ParseCST.ofRel X.rel)) = _
  rw [ParseCST.support_ofRel]

end ParseCSTOver

end Silmaril.Formats.Parser
