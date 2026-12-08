module

public import Silmaril.Formats.Dasl.Object.Codec.Defs
public import Silmaril.Formats.Dasl.Object.Format.Thms
public import Silmaril.Formats.Transport.Thms

/-!
# Laws for the object codecs and transport of object formats

* The codecs decode exactly the supported constructors (`codec_dom_iff`), are total
  and canonical, and commute with renaming and erasure (`codec_decode_rename`,
  `codec_encode_rename`, `codec_decode_erase`).
* Pulled back along the codec, `exact` becomes equality on object roots and
  `erased` becomes equality of erasures on object roots; image and pullback agree
  (`pushPER_eq_pullPER`).
* Transported formats: the generated parser PER is the direct pullback of the
  format's PER (`transportFixed_per`, `ParserFormat.transport_per`, from #9616's
  `generated_eq_direct`), so `generatedPullPER ≅ directPullPER` along both object
  codecs (`generatedDirectIso`, `pullComparison`); transport is fully faithful at a fixed name
  (`transportFixedFullyFaithful`) and faithful with varying names; the represented
  quotient is unchanged (`transportPERIso`, #9616's `pullPERIso`).
* Renaming is natural for erasure on the general carriers
  (`transport_map_comp_eraseTransportSquare`).
-/

@[expose] public section

namespace Silmaril.Formats.Dasl

open CategoryTheory Silmaril.Formats.Parser Silmaril.Formats.Transport

namespace ValueObject

@[simp] theorem codec_decode (value : Value) : codec.decode value = ofValue? value := rfl

@[simp] theorem codec_encode (object : ValueObject) : codec.encode object = some object.toValue := rfl

/-- The codec decodes exactly the `obj` and `blob` roots. -/
theorem codec_dom_iff {value : Value} : codec.Dom value ↔ value.ObjectRoot := by
  constructor
  · rintro ⟨_, h⟩
    cases value <;> first | constructor | exact absurd h (by simp [ofValue?])
  · rintro (_ | _) <;> exact ⟨_, rfl⟩

theorem codec_total : codec.Total := fun _ _ => ⟨_, rfl⟩

theorem codec_canonical : codec.Canonical := fun _ _ h _ => by
  rw [codec_encode, toValue_of_ofValue? h]

instance codec_pullComparison_isIso (X : Silmaril.EncCat ValueObject) :
    IsIso ((pullComparison ValueObject.codec.decode).app X) :=
  Transport.pullComparison_isIso _ X (ValueObject.codec.generated_eq_direct X.rel fun _ _ =>
    ValueObject.codec.covers_of_encodesOn ValueObject.codec_total trivial)

/-- `generatedPullPER` and `directPullPER` are isomorphic along the unnamed object codec. -/
noncomputable def generatedDirectIso :
    generatedPullPER ValueObject.codec.decode ≅ directPullPER ValueObject.codec.decode :=
  NatIso.ofComponents (fun X => asIso ((pullComparison ValueObject.codec.decode).app X))
    fun f => (pullComparison ValueObject.codec.decode).naturality f

end ValueObject

namespace NamedObject

variable {Name Next : Type}

@[simp] theorem codec_decode (tree : Named Name) : (codec Name).decode tree = ofNamed? tree := rfl

@[simp] theorem codec_encode (object : NamedObject Name) : (codec Name).encode object = some object.toNamed :=
  rfl

/-- The codec decodes exactly the `obj` and `blob` roots. -/
theorem codec_dom_iff {tree : Named Name} : (codec Name).Dom tree ↔ tree.ObjectRoot := by
  constructor
  · rintro ⟨_, h⟩
    cases tree <;> first | constructor | exact absurd h (by simp [ofNamed?])
  · rintro (_ | _) <;> exact ⟨_, rfl⟩

theorem codec_total : (codec Name).Total := fun _ _ => ⟨_, rfl⟩

theorem codec_canonical : (codec Name).Canonical := fun _ _ h _ => by
  rw [codec_encode, toNamed_of_ofNamed? h]

theorem codec_covers : (codec Name).Covers fun _ => True :=
  (codec Name).covers_of_encodesOn codec_total

theorem codec_decode_rename (names : Name → Next) (tree : Named Name) :
    (codec Next).decode (tree.rename names) = ((codec Name).decode tree).map (rename names) :=
  ofNamed?_rename names tree

theorem codec_encode_rename (names : Name → Next) (object : NamedObject Name) :
    (codec Next).encode (object.rename names) = ((codec Name).encode object).map (Named.rename names) := by
  simp

theorem codec_decode_erase (tree : Named Name) :
    ValueObject.codec.decode tree.erase = ((codec Name).decode tree).map erase :=
  ofValue?_erase tree

/-! ## PERs along the codec -/

/-- Pulled back along the codec, `exact` is equality on object roots. -/
theorem pullPER_exact_rel {left right : Named Name} :
    ((codec Name).pullPER (exact Name).toPER).rel left right ↔ left = right ∧ left.ObjectRoot := by
  rw [← codec_dom_iff]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨(toNamed_of_ofNamed? ha).symm.trans (toNamed_of_ofNamed? hb), a, ha⟩
  · rintro ⟨rfl, a, ha⟩
    exact ⟨a, a, ha, ha, rfl⟩

/-- Pulled back along the codec, `erased` is equality of erasures on object roots. -/
theorem pullPER_erased_rel {left right : Named Name} :
    ((codec Name).pullPER (erased Name).toPER).rel left right ↔
      left.ObjectRoot ∧ right.ObjectRoot ∧ left.erase = right.erase := by
  rw [← codec_dom_iff, ← codec_dom_iff]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
    rw [← toNamed_of_ofNamed? ha, ← toNamed_of_ofNamed? hb, ← toValue_erase, ← toValue_erase]
    exact congrArg ValueObject.toValue h
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩
    refine ⟨a, b, ha, hb, ValueObject.toValue_injective ?_⟩
    rw [toValue_erase, toValue_erase, toNamed_of_ofNamed? ha, toNamed_of_ofNamed? hb, h]

/-- The pulled-back `erased` is preserved and reflected by every renaming of trees. -/
theorem pullPER_erased_rename_iff (names : Name → Next) {left right : Named Name} :
    ((codec Next).pullPER (erased Next).toPER).rel (left.rename names) (right.rename names) ↔
      ((codec Name).pullPER (erased Name).toPER).rel left right := by
  have root : ∀ tree : Named Name, (tree.rename names).ObjectRoot ↔ tree.ObjectRoot := fun tree => by
    rw [← codec_dom_iff, ← codec_dom_iff]
    simp [Decoder.Dom]
  simp only [pullPER_erased_rel, root, Named.erase_rename]

/-- The codec is canonical, so image and pullback of a PER agree. -/
theorem pushPER_eq_pullPER (R : Formats.PER (NamedObject Name)) :
    (codec Name).pushPER R = (codec Name).pullPER R :=
  (Codec.pullPER_eq_pushPER_of_canonical codec_canonical R).symm

/-! ## Transported formats -/

/-- The generated PER of a transported fixed-name format is the direct pullback. -/
theorem transportFixed_per (X : FixedParserFormat Name) :
    ((ParseAST.CarrierObj.perFunctor _).obj ((transportFixed Name).obj X)).toPER =
      (codec Name).pullPER (ParseAST.perOf X.rel).toPER :=
  (codec Name).generated_eq_direct X.rel fun _ _ => codec_covers trivial

/-- Along the object codec, the PER generated after reindexing and the direct
pullback agree for every format: `pullComparison` is an isomorphism. -/
instance codec_pullComparison_isIso (X : Silmaril.EncCat (NamedObject Name)) :
    IsIso ((pullComparison (codec Name).decode).app X) :=
  Transport.pullComparison_isIso _ X ((codec Name).generated_eq_direct X.rel fun _ _ => codec_covers trivial)

/-- Hence `generatedPullPER` and `directPullPER` are isomorphic along the object codec. -/
noncomputable def generatedDirectIso (Name : Type) :
    generatedPullPER (codec Name).decode ≅ directPullPER (codec Name).decode :=
  NatIso.ofComponents (fun X => asIso ((pullComparison (codec Name).decode).app X))
    fun f => (pullComparison (codec Name).decode).naturality f

/-- Transport at a fixed name is fully faithful (#9616, through #9613's isomorphisms). -/
def transportFixedFullyFaithful (Name : Type) : (transportFixed Name).FullyFaithful :=
  (ParseAST.CarrierObj.encCatEquiv _).fullyFaithfulFunctor.comp
    (((codec Name).pullFormatFullyFaithful codec_covers).comp
      (ParseAST.CarrierObj.encCatEquiv _).symm.fullyFaithfulFunctor)

/-- Transport does not change the represented quotient (#9616's `pullPERIso`). -/
noncomputable def transportPERIso (X : FixedParserFormat Name) :
    Iso (C := Formats.PerCat) ⟨Named Name, (codec Name).pullPER (ParseAST.perOf X.rel).toPER⟩
      ⟨NamedObject Name, (ParseAST.perOf X.rel).toPER⟩ :=
  (codec Name).pullPERIso _ fun _ _ => codec_covers trivial

namespace ParserFormat

@[simp] theorem transport_map_carrier {X Y : ParserFormat} (f : X ⟶ Y) :
    (transport.map f).carrier = Named.rename f.names := rfl

@[simp] theorem transport_map_ast {X Y : ParserFormat} (f : X ⟶ Y) : (transport.map f).ast = f.ast := rfl

/-- At a fixed name, varying-name transport is fixed-carrier transport on objects. -/
theorem transport_obj_fixed (Name : Type) (X : FixedParserFormat Name) :
    transport.obj ((fixed Name).obj X) = (ParseAST.CarrierObj.incl _).obj ((transportFixed Name).obj X) := rfl

/-- and on morphisms: the carrier map is the identity and the AST map is unchanged. -/
theorem transport_map_fixed {Name : Type} {X Y : FixedParserFormat Name} (f : X ⟶ Y) :
    (transport.map ((fixed Name).map f)).carrier = id ∧
      (transport.map ((fixed Name).map f)).ast = ((transportFixed Name).map f).ast :=
  ⟨funext fun tree => Named.rename_id tree, rfl⟩

/-- The generated PER of a transported format is the direct pullback. -/
theorem transport_per (X : ParserFormat) :
    (ParseAST.perFunctor.obj (transport.obj X)).per.toPER =
      (codec X.Name).pullPER (ParseAST.perOf X.rel).toPER :=
  (codec X.Name).generated_eq_direct X.rel fun _ _ => codec_covers trivial

/-- The carrier map determines the injection on names. -/
instance : transport.Faithful where
  map_injective {_ _} {f g} h := Hom.ext
    (Function.Embedding.ext fun name => by
      have := congrFun (congrArg ParseAST.Hom.carrier h) (Tree.blob name .empty)
      exact (Tree.blob.inj this).1)
    (congrArg ParseAST.Hom.ast h)

end ParserFormat

/-- Renaming along an injection, then erasing, is erasing. -/
theorem transport_map_comp_eraseTransportSquare (X : ValueObject.ParserFormat) (names : Name ↪ Next) :
    ParserFormat.transport.map (ofValueParserHom X names) ≫ eraseTransportSquare Next X =
      eraseTransportSquare Name X :=
  ParseAST.Hom.ext (funext (Named.erase_rename names)) rfl

end NamedObject

end Silmaril.Formats.Dasl
