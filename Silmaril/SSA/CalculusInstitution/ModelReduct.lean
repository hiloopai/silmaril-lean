module

public import Silmaril.SSA.CalculusInstitution.ModelIso
public import Silmaril.SSA.CalculusInstitution.Monadic

/-! # Signature change in the groupoid of interpretations -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd

open CategoryTheory Opposite _root_.SSA Silmaril.Logic.Institution

universe w v u i d

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {S T U : Sig}

private theorem fwd_retype {K L : IndexedElgotFreyd.{w} V}
    (e : K.toIndexedFreyd.Equiv L.toIndexedFreyd) {A B A' B' : V}
    (s : A = A') (t : B = B') (x : K.Hom A' B') :
    e.fwd (retype K.Hom s t x) = retype L.Hom s t (e.fwd x) := by
  cases s; cases t; rfl

/-- Reduct commutes with transport of an interpretation, even when the image of
a base sort is a compound type. This does not require preservation of iteration. -/
theorem map_restrict {K L : IndexedElgotFreyd.{w} V}
    (e : K.toIndexedFreyd.Equiv L.toIndexedFreyd) (f : SigMap S T) (I : Interp T K) :
    (restrict f I).map e = restrict f (I.map e) :=
  interp_ext rfl (fun _ => .rfl) (fun p => heq_of_eq (fwd_retype e
    ((restrict_ty f I _).trans (congrArg I.ty (f.esrc p)))
    ((restrict_ty f I _).trans (congrArg I.ty (f.etrg p))) (I.eop (f.eop p))))

variable {H : Type i} {K : H → IndexedElgotFreyd.{w} V}

def Model.restrict (f : SigMap S T) (I : Model K T) : Model K S :=
  ⟨I.bg, Freyd.restrict f I.interp⟩

theorem Model.restrict_comp (f : SigMap S T) (g : SigMap T U) (I : Model K U) :
    I.restrict (f.comp g) = (I.restrict g).restrict f :=
  congrArg (Model.mk I.bg) (Freyd.restrict_comp f g I.interp)

def ModelIso.restrict (f : SigMap S T) {I J : Model K T} (e : ModelIso I J) :
    ModelIso (I.restrict f) (J.restrict f) :=
  ⟨e.equiv, e.map_iter, (map_restrict e.equiv f I.interp).trans
    (congrArg (Freyd.restrict f) e.primitives)⟩

theorem ModelIso.hext {I J I' J' : Model K S} {e : ModelIso I J} {f : ModelIso I' J'}
    (hi : I = I') (hj : J = J') (he : HEq e.equiv f.equiv) : HEq e f := by
  subst I' J'; cases e; cases f
  cases eq_of_heq he; rfl

variable (K)

/-- On morphisms, retain both directions of the same effect isomorphism. -/
def reduct (f : SigMap S T) : Model K T ⥤ Model K S where
  obj := Model.restrict f
  map := ModelIso.restrict f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting instructions cannot identify distinct changes of representation. -/
instance (f : SigMap S T) : (reduct K f).Faithful where
  map_injective h := by
    have he := congrArg ModelIso.equiv h
    exact eq_of_heq (ModelIso.hext rfl rfl (heq_of_eq he))

theorem reduct_comp (f : SigMap S T) (g : SigMap T U) :
    reduct K (f.comp g) = reduct K g ⋙ reduct K f :=
  Functor.hext (Model.restrict_comp f g)
    (fun I J _ => ModelIso.hext (I.restrict_comp f g) (J.restrict_comp f g) .rfl)

/-- The entire model category, contravariantly functorial in the signature. -/
def groupoids : Sigᵒᵖ ⥤ Cat where
  obj S := Cat.of (Model K S.unop)
  map f := (reduct K f.unop).toCatHom
  map_id _ := rfl
  map_comp f g := congrArg Functor.toCatHom (reduct_comp K g.unop f.unop)

/-- Change the index of the background, keeping all computation maps. -/
def modelInclusion {H' : Type i} (k : H' → H) (S : Sig) :
    Model (K ∘ k) S ⥤ Model K S where
  obj I := ⟨k I.bg, I.interp⟩
  map e := ⟨e.equiv, e.map_iter, e.primitives⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def inclusionFullyFaithful {H' : Type i} (k : H' → H) (S : Sig) :
    (modelInclusion K k S).FullyFaithful where
  preimage e := ⟨e.equiv, e.map_iter, e.primitives⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

def groupoidInclusion {H' : Type i} (k : H' → H) :
    groupoids (K ∘ k) ⟶ groupoids K where
  app S := (modelInclusion K k S.unop).toCatHom
  naturality _ _ _ := rfl

def world (x : H) : World.{w, v, u} := ⟨V, K x⟩

/-- The inclusion has all the model objects. It keeps only identity arrows
in the domain. -/
def discreteInclusion : interpretations (world K) ⋙ typeToCat ⟶ groupoids K where
  app _ := (Discrete.functor fun I => Model.mk I.1 I.2).toCatHom
  naturality _ _ _ := congrArg Functor.toCatHom (Discrete.functor_ext fun _ => rfl)

variable {L : Language.{1, 0, 0} Sig} (F : Fragment.{w, v, u, d} L)

/-- Use all interpretation isomorphisms over the common value category. -/
def Fragment.withIsos : Semantics L where
  models := groupoids K
  Den M := F.Den (world K M.bg) M.interp
  eval M _ := F.eval (world K M.bg) M.interp

def Fragment.toDiscrete :
    Inst.CoHom (F.withIsos K).inst (F.inFamily (world K)).inst :=
  Semantics.comorphism _ _ (fun _ => id) (discreteInclusion K) (fun _ _ _ => Iff.rfl)

/-- The additional model arrows leave consequence with premises unchanged. -/
theorem Fragment.entails_discrete_iff (Γ : Set (Sentence L S)) (p : Sentence L S) :
    ((F.withIsos K).room S).Entails Γ p ↔ ((F.inFamily (world K)).room S).Entails Γ p :=
  ⟨fun h M => h ⟨M.as.1, M.as.2⟩, fun h M => h ⟨⟨M.bg, M.interp⟩⟩⟩

def Fragment.reindexIsos {H' : Type i} (k : H' → H) :
    Inst.CoHom (F.withIsos K).inst (F.withIsos (K ∘ k)).inst :=
  Semantics.comorphism _ _ (fun _ => id) (groupoidInclusion K k) (fun _ _ _ => Iff.rfl)

def Fragment.categoricalIsos (V : Type u)
    [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V] : Semantics L :=
  F.withIsos (id : IndexedElgotFreyd.{w} V → _)

/-- Lift the index to the universe of all indexed Elgot Freyd structures on `V`. -/
def monadBackground (T : ULift.{v + 1} (StrongElgotMonad V)) : IndexedElgotFreyd.{v} V :=
  T.down.toIndexedElgotFreyd

/-- For monads the model morphisms are isomorphisms of the induced Freyd
representations preserving iteration. -/
def Fragment.monadicIsos (F : Fragment.{v, v, u, d} L) (V : Type u)
    [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V] : Semantics L :=
  F.withIsos (monadBackground (V := V))

/-- The Kleisli comparison with its action on model isomorphisms. -/
def Fragment.kleisliIsos (F : Fragment.{v, v, u, d} L) (V : Type u)
    [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V] :
    Inst.CoHom (F.categoricalIsos V).inst (F.monadicIsos V).inst :=
  F.reindexIsos id (monadBackground (V := V))

end Silmaril.SSA.CalculusInstitution.Freyd
