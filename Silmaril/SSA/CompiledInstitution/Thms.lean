module

public import Silmaril.SSA.CompiledInstitution.Defs
public import Silmaril.SSA.IndexedProducts.Institution

/-! The exact image of a natural, surjective compilation of sentences.
Only identical target syntax is identified. The original satisfaction
test descends to the quotient by preservation and reflection. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Image

open CategoryTheory Opposite Logic.Institution _root_.SSA

universe m n s

variable {X Y : Sig ⥤ Type s} (q : X ⟶ Y) {S T : Sig}

/-- The effect, context and result in a compiled sentence are part of this key. -/
abbrev Classes (S : Sig) := Quotient (Setoid.ker (q.app S))

def classOf (e : X.obj S) : Classes q S := Quotient.mk _ e

theorem class_eq (e d : X.obj S) :
    classOf q e = classOf q d ↔ q.app S e = q.app S d := Quotient.eq

def map (f : S ⟶ T) : Classes q S → Classes q T :=
  Quotient.map (X.map f) (fun a b (h : q.app S a = q.app S b) =>
    (q.naturality_apply f a).trans ((congrArg (Y.map f) h).trans (q.naturality_apply f b).symm))

def sentences : Sig ⥤ Type s where
  obj := Classes q
  map f := ↾(map q f)
  map_id S := by
    apply ConcreteCategory.hom_ext; intro x
    exact Quotient.inductionOn x fun a => congrArg (classOf q) (X.map_id_apply S a)
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro x
    exact Quotient.inductionOn x fun a => congrArg (classOf q) (X.map_comp_apply f g a)

variable (onto : ∀ S, Function.Surjective (q.app S))

/-- Inversion only chooses a representative inside a uniquely determined class. -/
noncomputable def equiv (S : Sig) : Classes q S ≃ Y.obj S :=
  Setoid.quotientKerEquivOfSurjective (q.app S) (onto S)

theorem compile_class (e : X.obj S) : equiv q onto S (classOf q e) = q.app S e := rfl

theorem read_compile (e : X.obj S) : (equiv q onto S).symm (q.app S e) = classOf q e :=
  (equiv q onto S).symm_apply_apply (classOf q e)

theorem compile_read (y : Y.obj S) : equiv q onto S ((equiv q onto S).symm y) = y :=
  (equiv q onto S).apply_symm_apply y

theorem natural (f : S ⟶ T) (x : Classes q S) :
    equiv q onto T (map q f x) = Y.map f (equiv q onto S x) :=
  Quotient.inductionOn x (q.naturality_apply f)

theorem read_map (f : S ⟶ T) (y : Y.obj S) :
    (equiv q onto T).symm (Y.map f y) = map q f ((equiv q onto S).symm y) := by
  apply (equiv q onto T).injective
  rw [compile_read, natural, compile_read]

section Satisfaction

variable (A : ClassicInstitution.{1,0,s,m,n} Sig) (q : A.Sen ⟶ Y)
  (test : ∀ S, A.Mod.obj (op S) → Y.obj S → Prop)
  (adequate : ∀ S M e, test S M (q.app S e) ↔ A.Sat S M e)
  (onto : ∀ S, Function.Surjective (q.app S))

/-- Truth of a source class depends only on the original interpreter. -/
def quotient : ClassicInstitution Sig where
  Sen := sentences q
  Mod := A.Mod
  Sat S M := Quotient.lift (A.Sat S M) fun a b (h : q.app S a = q.app S b) =>
    propext ((adequate S M a).symm.trans (h ▸ adequate S M b))
  satisfaction f M x := Quotient.inductionOn x (A.satisfaction f M)

/-- The target evaluates raw code directly. No inverse is used at runtime. -/
def target : ClassicInstitution Sig where
  Sen := Y
  Mod := A.Mod
  Sat := test
  satisfaction f M y := by
    obtain ⟨x, rfl⟩ := onto _ y
    rw [← q.naturality_apply, adequate, adequate, A.satisfaction]

noncomputable def iso :
    (quotient A q test adequate).toRoomFunctor ≅ (target A q test adequate onto).toRoomFunctor :=
  NatIso.ofComponents
    (fun S => IndexedProducts.roomIso (equiv q onto S) (Iso.refl _)
      (fun M x => Quotient.inductionOn x (adequate S M)))
    (fun f => Room.hom_ext (funext (natural q onto f)) rfl)

end Satisfaction
end Silmaril.SSA.CompiledInstitution.Image
