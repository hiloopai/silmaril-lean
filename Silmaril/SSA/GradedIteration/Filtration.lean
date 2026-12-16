module

public import Silmaril.SSA.GradedIteration.Defs
public import Silmaril.SSA.Krishnaswami.Cat.IndexedFreyd.Thms

/-!
# Restricting an indexed Elgot Freyd category by effect

Every grade supports sequencing, context change and case distinction.
Only fixed points of the loop closure have to support iteration.
All equations and pure-map uniformity are inherited from the ambient model.
-/

@[expose] public section

namespace SSA.GradedIteration

open CategoryTheory MonoidalCategory

universe u v w w' g
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {G : Type g} [SemilatticeSup G]

/-- A filtration of the native computations. No faithfulness of pure maps,
representability of subobjects or commutation of effects is required. -/
structure Filtration (K : IndexedElgotFreyd.{w} V) (c : ClosureOperator G) where
  allowed : G → ∀ {X Y}, K.Hom X Y → Prop
  mono {a b X Y} {f : K.Hom X Y} : a ≤ b → allowed a f → allowed b f
  pure (q : G) {X Y} (f : X ⟶ Y) : allowed q (K.pure f)
  reidx {q X Y Z} (u : X ⟶ Y) {f : K.Hom Y Z} : allowed q f → allowed q (K.reidx u f)
  bind {q X Y Z} {f : K.Hom X Y} {h : K.Hom (X ⊗ Y) Z} :
    allowed q f → allowed q h → allowed q (K.bind f h)
  cases {q X A B C} {f : K.Hom (X ⊗ A) C} {h : K.Hom (X ⊗ B) C} :
    allowed q f → allowed q h → allowed q (K.case f h)
  iter {q X A B} {f : K.Hom (X ⊗ A) (B ⊕ₒ A)} : c q = q → allowed q f → allowed q (K.iter f)

namespace Filtration

variable {K : IndexedElgotFreyd.{w} V} {c : ClosureOperator G} (F : Filtration K c)
  {q a b : G} {X Y Z A B : V}

theorem abort : F.allowed q (K.abort : K.Hom (X ⊗ 𝟘_ V) Y) := by
  rw [K.toIndexedFreyd.abort_eq_pure]
  exact F.pure _ _

theorem sequence {f : K.Hom X Y} {h : K.Hom (X ⊗ Y) Z}
    (hf : F.allowed a f) (hh : F.allowed b h) : F.allowed (a ⊔ b) (K.bind f h) :=
  F.bind (F.mono le_sup_left hf) (F.mono le_sup_right hh)

theorem iterate {f : K.Hom (X ⊗ A) (B ⊕ₒ A)} (hf : F.allowed q f) :
    F.allowed (c q) (K.iter f) :=
  F.iter (c.idempotent _) (F.mono (c.le_closure _) hf)

/-- At a fixed grade these are subtypes of the original homs. -/
def fiber (q : G) : IndexedFreyd.{w} V where
  Hom X Y := {f : K.Hom X Y // F.allowed q f}
  reidx u f := ⟨K.reidx u f.val, F.reidx u f.property⟩
  pure f := ⟨K.pure f, F.pure q f⟩
  bind f h := ⟨K.bind f.val h.val, F.bind f.property h.property⟩
  case f h := ⟨K.case f.val h.val, F.cases f.property h.property⟩
  abort := ⟨K.abort, F.abort⟩
  reidx_id f := Subtype.ext (K.reidx_id f.val)
  reidx_comp u v f := Subtype.ext (K.reidx_comp u v f.val)
  reidx_pure u v := Subtype.ext (K.reidx_pure u v)
  pure_bind v h := Subtype.ext (K.pure_bind v h.val)
  bind_pure f := Subtype.ext (K.bind_pure f.val)
  bind_assoc f h k := Subtype.ext (K.bind_assoc f.val h.val k.val)
  reidx_bind u f h := Subtype.ext (K.reidx_bind u f.val h.val)
  inl_case f h := Subtype.ext (K.inl_case f.val h.val)
  inr_case f h := Subtype.ext (K.inr_case f.val h.val)
  case_ext hl hr := Subtype.ext (K.case_ext (congrArg Subtype.val hl) (congrArg Subtype.val hr))
  abort_ext f h := Subtype.ext (K.abort_ext f.val h.val)

/-- Closed grades themselves give models of *all* the native iteration equations. -/
def closedFiber (hq : c q = q) : IndexedElgotFreyd.{w} V where
  toIndexedFreyd := F.fiber q
  iter f := ⟨K.iter f.val, F.iter hq f.property⟩
  reidx_iter u f := Subtype.ext (K.reidx_iter u f.val)
  iter_fix f := Subtype.ext (K.iter_fix f.val)
  iter_bind f h := Subtype.ext (K.iter_bind f.val h.val)
  iter_codiag f := Subtype.ext (K.iter_codiag f.val)
  iter_unif u f h he := Subtype.ext (K.iter_unif u f.val h.val (congrArg Subtype.val he))

/-- Pull back bounds along the same equivalence that transports iteration. -/
def comap {J : IndexedFreyd.{w'} V} (e : J.Equiv K.toIndexedFreyd) :
    Filtration (J.withIter (IterOn.ofEquiv K e)) c where
  allowed a _ _ f := F.allowed a (e.fwd f)
  mono h hf := F.mono h hf
  pure a _ _ v := (e.fwd_pure v).symm ▸ F.pure a v
  reidx u _ hf := (e.fwd_reidx u _).symm ▸ F.reidx u hf
  bind hf hh := (e.fwd_bind _ _).symm ▸ F.bind hf hh
  cases hf hh := (e.fwd_case _ _).symm ▸ F.cases hf hh
  iter hc hf := (e.fwd_inv _).symm ▸ F.iter hc hf

/-- The transported grade keeps *exactly* the arrows of the original grade. -/
def comapHom {J : IndexedFreyd.{w'} V} (e : J.Equiv K.toIndexedFreyd) (q : G) :
    ((F.comap e).fiber q).Hom X Y ≃ (F.fiber q).Hom X Y where
  toFun f := ⟨e.fwd f.val, f.property⟩
  invFun f := ⟨e.inv f.val, show F.allowed q (e.fwd (e.inv f.val)) from
    (e.fwd_inv f.val).symm ▸ f.property⟩
  left_inv f := Subtype.ext (e.inv_fwd f.val)
  right_inv f := Subtype.ext (e.fwd_inv f.val)

end Filtration
end SSA.GradedIteration
