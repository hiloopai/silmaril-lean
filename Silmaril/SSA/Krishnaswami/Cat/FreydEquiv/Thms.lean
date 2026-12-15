module

public import Silmaril.SSA.Krishnaswami.Cat.FreydToIndexed.Thms
public import Silmaril.SSA.Krishnaswami.Cat.IndexedToFreyd.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Cat.FreydEquiv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/FreydEquiv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Freyd categories and indexed Freyd categories are the same (proofs.md §1.7(b))

`SSA/Cat/FreydToIndexed.lean` turns a Freyd category over a distributive category `V` into an
indexed Freyd category (`Freyd.toIndexed`, `ElgotFreyd.toIndexed`; proofs.md §1.4, §1.6) and
`SSA/Cat/IndexedToFreyd.lean` goes back (`IndexedFreyd.toFreyd`,
`IndexedElgotFreyd.toElgotFreyd`; proofs.md §1.7(a)).  This file proves proofs.md §1.7(b): the
two constructions are mutually inverse, as equalities of structures.

* `Freyd.toIndexed_toFreyd : F.toIndexed.toFreyd = F`
* `IndexedFreyd.toFreyd_toIndexed : K.toFreyd.toIndexed = K`
* `ElgotFreyd.toIndexed_toElgotFreyd : F.toIndexed.toElgotFreyd = F`
* `IndexedElgotFreyd.toElgotFreyd_toIndexed : K.toElgotFreyd.toIndexed = K`
* `freydEquivIndexed V : Freyd V ≃ IndexedFreyd V` and
  `elgotFreydEquivIndexed V : ElgotFreyd V ≃ IndexedElgotFreyd V`.

Both translations keep the family `Hom` of computations definitionally, and the law fields are
proofs, so each equality reduces to: every operation comes back unchanged.  The extensionality
lemmas `Freyd.ext_heq`, `IndexedFreyd.ext_heq`, `ElgotFreyd.ext_heq` and
`IndexedElgotFreyd.ext_heq` state this reduction; the lemmas `Freyd.toIndexed_toFreyd_*`,
`IndexedFreyd.toFreyd_toIndexed_*`, `ElgotFreyd.toIndexed_toElgotFreyd_dagger` and
`IndexedElgotFreyd.toElgotFreyd_toIndexed_iter` say, operation by operation, why it comes back.
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-! ## Extensionality

The operations are compared by `HEq` because their types mention `Hom`; in the applications
below the two families `Hom` are definitionally equal and each `HEq` is an equality. -/

/-- Two Freyd categories with the same computations and the same operations are equal. -/
theorem Freyd.ext_heq {F G : Freyd.{w} V} (hHom : F.Hom = G.Hom)
    (hcomp : HEq (@F.comp) (@G.comp)) (hJ : HEq (@F.J) (@G.J))
    (hact : HEq (@F.act) (@G.act)) (hcopair : HEq (@F.copair) (@G.copair)) : F = G :=
  Freyd.proof_ext_heq hHom hcomp hJ hact hcopair

/-- Two indexed Freyd categories with the same computations and the same operations are
equal. -/
theorem IndexedFreyd.ext_heq {K L : IndexedFreyd.{w} V} (hHom : K.Hom = L.Hom)
    (hreidx : HEq (@K.reidx) (@L.reidx)) (hpure : HEq (@K.pure) (@L.pure))
    (hbind : HEq (@K.bind) (@L.bind)) (hcase : HEq (@K.case) (@L.case))
    (habort : HEq (@K.abort) (@L.abort)) : K = L :=
  IndexedFreyd.proof_ext_heq hHom hreidx hpure hbind hcase habort

/-- Two Elgot Freyd categories with the same underlying Freyd category and the same iteration
operator are equal. -/
theorem ElgotFreyd.ext_heq {F G : ElgotFreyd.{w} V} (h : F.toFreyd = G.toFreyd)
    (hdagger : HEq (@F.dagger) (@G.dagger)) : F = G :=
  ElgotFreyd.proof_ext_heq h hdagger

/-- Two indexed Elgot Freyd categories with the same underlying indexed Freyd category and the
same iteration operator are equal. -/
theorem IndexedElgotFreyd.ext_heq {K L : IndexedElgotFreyd.{w} V}
    (h : K.toIndexedFreyd = L.toIndexedFreyd) (hiter : HEq (@K.iter) (@L.iter)) : K = L :=
  IndexedElgotFreyd.proof_ext_heq h hiter

/-! ## Freyd ⟹ indexed ⟹ Freyd -/

namespace Freyd

variable (F : Freyd.{w} V) {Δ A B C : V}

/-- Composition comes back: `bind f (π₂* g) = f ; g`.  This is `Freyd.comp_eq_bind`. -/
theorem toIndexed_toFreyd_comp (f : F.Hom A B) (g : F.Hom B C) :
    F.toIndexed.toFreyd.comp f g = F.comp f g :=
  proof_toIndexed_toFreyd_comp F f g

/-- `J` comes back, by definition. -/
theorem toIndexed_toFreyd_J (v : A ⟶ B) : F.toIndexed.toFreyd.J v = F.J v := rfl

/-- The action comes back: `bind (π₂* f) ⌈π₁ ▷ B⌉ = Δ ⋉ f`.  This is `Freyd.act_eq_bind`. -/
theorem toIndexed_toFreyd_act (Δ : V) (f : F.Hom A B) :
    F.toIndexed.toFreyd.act Δ f = F.act Δ f :=
  proof_toIndexed_toFreyd_act F Δ f

/-- Copairing comes back: both sides have the components `f` and `g`, by the coproduct laws of
`F.toIndexed.toFreyd` and of `F`, and `copair_ext` applies. -/
theorem toIndexed_toFreyd_copair (f : F.Hom A C) (g : F.Hom B C) :
    F.toIndexed.toFreyd.copair f g = F.copair f g :=
  proof_toIndexed_toFreyd_copair F f g

/-- A Freyd category is the Freyd category of its indexed Freyd category
(proofs.md §1.7(b)). -/
theorem toIndexed_toFreyd : F.toIndexed.toFreyd = F :=
  proof_toIndexed_toFreyd F

end Freyd

/-! ## Indexed ⟹ Freyd ⟹ indexed -/

namespace IndexedFreyd

variable (K : IndexedFreyd.{w} V) {Δ Δ' A B C : V}

/-- Reindexing comes back: `⌈u⌉ ; f = u* f`, by the left unit law (F1). -/
theorem toFreyd_toIndexed_reidx (u : Δ' ⟶ Δ) (f : K.Hom Δ A) :
    K.toFreyd.toIndexed.reidx u f = K.reidx u f :=
  proof_toFreyd_toIndexed_reidx K u f

/-- Pure computations come back, by definition. -/
theorem toFreyd_toIndexed_pure (v : Δ ⟶ A) : K.toFreyd.toIndexed.pure v = K.pure v := rfl

/-- Sequencing comes back: `⌈⟨id, id⟩⌉ ; (Δ ⋉ f) ; g = bind f g`, by (F1)–(F3). -/
theorem toFreyd_toIndexed_bind (f : K.Hom Δ A) (g : K.Hom (Δ ⊗ A) B) :
    K.toFreyd.toIndexed.bind f g = K.bind f g :=
  proof_toFreyd_toIndexed_bind K f g

/-- Copairing in a context comes back: both sides have the components `g₁` and `g₂`, and
`case_ext` applies. -/
theorem toFreyd_toIndexed_case (g₁ : K.Hom (Δ ⊗ A) C) (g₂ : K.Hom (Δ ⊗ B) C) :
    K.toFreyd.toIndexed.case g₁ g₂ = K.case g₁ g₂ :=
  proof_toFreyd_toIndexed_case K g₁ g₂

/-- `abort` comes back, by `abort_ext`. -/
theorem toFreyd_toIndexed_abort :
    (K.toFreyd.toIndexed.abort : K.Hom (Δ ⊗ 𝟘_ V) C) = K.abort :=
  proof_toFreyd_toIndexed_abort K

/-- An indexed Freyd category is the indexed Freyd category of its Freyd category
(proofs.md §1.7(b)). -/
theorem toFreyd_toIndexed : K.toFreyd.toIndexed = K :=
  proof_toFreyd_toIndexed K

end IndexedFreyd

/-! ## The same with iteration -/

namespace ElgotFreyd

open Distributive (inl inr desc)

variable (F : ElgotFreyd.{w} V) {A B : V}

/-- The loop body `ĝ` of a computation `g = J π₂ ; f` that ignores its context `𝟙`, followed by
`J (id + π₂)`, is `g`. -/
theorem hat_reidx_snd_comp (f : F.Hom A (B ⊕ₒ A)) :
    F.comp (F.hat (F.reidx (snd (𝟙_ V) A) f))
        (F.J (desc (inl B A) (snd (𝟙_ V) A ≫ inr B A))) =
      F.comp (F.J (snd (𝟙_ V) A)) f :=
  proof_hat_reidx_snd_comp F f

/-- Iteration comes back: `⟨!, id⟩ ; (J π₂ ; f)^† = f†`, by uniformity with `h = π₂`. -/
theorem toIndexed_toElgotFreyd_dagger (f : F.Hom A (B ⊕ₒ A)) :
    F.toIndexed.toElgotFreyd.dagger f = F.dagger f :=
  proof_toIndexed_toElgotFreyd_dagger F f

/-- An Elgot Freyd category is the Elgot Freyd category of its indexed Elgot Freyd category
(proofs.md §1.7(b)). -/
theorem toIndexed_toElgotFreyd : F.toIndexed.toElgotFreyd = F := by
  refine ElgotFreyd.ext_heq (F.toFreyd.toIndexed_toFreyd) (heq_of_eq ?_)
  funext A B f
  exact F.toIndexed_toElgotFreyd_dagger f

end ElgotFreyd

namespace IndexedElgotFreyd

variable (K : IndexedElgotFreyd.{w} V) {Δ A B : V}

/-- Iteration comes back: `(ĝ)† = g‡`, where `†` is iteration in the context `𝟙`.  This is
`IndexedElgotFreyd.iter_eq_dagger`, after sequencing has come back. -/
theorem toElgotFreyd_toIndexed_iter (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    K.toElgotFreyd.toIndexed.iter g = K.iter g :=
  (congrArg K.dagger (K.toIndexedFreyd.toFreyd_toIndexed_bind g _)).trans
    (K.iter_eq_dagger g).symm

/-- An indexed Elgot Freyd category is the indexed Elgot Freyd category of its Elgot Freyd
category (proofs.md §1.7(b)). -/
theorem toElgotFreyd_toIndexed : K.toElgotFreyd.toIndexed = K := by
  refine IndexedElgotFreyd.ext_heq (K.toIndexedFreyd.toFreyd_toIndexed) (heq_of_eq ?_)
  funext Δ A B g
  exact K.toElgotFreyd_toIndexed_iter g

end IndexedElgotFreyd

/-! ## The equivalences -/

variable (V)

/-- Freyd categories over `V` (with distributive coproducts) are the indexed Freyd categories
over `V` (proofs.md §1.7). -/
def freydEquivIndexed : Freyd.{w} V ≃ IndexedFreyd.{w} V where
  toFun F := F.toIndexed
  invFun K := K.toFreyd
  left_inv F := F.toIndexed_toFreyd
  right_inv K := K.toFreyd_toIndexed

/-- Elgot Freyd categories over `V` are the indexed Elgot Freyd categories over `V`
(proofs.md §1.7). -/
def elgotFreydEquivIndexed : ElgotFreyd.{w} V ≃ IndexedElgotFreyd.{w} V where
  toFun F := F.toIndexed
  invFun K := K.toElgotFreyd
  left_inv F := F.toIndexed_toElgotFreyd
  right_inv K := K.toElgotFreyd_toIndexed

end SSA
