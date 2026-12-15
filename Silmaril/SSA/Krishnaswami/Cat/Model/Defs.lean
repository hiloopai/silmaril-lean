module

public import Silmaril.SSA.Krishnaswami.Cat.IndexedFreyd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/Model.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Models of EEC† (proofs.md §8.1–§8.3)

A model is a category `C` enriched in a distributive category `V`, with products, coproducts,
powers and copowers, and two objects `I` and `R`.

The enrichment is presented through generalized elements: for objects `P`, `Q` of `C` there is
an object `hom P Q` of `V`, and a map `Γ ⟶ hom P Q` of `V` is a *map from `P` to `Q` in context
`Γ`* (the set `C_Γ(P, Q)` of the notes).  Reindexing along `u : Γ' ⟶ Γ` is precomposition in `V`.
Composition `f ⨾ g` is an operation on maps in a context that commutes with reindexing.  By the
Yoneda lemma this is the same as a `V`-enriched category.

Each connective is given by its universal property: maps into (or out of) it in a context
correspond to maps of a simpler kind, by composition with fixed maps.
-/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-- A model of EEC† without iteration (proofs.md §8.1). -/
structure Model (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V] where
  /-- the objects of the computation category -/
  Obj : Type u
  /-- the object of maps from `P` to `Q` -/
  hom : Obj → Obj → V
  /-- identities -/
  id (P : Obj) : 𝟙_ V ⟶ hom P P
  /-- composition of maps in a context, in diagram order -/
  comp {Γ : V} {P Q R : Obj} : (Γ ⟶ hom P Q) → (Γ ⟶ hom Q R) → (Γ ⟶ hom P R)
  /-- composition commutes with reindexing -/
  reidx_comp {Γ' Γ : V} {P Q R : Obj} (u : Γ' ⟶ Γ) (f : Γ ⟶ hom P Q) (g : Γ ⟶ hom Q R) :
    u ≫ comp f g = comp (u ≫ f) (u ≫ g)
  id_comp {Γ : V} {P Q : Obj} (f : Γ ⟶ hom P Q) : comp (toUnit Γ ≫ id P) f = f
  comp_id {Γ : V} {P Q : Obj} (f : Γ ⟶ hom P Q) : comp f (toUnit Γ ≫ id Q) = f
  assoc {Γ : V} {P Q R R' : Obj} (f : Γ ⟶ hom P Q) (g : Γ ⟶ hom Q R) (h : Γ ⟶ hom R R') :
    comp (comp f g) h = comp f (comp g h)
  /-- the unit `I` -/
  I : Obj
  /-- the answer object `R` -/
  R : Obj
  /-- products `Q₁ & Q₂` -/
  prod : Obj → Obj → Obj
  pfst (Q₁ Q₂ : Obj) : 𝟙_ V ⟶ hom (prod Q₁ Q₂) Q₁
  psnd (Q₁ Q₂ : Obj) : 𝟙_ V ⟶ hom (prod Q₁ Q₂) Q₂
  pair {Γ : V} {P Q₁ Q₂ : Obj} : (Γ ⟶ hom P Q₁) → (Γ ⟶ hom P Q₂) → (Γ ⟶ hom P (prod Q₁ Q₂))
  pair_fst {Γ : V} {P Q₁ Q₂ : Obj} (f₁ : Γ ⟶ hom P Q₁) (f₂ : Γ ⟶ hom P Q₂) :
    comp (pair f₁ f₂) (toUnit Γ ≫ pfst Q₁ Q₂) = f₁
  pair_snd {Γ : V} {P Q₁ Q₂ : Obj} (f₁ : Γ ⟶ hom P Q₁) (f₂ : Γ ⟶ hom P Q₂) :
    comp (pair f₁ f₂) (toUnit Γ ≫ psnd Q₁ Q₂) = f₂
  pair_ext {Γ : V} {P Q₁ Q₂ : Obj} {f f' : Γ ⟶ hom P (prod Q₁ Q₂)}
    (h₁ : comp f (toUnit Γ ≫ pfst Q₁ Q₂) = comp f' (toUnit Γ ≫ pfst Q₁ Q₂))
    (h₂ : comp f (toUnit Γ ≫ psnd Q₁ Q₂) = comp f' (toUnit Γ ≫ psnd Q₁ Q₂)) : f = f'
  /-- the terminal object `⊤` -/
  top : Obj
  bang (P : Obj) : 𝟙_ V ⟶ hom P top
  top_ext {Γ : V} {P : Obj} (f f' : Γ ⟶ hom P top) : f = f'
  /-- coproducts `P₁ ⊕ P₂` -/
  coprod : Obj → Obj → Obj
  cinl (P₁ P₂ : Obj) : 𝟙_ V ⟶ hom P₁ (coprod P₁ P₂)
  cinr (P₁ P₂ : Obj) : 𝟙_ V ⟶ hom P₂ (coprod P₁ P₂)
  copair {Γ : V} {P₁ P₂ Q : Obj} : (Γ ⟶ hom P₁ Q) → (Γ ⟶ hom P₂ Q) → (Γ ⟶ hom (coprod P₁ P₂) Q)
  inl_copair {Γ : V} {P₁ P₂ Q : Obj} (g₁ : Γ ⟶ hom P₁ Q) (g₂ : Γ ⟶ hom P₂ Q) :
    comp (toUnit Γ ≫ cinl P₁ P₂) (copair g₁ g₂) = g₁
  inr_copair {Γ : V} {P₁ P₂ Q : Obj} (g₁ : Γ ⟶ hom P₁ Q) (g₂ : Γ ⟶ hom P₂ Q) :
    comp (toUnit Γ ≫ cinr P₁ P₂) (copair g₁ g₂) = g₂
  copair_ext {Γ : V} {P₁ P₂ Q : Obj} {g g' : Γ ⟶ hom (coprod P₁ P₂) Q}
    (h₁ : comp (toUnit Γ ≫ cinl P₁ P₂) g = comp (toUnit Γ ≫ cinl P₁ P₂) g')
    (h₂ : comp (toUnit Γ ≫ cinr P₁ P₂) g = comp (toUnit Γ ≫ cinr P₁ P₂) g') : g = g'
  /-- the initial object `∅` -/
  empty : Obj
  init (Q : Obj) : 𝟙_ V ⟶ hom empty Q
  empty_ext {Γ : V} {Q : Obj} (g g' : Γ ⟶ hom empty Q) : g = g'
  /-- powers `A ⋔ Q` -/
  pow : V → Obj → Obj
  /-- evaluation, a map from `A ⋔ Q` to `Q` in context `A` -/
  ev (A : V) (Q : Obj) : A ⟶ hom (pow A Q) Q
  cur {Γ A : V} {P Q : Obj} : (Γ ⊗ A ⟶ hom P Q) → (Γ ⟶ hom P (pow A Q))
  cur_ev {Γ A : V} {P Q : Obj} (g : Γ ⊗ A ⟶ hom P Q) :
    comp (fst Γ A ≫ cur g) (snd Γ A ≫ ev A Q) = g
  pow_ext {Γ A : V} {P Q : Obj} {f f' : Γ ⟶ hom P (pow A Q)}
    (h : comp (fst Γ A ≫ f) (snd Γ A ≫ ev A Q) = comp (fst Γ A ≫ f') (snd Γ A ≫ ev A Q)) :
    f = f'
  /-- copowers `A · P` -/
  cop : V → Obj → Obj
  /-- coevaluation, a map from `P` to `A · P` in context `A` -/
  inn (A : V) (P : Obj) : A ⟶ hom P (cop A P)
  cocur {Γ A : V} {P Q : Obj} : (Γ ⊗ A ⟶ hom P Q) → (Γ ⟶ hom (cop A P) Q)
  inn_cocur {Γ A : V} {P Q : Obj} (g : Γ ⊗ A ⟶ hom P Q) :
    comp (snd Γ A ≫ inn A P) (fst Γ A ≫ cocur g) = g
  cop_ext {Γ A : V} {P Q : Obj} {g g' : Γ ⟶ hom (cop A P) Q}
    (h : comp (snd Γ A ≫ inn A P) (fst Γ A ≫ g) = comp (snd Γ A ≫ inn A P) (fst Γ A ≫ g')) :
    g = g'

namespace Model

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- The dual model `𝓜⋆ = (V, Cᵒᵖ, R, I)` (proofs.md §8.3): the opposite computation category,
with products and coproducts exchanged, powers and copowers exchanged, and `I` and `R`
exchanged. -/
def dual (M : Model V) : Model V where
  Obj := M.Obj
  hom P Q := M.hom Q P
  id := M.id
  comp f g := M.comp g f
  reidx_comp u f g := M.reidx_comp u g f
  id_comp := M.comp_id
  comp_id := M.id_comp
  assoc f g h := (M.assoc h g f).symm
  I := M.R
  R := M.I
  prod := M.coprod
  pfst := M.cinl
  psnd := M.cinr
  pair := M.copair
  pair_fst := M.inl_copair
  pair_snd := M.inr_copair
  pair_ext := M.copair_ext
  top := M.empty
  bang := M.init
  top_ext := M.empty_ext
  coprod := M.prod
  cinl := M.pfst
  cinr := M.psnd
  copair := M.pair
  inl_copair := M.pair_fst
  inr_copair := M.pair_snd
  copair_ext := M.pair_ext
  empty := M.top
  init := M.bang
  empty_ext := M.top_ext
  pow := M.cop
  ev := M.inn
  cur := M.cocur
  cur_ev := M.inn_cocur
  pow_ext := M.cop_ext
  cop := M.pow
  inn := M.ev
  cocur := M.cur
  inn_cocur := M.cur_ev
  cop_ext := M.pow_ext

/-- `𝓜⋆⋆` is `𝓜`. -/
theorem dual_dual (M : Model V) : M.dual.dual = M := rfl

/-! ## Copowers -/

/-- `X` is a copower of `P` by `A`: maps out of `X` in a context `Γ` correspond to maps out of
`P` in the context `Γ ⊗ A`, by composition with the coevaluation `inn`. -/
structure Copow (M : Model V) (P : M.Obj) (A : V) (X : M.Obj) where
  /-- coevaluation -/
  inn : A ⟶ M.hom P X
  cocur {Γ : V} {Q : M.Obj} : (Γ ⊗ A ⟶ M.hom P Q) → (Γ ⟶ M.hom X Q)
  inn_cocur {Γ : V} {Q : M.Obj} (g : Γ ⊗ A ⟶ M.hom P Q) :
    M.comp (snd Γ A ≫ inn) (fst Γ A ≫ cocur g) = g
  ext {Γ : V} {Q : M.Obj} {g g' : Γ ⟶ M.hom X Q}
    (h : M.comp (snd Γ A ≫ inn) (fst Γ A ≫ g) = M.comp (snd Γ A ≫ inn) (fst Γ A ≫ g')) : g = g'

namespace Copow

variable {M : Model V} {P : M.Obj} {A : V} {X : M.Obj} (c : Copow M P A X)

/-- β, reindexed. -/
theorem comp_inn_cocur {Γ' Γ : V} {Q : M.Obj} (u : Γ' ⟶ Γ) (v : Γ' ⟶ A)
    (g : Γ ⊗ A ⟶ M.hom P Q) : M.comp (v ≫ c.inn) (u ≫ c.cocur g) = lift u v ≫ g := by
  have h := congrArg (fun k => lift u v ≫ k) (c.inn_cocur g)
  simpa [M.reidx_comp] using h

/-- The copower given by the model. -/
def free (M : Model V) (P : M.Obj) (A : V) : Copow M P A (M.cop A P) where
  inn := M.inn A P
  cocur := M.cocur
  inn_cocur := M.inn_cocur
  ext := M.cop_ext

/-- The initial object is a copower by `𝟘` (proofs.md §8.4(a)). -/
def zero (M : Model V) (P : M.Obj) : Copow M P (𝟘_ V) M.empty where
  inn := Distributive.fromZero _
  cocur {Γ} Q _ := toUnit Γ ≫ M.init Q
  inn_cocur _ := Distributive.abort_ext _ _
  ext _ := M.empty_ext _ _

end Copow

end Model

end SSA
