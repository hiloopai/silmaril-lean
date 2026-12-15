module

public import Silmaril.SSA.Krishnaswami.Model.KleisliModel.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.KleisliModel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/KleisliModel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

open TypeMonad

namespace KleisliModel

open TypeModel (hom_ext' congr_app)

section Monad

variable (T : Monad (Type u))

theorem copFree_freeCop (A : Type u) :
    (copFree T A).comp (freeCop T A) = Alg.Hom.id (Alg.cop A (Alg.free T PUnit)) :=
  proof_copFree_freeCop T A

/-- Cocurrying, read through `A · F 1 ≅ F A`, is Kleisli extension: `cocur G` followed by
`B · F 1 → F B` extends `a ↦ G(a)(η ∗)`. -/
theorem cocur_copFree {A B : Type u}
    (G : A → Alg.Hom (Alg.free T PUnit) (Alg.cop B (Alg.free T PUnit))) :
    (Alg.cocur G).comp (copFree T B) =
      (copFree T A).comp ((Alg.free T B).lift fun a => copFree T B (G a (star T))) :=
  proof_cocur_copFree T G

theorem kdInv_kdFwd {Δ A : Type u}
    (f : Δ ⟶ Alg.Hom (Alg.free T PUnit) (Alg.cop A (Alg.free T PUnit))) :
    kdInv T (kdFwd T f) = f :=
  proof_kdInv_kdFwd T f

theorem kdFwd_kdInv {Δ A : Type u} (k : Δ ⟶ T.obj A) : kdFwd T (kdInv T k) = k :=
  proof_kdFwd_kdInv T k

/-- Sequencing in `K_d` is Kleisli extension: `f ; cocur(g)` is `δ ↦ do a ← f(δ); g(δ, a)`. -/
theorem kdFwd_comp_cocur {Δ A B : Type u}
    (f : Δ ⟶ Alg.Hom (Alg.free T PUnit) (Alg.cop A (Alg.free T PUnit)))
    (g : Δ ⊗ A ⟶ Alg.Hom (Alg.free T PUnit) (Alg.cop B (Alg.free T PUnit))) (δ : Δ) :
    copFree T B (Alg.cocur (fun a => g (δ, a)) (f δ (star T))) =
      mu T B (fmap T (fun a => kdFwd T g (δ, a)) (kdFwd T f δ)) :=
  Alg.Hom.congr_apply (cocur_copFree T fun a => g (δ, a)) (f δ (star T))

/-! The components of `𝓜_T`, as displayed in proofs.md. -/

theorem model_Obj : (model T).Obj = (Alg T × Alg T) := rfl

theorem model_hom (P Q : Alg T × Alg T) :
    (model T).hom P Q = (Alg.Hom P.1 Q.1 × Alg.Hom Q.2 P.2) := rfl

theorem model_I : (model T).I = (Alg.free T PUnit, Alg.unit T) := rfl

theorem model_R : (model T).R = (Alg.unit T, Alg.free T PUnit) := rfl

theorem model_prod (P Q : Alg T × Alg T) :
    (model T).prod P Q = (Alg.prod P.1 Q.1, Alg.coprod P.2 Q.2) := rfl

theorem model_coprod (P Q : Alg T × Alg T) :
    (model T).coprod P Q = (Alg.coprod P.1 Q.1, Alg.prod P.2 Q.2) := rfl

theorem model_top : (model T).top = (Alg.unit T, Alg.init T) := rfl

theorem model_empty : (model T).empty = (Alg.init T, Alg.unit T) := rfl

theorem model_pow (A : Type u) (P : Alg T × Alg T) :
    (model T).pow A P = (Alg.pow A P.1, Alg.cop A P.2) := rfl

theorem model_cop (A : Type u) (P : Alg T × Alg T) :
    (model T).cop A P = (Alg.cop A P.1, Alg.pow A P.2) := rfl

end Monad

/-! ## The strength of a monad on types is canonical -/

/-- A strength on a monad on the category of types is the canonical one:
`τ(δ, t) = T(x ↦ (δ, x))(t)`.  So a monad on types has exactly one strength. -/
theorem strength_apply (T : StrongMonad (Type u)) {Δ X : Type u} (δ : Δ) (t : T.obj X) :
    T.str Δ X ((δ, t) : Δ × T.obj X) = fmap T.toMonad (fun x => (δ, x)) t :=
  proof_strength_apply T δ t

/-! ## The two indexed Freyd categories of `𝓜_T` -/

section Strong

variable (T : StrongMonad (Type u))

/-- `K_d` of `(Type, Alg, F 1, 1)` is the indexed Freyd category of `T`. -/
noncomputable def algKdEquiv : (algModel T.toMonad).Kd.Equiv T.toIndexedFreyd where
  fwd f := kdFwd T.toMonad f
  inv k := kdInv T.toMonad k
  inv_fwd f := kdInv_kdFwd T.toMonad f
  fwd_inv k := kdFwd_kdInv T.toMonad k
  fwd_reidx _ _ := rfl
  fwd_pure v := hom_ext' fun δ => copFree_inn_star T.toMonad (v δ)
  fwd_bind f g := by
    exact hom_ext' fun δ => (kdFwd_comp_cocur T.toMonad f g δ).trans
      (proof_bind_apply T (kdFwd T.toMonad f) (kdFwd T.toMonad g) δ).symm
  fwd_case g₁ g₂ := hom_ext' fun p => by
    obtain ⟨δ, z⟩ := p
    cases z <;> rfl

/-- `K_d` of `𝓜_T` is isomorphic to the indexed Freyd category of `T` (proofs.md §8.10).  The
isomorphism sends `f` to `δ ↦ f(δ)⁺(η ∗)`, read through `A · F 1 ≅ F A`. -/
noncomputable def kdEquiv : (model T.toMonad).Kd.Equiv T.toIndexedFreyd :=
  (Model.prodKdFst (algModel T.toMonad) (algModel T.toMonad).dual
    (fun Γ A => trivUnit T.toMonad (Alg.pow A (Alg.unit T.toMonad)) Γ)).trans (algKdEquiv T)

/-- `K_l` of `𝓜_T` is isomorphic to the indexed Freyd category of `T` (proofs.md §8.10).  The
isomorphism sends `f` to `δ ↦ f(δ)⁻(η ∗)`, read through `A · F 1 ≅ F A`. -/
noncomputable def klEquiv : (model T.toMonad).Kl.Equiv T.toIndexedFreyd :=
  (Model.prodKlSnd (algModel T.toMonad) (algModel T.toMonad).dual
    (fun Γ A => trivUnit T.toMonad (Alg.pow A (Alg.unit T.toMonad)) Γ)).trans (algKdEquiv T)

/-- The isomorphism on `K_d`, explicitly: the first component of `f(δ)`, applied to `η ∗`. -/
theorem kdEquiv_fwd_apply {Δ A : Type u}
    (f : Δ ⟶ (Alg.Hom (Alg.free T.toMonad PUnit) (Alg.cop A (Alg.free T.toMonad PUnit)) ×
      Alg.Hom (Alg.pow A (Alg.unit T.toMonad)) (Alg.unit T.toMonad) : Type u)) :
    (kdEquiv T).fwd (Δ := Δ) (A := A) f =
      ↾fun δ => copFree T.toMonad A ((f δ).1 (star T.toMonad)) := rfl

/-- The isomorphism on `K_l`, explicitly: the second component of `f(δ)`, applied to `η ∗`. -/
theorem klEquiv_fwd_apply {Δ A : Type u}
    (f : Δ ⟶ (Alg.Hom (Alg.pow A (Alg.unit T.toMonad)) (Alg.unit T.toMonad) ×
      Alg.Hom (Alg.free T.toMonad PUnit) (Alg.cop A (Alg.free T.toMonad PUnit)) : Type u)) :
    (klEquiv T).fwd (Δ := Δ) (A := A) f =
      ↾fun δ => copFree T.toMonad A ((f δ).2 (star T.toMonad)) := rfl

end Strong

/-! ## The Elgot model -/

section Elgot

variable (T : StrongElgotMonad (Type u))

/-- `K_d` of `𝓜_T` is the indexed Elgot Freyd category of the strong Elgot monad `T`
(proofs.md §1.9). -/
noncomputable def kdEquivElgot :
    (model T.toMonad).Kd.Equiv T.toIndexedElgotFreyd.toIndexedFreyd :=
  kdEquiv T.toStrongMonad

/-- `K_l` of `𝓜_T` is the indexed Elgot Freyd category of the strong Elgot monad `T`
(proofs.md §1.9). -/
noncomputable def klEquivElgot :
    (model T.toMonad).Kl.Equiv T.toIndexedElgotFreyd.toIndexedFreyd :=
  klEquiv T.toStrongMonad

/-- The Kleisli model of a strong Elgot monad on types (proofs.md §8.10): the model `𝓜_T`, with
the iteration of `T` on both `K_d` and `K_l`. -/
noncomputable def elgotModel : ElgotModel (Type u) where
  toModel := model T.toMonad
  itD := IterOn.ofEquiv T.toIndexedElgotFreyd (kdEquivElgot T)
  itL := IterOn.ofEquiv T.toIndexedElgotFreyd (klEquivElgot T)

/-- The isomorphism `K_d ≅ Kleisli(T)` commutes with iteration. -/
theorem elgotModel_itD {Δ A B : Type u}
    (g : (elgotModel T).Kd.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    (kdEquivElgot T).fwd ((elgotModel T).itD.iter g) =
      T.toIndexedElgotFreyd.iter ((kdEquivElgot T).fwd g) :=
  (kdEquivElgot T).fwd_inv _

/-- The isomorphism `K_l ≅ Kleisli(T)` commutes with iteration. -/
theorem elgotModel_itL {Δ A B : Type u}
    (g : (elgotModel T).Kl.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    (klEquivElgot T).fwd ((elgotModel T).itL.iter g) =
      T.toIndexedElgotFreyd.iter ((klEquivElgot T).fwd g) :=
  (klEquivElgot T).fwd_inv _

/-- proofs.md §8.10, in one statement: for every strong Elgot monad `T` on types there is an
Elgot model whose indexed Freyd categories `K_d` and `K_l` are both isomorphic to the indexed
Freyd category of `T`, by isomorphisms that commute with iteration. -/
theorem exists_elgotModel :
    ∃ (M : ElgotModel (Type u)) (eD : M.Kd.Equiv T.toIndexedElgotFreyd.toIndexedFreyd)
      (eL : M.Kl.Equiv T.toIndexedElgotFreyd.toIndexedFreyd),
      (∀ (Δ A B : Type u) (g : M.Kd.Hom (Δ ⊗ A) (B ⊕ₒ A)),
        eD.fwd (M.itD.iter g) = T.toIndexedElgotFreyd.iter (eD.fwd g)) ∧
      (∀ (Δ A B : Type u) (g : M.Kl.Hom (Δ ⊗ A) (B ⊕ₒ A)),
        eL.fwd (M.itL.iter g) = T.toIndexedElgotFreyd.iter (eL.fwd g)) :=
  ⟨elgotModel T, kdEquivElgot T, klEquivElgot T, fun _ _ _ g => elgotModel_itD T g,
    fun _ _ _ g => elgotModel_itL T g⟩

/-! ## Interpretations with `⟦f⟧_d = ⟦f⟧_l = ⟦f⟧` -/

open EEC in
/-- An interpretation of a signature in `𝓜_T`, from an interpretation `⟦f⟧` of each effectful
instruction as a Kleisli map of `T`: both `⟦f⟧_d` and `⟦f⟧_l` are the map corresponding to `⟦f⟧`
(`interp_eopD`, `interp_eopL`). -/
noncomputable def interp (S : Sig) (base : S.Base → Type u)
    (pop : ∀ p : S.POp, vty (model T.toMonad) base (ofTy (S.psrc p)) ⟶
      vty (model T.toMonad) base (ofTy (S.ptrg p)))
    (eop : ∀ f : S.EOp, vty (model T.toMonad) base (ofTy (S.esrc f)) ⟶
      T.obj (vty (model T.toMonad) base (ofTy (S.etrg f)))) :
    EEC.Interp S (elgotModel T) where
  base := base
  pop := pop
  eopD f := (kdEquivElgot T).inv (eop f)
  eopL f := (klEquivElgot T).inv (eop f)

open EEC in
theorem interp_eopD (S : Sig) (base : S.Base → Type u)
    (pop : ∀ p : S.POp, vty (model T.toMonad) base (ofTy (S.psrc p)) ⟶
      vty (model T.toMonad) base (ofTy (S.ptrg p)))
    (eop : ∀ f : S.EOp, vty (model T.toMonad) base (ofTy (S.esrc f)) ⟶
      T.obj (vty (model T.toMonad) base (ofTy (S.etrg f)))) (f : S.EOp) :
    (kdEquivElgot T).fwd ((interp T S base pop eop).eopD f) = eop f :=
  (kdEquivElgot T).fwd_inv _

open EEC in
theorem interp_eopL (S : Sig) (base : S.Base → Type u)
    (pop : ∀ p : S.POp, vty (model T.toMonad) base (ofTy (S.psrc p)) ⟶
      vty (model T.toMonad) base (ofTy (S.ptrg p)))
    (eop : ∀ f : S.EOp, vty (model T.toMonad) base (ofTy (S.esrc f)) ⟶
      T.obj (vty (model T.toMonad) base (ofTy (S.etrg f)))) (f : S.EOp) :
    (klEquivElgot T).fwd ((interp T S base pop eop).eopL f) = eop f :=
  (klEquivElgot T).fwd_inv _

end Elgot

end KleisliModel

end SSA
