module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Institution.Defs
import Silmaril.Proofs.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Meanings

/-!
# The normalization and adequacy square over instruction alphabets

The vertical isomorphisms identify native transfer-machine classes with
realizable meanings. The horizontal maps are versioning and deversioning.
All model maps are identities. Instantiate `Reading` with `blocks` for the
Kleisli denotations, or with a faithful operational observer.
-/

@[expose] public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Reading

open CategoryTheory Silmaril.Elgot Silmaril.Logic.Institution Comparison
open Silmaril.SSA.LambdaRTL.Institution (Sig)

variable {V K F G α D : Type} {M : Type → Type}
  [DecidableEq V] [DecidableEq K] [Monad M] [LawfulMonad M] [Iterate M]
  (E : Reading V K M α D)

/-- Native equivalence classes are exactly the realizable meanings. -/
noncomputable def rtlEquiv : RTLClass V K F M α ≃ E.mutable.Image F :=
  Equiv.ofBijective E.rtlMeaning (by exact Proofs.rtl_bijective E)

noncomputable def ssaEquiv : SSAClass V K F M α ≃ E.lexical.Image F :=
  Equiv.ofBijective E.ssaMeaning (by exact Proofs.ssa_bijective E)

theorem rtlEquiv_mk (g : CFG V K F) :
    E.rtlEquiv (Quotient.mk _ g) = E.mutable.of g :=
  Subtype.ext (funext fun m => funext fun σ => (E.rtl_eq g m σ).symm)

theorem ssaEquiv_mk (g : LexicalGraph V K F) :
    E.ssaEquiv (Quotient.mk _ g) = E.lexical.of g :=
  Subtype.ext (funext fun m => funext fun σ => (E.ssa_eq g m σ).symm)

theorem rtlEquiv_map (h : F → G) (p : RTLClass V K F M α) :
    E.rtlEquiv (Institution.rtlMapClass h p) = E.mutable.map h (E.rtlEquiv p) :=
  Subtype.ext (funext fun m => funext fun σ => congrArg E.read (Institution.rtlClassObserve_map h m p σ))

theorem ssaEquiv_map (h : F → G) (p : SSAClass V K F M α) :
    E.ssaEquiv (Institution.ssaMapClass h p) = E.lexical.map h (E.ssaEquiv p) :=
  Subtype.ext (funext fun m => funext fun σ => congrArg E.read (Institution.ssaClassObserve_map h m p σ))

/-- An equivalence of sentences preserving truth in each common model. -/
def sameModels {A B : Type} {C : Cat.{0, 0}} {p : C → A → Prop} {q : C → B → Prop}
    (e : A ≃ B) (sat : ∀ m a, q m (e a) ↔ p m a) : Room.mk A C p ≅ Room.mk B C q where
  hom := ⟨e, 𝟭 _, sat⟩
  inv := ⟨e.symm, 𝟭 _, fun m b => by simpa using (sat m (e.symm b)).symm⟩
  hom_inv_id := Room.hom_ext (funext e.symm_apply_apply) rfl
  inv_hom_id := Room.hom_ext (funext e.apply_symm_apply) rfl

variable (R : M (K × α) → M (K × α) → Prop) (Q : D → D → Prop)

/-- The native and observed comparison tests must agree on computations. -/
def Matches : Prop := ∀ a b, Q (E.read a) (E.read b) ↔ R a b

omit [LawfulMonad M] in
theorem matches_eq : E.Matches Eq Eq := fun _ _ => E.faithful.eq_iff

variable (tests : E.Matches R Q)

noncomputable def rtlRoomIso (S : Sig) :
    Institution.rtlRelationRoom V K M α R S ≅ E.mutable.room Q S :=
  sameModels (E.rtlEquiv.prodCongr E.rtlEquiv)
    (fun _ _ => forall_congr' fun _ => tests _ _)

noncomputable def ssaRoomIso (S : Sig) :
    Institution.ssaRelationRoom V K M α R S ≅ E.lexical.room Q S :=
  sameModels (E.ssaEquiv.prodCongr E.ssaEquiv)
    (fun _ _ => forall_congr' fun _ => tests _ _)

/-- Adequacy is natural in the alphabet, with identity on the models. -/
noncomputable def rtlIso :
    (Institution.rtlRelation V K M α R).I ≅ (E.mutable.institution Q).I :=
  NatIso.ofComponents (E.rtlRoomIso R Q tests) fun {_ _} h =>
    Room.hom_ext (funext fun x => Prod.ext (E.rtlEquiv_map h x.1) (E.rtlEquiv_map h x.2))
      (CategoryTheory.Functor.ext fun m => by cases m; rfl)

noncomputable def ssaIso :
    (Institution.ssaRelation V K M α R).I ≅ (E.lexical.institution Q).I :=
  NatIso.ofComponents (E.ssaRoomIso R Q tests) fun {_ _} h =>
    Room.hom_ext (funext fun x => Prod.ext (E.ssaEquiv_map h x.1) (E.ssaEquiv_map h x.2))
      (CategoryTheory.Functor.ext fun m => by cases m; rfl)

variable [LawfulElgotMonad M]

theorem version_eval (g : CFG V K F) : E.ssa (version g) = E.rtl g := by
  funext m σ
  rw [E.ssa_eq, observe_version, E.rtl_eq]

/-- Compile a realization. No choice of representatives is needed. -/
def normalize (x : E.mutable.Image F) : E.lexical.Image F :=
  ⟨x.val, by obtain ⟨g, hg⟩ := x.property; exact ⟨version g, (E.version_eval g).trans hg⟩⟩

theorem normalize_of (g : CFG V K F) :
    E.normalize (E.mutable.of g) = E.lexical.of (version g) :=
  Subtype.ext (E.version_eval g).symm

theorem normalize_meaning (x : RTLClass V K F M α) :
    E.ssaEquiv (versionClass x) = E.normalize (E.rtlEquiv x) :=
  Subtype.ext (funext fun m => funext fun σ => congrArg E.read (classObserve_version m x σ))

variable [Infinite V]

theorem deversion_eval (g : LexicalGraph V K F) : E.rtl (deversion g) = E.ssa g := by
  funext m σ
  rw [E.rtl_eq, observe_deversion, E.ssa_eq]

/-- Invert normalization using the repository's fresh-name deversioner. -/
def restore (x : E.lexical.Image F) : E.mutable.Image F :=
  ⟨x.val, by obtain ⟨g, hg⟩ := x.property; exact ⟨deversion g, (E.deversion_eval g).trans hg⟩⟩

theorem restore_of (g : LexicalGraph V K F) :
    E.restore (E.lexical.of g) = E.mutable.of (deversion g) :=
  Subtype.ext (E.deversion_eval g).symm

def normalization : E.mutable.Image F ≃ E.lexical.Image F where
  toFun := E.normalize
  invFun := E.restore
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two independently evaluated institutions are isomorphic for any
comparison of their meanings, including equality and refinement. -/
def normalizationIso : (E.mutable.institution Q).I ≅ (E.lexical.institution Q).I :=
  NatIso.ofComponents (fun _ => sameModels (E.normalization.prodCongr E.normalization)
    (fun _ _ => Iff.rfl)) fun {_ _} _ =>
      Room.hom_ext rfl (CategoryTheory.Functor.ext fun m => by cases m; rfl)

/-- Normalizing classes then interpreting agrees with interpreting then
normalizing, as an equality of natural isomorphisms in the room category. -/
theorem square :
    Institution.relationComparisonIso V K M α R ≪≫ E.ssaIso R Q tests =
      E.rtlIso R Q tests ≪≫ E.normalizationIso Q := by
  apply Iso.ext
  exact NatTrans.ext (funext fun _ => Room.hom_ext (funext fun x =>
    Prod.ext (E.normalize_meaning x.1) (E.normalize_meaning x.2)) rfl)

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Reading

namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy

open CategoryTheory Silmaril.Elgot

variable (V K : Type) (M : Type → Type) (α : Type)
  [DecidableEq V] [DecidableEq K] [Infinite V]
  [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]
  (R : M (K × α) → M (K × α) → Prop)

/-- Isomorphism of the two institutions of simultaneous block denotations.
Use `Eq` for equations, or a refinement predicate on computations. -/
def denotationalIso :
    ((blocks V K M α).mutable.institution R).I ≅ ((blocks V K M α).lexical.institution R).I :=
  (blocks V K M α).normalizationIso R

/-- The operational and denotational normalization isomorphisms commute
with adequacy on both languages. -/
theorem blockSquare :
    Institution.relationComparisonIso V K M α R ≪≫
        (blocks V K M α).ssaIso R R (fun _ _ => Iff.rfl) =
      (blocks V K M α).rtlIso R R (fun _ _ => Iff.rfl) ≪≫ denotationalIso V K M α R :=
  (blocks V K M α).square R R (fun _ _ => Iff.rfl)

/-- Specialization to the native equation institutions. -/
theorem equationSquare :
    Institution.comparisonIso V K M α ≪≫
        (blocks V K M α).ssaIso Eq Eq (blocks V K M α).matches_eq =
      (blocks V K M α).rtlIso Eq Eq (blocks V K M α).matches_eq ≪≫ denotationalIso V K M α Eq :=
  blockSquare V K M α Eq

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy
