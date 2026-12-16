module

public import Silmaril.SSA.SeparationInstitution.Native.Thms
public import Silmaril.SSA.IndexedProducts.Institution
public import Silmaril.SSA.IndexedProducts.Signatures

/-!
# Changing code names in the linked separation institution

New comparison for presentations of Neel Krishnaswami's judgments.
Inputs, resource assertions and all exit postconditions stay fixed.
-/

@[expose] public section

namespace SSA.Indexed.Contracts

open CategoryTheory Silmaril.SSA.SeparationInstitution
open Silmaril.SSA.IndexedProducts Silmaril.Logic.Institution

variable {G W X M N : Type}

/-- Read a contract by compiling the code operand. -/
def pull (J : Native.Meaning G W X N) (f : M → N) : Native.Meaning G W X M :=
  fun g t => J g (f t)

/-- Bijections of code induce isomorphisms of interpreted vocabularies. -/
def names (e : M ≃ N) : Native.signature G W X M ≅ Native.signature G W X N where
  hom := Native.translate e
  inv := Native.translate e.symm
  hom_inv_id := congrArg Native.translate (funext e.symm_apply_apply)
  inv_hom_id := congrArg Native.translate (funext e.apply_symm_apply)

/-- Includes links from arbitrary predicate and code signatures and all commuting triangles. -/
def links (e : M ≃ N) : Native.Link G W X M ≌ Native.Link G W X N :=
  Over.mapIso (names e)

variable [SepAlg W] (J : Native.Meaning G W X N) (f : M → N)

theorem sat_pull (g : G) (s : Sentence (Native.signature G W X M)) :
    s.Satisfies (reduct (Native.translate f) (Native.model J g)) ↔
      s.Satisfies (Native.model (pull J f) g) := by
  cases s with
  | entails _ => rfl
  | triple _ _ t _ => cases t with | name _ => rfl | const k => exact k.elim | app b _ _ => exact b.elim

theorem linked_pull (A : Native.Link G W X M) (g : Discrete G) (s : Sentence A.left) :
    (Native.room J ((Over.map (Native.translate f)).obj A)).Sat g s ↔
      (Native.room (pull J f) A).Sat g s := by
  change s.Satisfies (reduct (A.hom ≫ Native.translate f) (Native.model J g.as)) ↔
    s.Satisfies (reduct A.hom (Native.model (pull J f) g.as))
  rw [reduct_comp, ← Sentence.satisfaction A.hom, sat_pull, Sentence.satisfaction]

/-- The two readings are naturally isomorphic even before passing to classes.
The component preserves sentences at the link's source and every model and morphism. -/
def pullIso :
    Native.institution (pull J f) ≅ Over.map (Native.translate f) ⋙ Native.institution J :=
  NatIso.ofComponents
    (fun A => roomIso (Equiv.refl _) (Iso.refl _) (linked_pull J f A))
    (fun _ => Room.hom_ext rfl rfl)

/-- After quotienting by literal expansion the change of links is an equivalence. -/
def expansionIso (s : Split M N) :
    Native.institution (pull J s.equiv) ≅ (links s.equiv).functor ⋙ Native.institution J :=
  pullIso J s.equiv

def quotationIso (s : Split M N) :
    Native.institution J ≅ (links s.equiv).inverse ⋙ Native.institution (pull J s.equiv) :=
  reverseIso (links s.equiv) (expansionIso J s)

/-- Compare any two split presentations of the same interpreted code. -/
def changeDialect {M' : Type} (s : Split M N) (t : Split M' N) :
    Native.institution (pull J s.equiv) ≅
      ((links s.equiv).trans (links t.equiv).symm).functor ⋙ Native.institution (pull J t.equiv) :=
  expansionIso J s ≪≫ Functor.isoWhiskerLeft (links s.equiv).functor (quotationIso J t) ≪≫
    (Functor.associator _ _ _).symm

/-- Relational judgments compare two independently normalized operands. -/
def comparisonIso (K : Native.Meaning G W X (N × N)) (s : Split M N) :
    Native.institution (pull K (s.equiv.prodCongr s.equiv)) ≅
      (links (s.equiv.prodCongr s.equiv)).functor ⋙ Native.institution K :=
  pullIso K (s.equiv.prodCongr s.equiv)

theorem entails_pull (H : Set (Sentence (Native.signature G W X M)))
    (s : Sentence (Native.signature G W X M)) :
    (Native.room (pull J f) (Native.native G W X M)).Entails H s ↔
      (Native.room J (Native.native G W X N)).Entails
        (Sentence.map (Native.translate f) '' H) (s.map (Native.translate f)) := by
  refine Iff.trans ?_ (Native.entails_iff J (Native.toNative f) H s)
  exact ⟨fun h g hg => (sat_pull J f g.as s).mpr (h g fun p hp => (sat_pull J f g.as p).mp (hg p hp)),
    fun h g hg => (sat_pull J f g.as s).mp (h g fun p hp => (sat_pull J f g.as p).mpr (hg p hp))⟩

/-- Raw consequence is exactly class consequence on the image of the premises. -/
theorem entails_classes (q : Split M N) (H : Set (Sentence (Native.signature G W X M)))
    (s : Sentence (Native.signature G W X M)) :
    (Native.room (pull J q.expand) (Native.native G W X M)).Entails H s ↔
      (Native.room (pull J q.equiv) (Native.native G W X q.Classes)).Entails
        (Sentence.map (Native.translate q.classOf) '' H) (s.map (Native.translate q.classOf)) :=
  entails_pull (pull J q.equiv) q.classOf H s

theorem contract_pull (p : G → Set W) (t : M) (q : G → X → Set W) :
    Native.Valid (pull J f) (Native.contract p t q) ↔
      Native.Valid J (Native.contract p (f t) q) :=
  (Native.contract_iff (pull J f) p t q).trans (Native.contract_iff J p (f t) q).symm

end SSA.Indexed.Contracts
