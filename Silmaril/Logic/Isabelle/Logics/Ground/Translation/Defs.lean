module

public import Silmaril.Logic.Isabelle.Logics.Ground.Thms
public import Silmaril.Logic.Isabelle.Institution.AxiomLattice.Comparison.Thms

@[expose] public section

/-! # Relating grounded presentations along translations of native rules -/

namespace Silmaril.Logic.Isabelle.Logics.Ground

open CategoryTheory Institution Silmaril.Consequence
open Institution.Metatheory (ER)

universe u

variable {J K : Type} {D : DerivationSystem J} {E : DerivationSystem K}

/-- A translation of native rules transports finite proofs from arbitrary sets of assumptions. -/
def erMap (h : D.Hom E) : nativeER D ⟶ nativeER E where
  sen := h.f
  map_derives d := by
    obtain ⟨ps, hp, hd⟩ := d
    exact ⟨ps.map h.f, fun _ hj => let ⟨j, hm, e⟩ := List.mem_map.mp hj
      ⟨j, hp j hm, e⟩, h.derives hd⟩

/-- Reduce a closed native theory by inverse image of sentences. -/
def liftMap (k : nativeER D ⟶ nativeER E) : native.{u} D ⟶ native.{u} E :=
  Syntactic.oneSignatureMap
    (show nativeRoom.{u} D ⟶ nativeRoom.{u} E from
      { sen := k.sen
        mod := Discrete.functor fun X => Discrete.mk (ULift.up (Syntactic.reduct k X.down))
        sat _ _ := Iff.rfl })

def nativeMap (h : D.Hom E) : native.{u} D ⟶ native.{u} E :=
  liftMap (erMap h)

theorem nativeMap_id (h : D.Hom D) (e : h.f = id) : nativeMap.{u} h = 𝟙 _ := by
  rw [nativeMap, show erMap h = 𝟙 (nativeER D) from ER.Hom.ext' e]
  rfl

theorem nativeMap_comp {L : Type} {F : DerivationSystem L}
    (h : D.Hom E) (g : E.Hom F) (k : D.Hom F) (e : g.f ∘ h.f = k.f) :
    nativeMap.{u} h ≫ nativeMap g = nativeMap k :=
  congrArg liftMap (show erMap h ≫ erMap g = erMap k from ER.Hom.ext' e)

/-- Go from representatives to the full object by reducing each ambient model
to its native theory and taking that theory’s canonical expansion. -/
noncomputable def embedFragment (D : DerivationSystem J) (a : J ↪ ℕ) :
    fragment.{u} D a ⟶ family.obj (axioms D a) :=
  (fragmentIso D a).inv ≫ fromNative D a

theorem factorization (D : DerivationSystem J) (a : J ↪ ℕ) :
    (fragmentIso.{u} D a).hom ≫ embedFragment D a = fromNative D a :=
  Iso.hom_inv_id_assoc _ _

theorem embedFragment_sen (D : DerivationSystem J) (a : J ↪ ℕ) (p : Set.range (sentence a)) :
    ((embedFragment.{u} D a).ρ.app (Discrete.mk ())).sen p = p.val :=
  congrArg Subtype.val ((Equiv.ofInjective (sentence a) (sentence_injective a)).apply_symm_apply p)

theorem embedFragment_mod (D : DerivationSystem J) (a : J ↪ ℕ)
    (M : ((rooms.{u} (axioms D a)).obj signature).Mod) :
    (((embedFragment D a).ρ.app (Discrete.mk ())).mod.obj M).as.val =
      expand D a (reduct D (sentence a) M) := rfl

variable {a : J ↪ ℕ} {b : K ↪ ℕ}

theorem compatible_sentence (h : D.Hom E) (hc : ∀ j, b (h.f j) = a j) (j : J) :
    sentence b (h.f j) = sentence a j :=
  Subtype.ext (by simp only [sentence, hc j])

end Silmaril.Logic.Isabelle.Logics.Ground
