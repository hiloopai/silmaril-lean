module

public import Silmaril.Logic.Isabelle.Logics.Catalogue.Inclusions
public import Silmaril.Logic.Isabelle.Dialect.Native
import Silmaril.Proofs.Logic.Isabelle.Logics.Catalogue.Models

@[expose] public section

/-! # Reading the catalogue in the fixed and varying Isabelle/X institutions -/

namespace Silmaril.Logic.Isabelle.Logics.Catalogue

open CategoryTheory Institution

universe u

/-- At the declaring vocabulary at least one axiom excludes a base Pure
model, and at least one model satisfies every axiom. -/
theorem Name.effective (n : Name) :
    (∃ p ∈ n.axioms.obj n.signature, p ∉ (AxiomFamily.semanticClosure Pure.inst.{u} ⊥).obj n.signature) ∧
      Nonempty (((rooms.{u} n.axioms).obj n.signature).Mod) :=
  Proofs.Logic.Isabelle.Logics.Catalogue.effective n

/-- The declarations are active and admit a model at the same vocabulary. -/
theorem Name.active (n : Name) :
    (n.axioms.obj n.signature).Nonempty ∧ Nonempty (((rooms.{u} n.axioms).obj n.signature).Mod) :=
  let ⟨⟨p, h, _⟩, m⟩ := Name.effective.{u} n
  ⟨⟨p, h⟩, m⟩

theorem Name.axioms_ne_bot (n : Name) : n.axioms ≠ ⊥ :=
  fun h => let ⟨φ, hm⟩ := (Name.active.{0} n).1
    (show φ ∈ (⊥ : Axioms).obj n.signature from h ▸ hm)

/-- Collapse of object sequents does not collapse the Pure language. -/
theorem Name.param_not_mem (n : Name) (i : ℕ) :
    (⟨.param i, trivial⟩ : Pure.Sentence n.signature) ∉
      (AxiomFamily.semanticClosure Pure.inst.{u} n.axioms).obj n.signature :=
  Proofs.Logic.Isabelle.Logics.Catalogue.param_not_mem n i

open AxiomFamily in
theorem Name.pure_lt (n : Name) :
    semanticClosure Pure.inst.{u} ⊥ < semanticClosure Pure.inst.{u} n.axioms :=
  let ⟨_, hp, hn⟩ := (Name.effective.{u} n).1
  lt_of_le_not_ge ((semanticClosure Pure.inst.{u}).monotone bot_le)
    (fun h => hn (h _ ((semanticClosure Pure.inst.{u}).le_closure n.axioms _ hp)))

theorem Name.closure_lt_top (n : Name) :
    AxiomFamily.semanticClosure Pure.inst.{u} n.axioms < ⊤ :=
  lt_top_iff_ne_top.mpr fun h => Name.param_not_mem.{u} n 0 (h.symm ▸ Set.mem_univ _)

theorem Name.fromPure_not_isIso (n : Name) :
    ¬ IsIso (family.{u}.map (homOfLE (show ⊥ ≤ n.axioms from bot_le))) :=
  fun h => (Name.pure_lt.{u} n).ne ((AxiomFamily.isIso_comorphism_iff Pure.inst.{u} bot_le).mp h)

variable {A : Axioms} (e : Comparison.{u} A)

local instance : Category e.native.Sign := e.native.cat
local instance : Category (family.{u}.obj A).Sign := (family.{u}.obj A).cat

theorem Comparison.embed_not_isIso : ¬ IsIso e.embed := by
  intro h
  exact e.not_isIso (e.factors ▸ (inferInstance : IsIso (e.iso.hom ≫ e.embed)))

/-- The signature and sentence translations are those of the native comparison. -/
theorem Comparison.entails_iff (S : e.native.Sign)
    (Γ : Set (e.native.I.obj S).Sen) (p : (e.native.I.obj S).Sen) :
    (e.native.I.obj S).Entails Γ p ↔
      ((rooms.{u} A).obj (e.fromNative.Φ.obj S)).Entails
        ((e.fromNative.ρ.app S).sen '' Γ) ((e.fromNative.ρ.app S).sen p) :=
  Inst.CoHom.entails_iff e.fromNative e.expansive S Γ p

/-- Require the declarations as an extra premise in the model-labelled institution. -/
theorem Comparison.dialect_iff (S : e.native.Sign)
    (Γ : Set (e.native.I.obj S).Sen) (p : (e.native.I.obj S).Sen) :
    (e.native.I.obj S).Entails Γ p ↔
      (Dialect.modelInst.{u}.I.obj (e.fromNative.Φ.obj S)).Entails
        (Dialect.assuming A ((e.fromNative.ρ.app S).sen '' Γ)) (.inl ((e.fromNative.ρ.app S).sen p)) :=
  (e.entails_iff S Γ p).trans (Dialect.assuming_iff _ _ _ _).symm

/-- Semantic closure leaves the unfolded institution unchanged up to canonical isomorphism. -/
noncomputable def Name.closedIso (n : Name) :
    n.inst.{u} ≅ SemanticTheory.family.obj (SemanticTheory.ofDeductive.{u} (Derivation.generated n.axioms)) :=
  deductiveFamilyIso.app ⟨n.axioms⟩

end Silmaril.Logic.Isabelle.Logics.Catalogue
