module

public import Silmaril.Logic.Lem.Reconstruction.Erase
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Extrinsic signature agreement and typing of erasures -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Proofs
open Core Elaboration
variable {w v : World} {ns : Namespace} {e : Surface.ExprNode} {sig : Signature} {spec : Option Signature}

private theorem instances {m} (a : Ty m) (u : Inference.Expr w.frag 0) :
    (∃ l, HasType w.frag Fin.elim0 l a ∧ Inference.forget l = u) ↔
      ∃ t : Term w.frag Fin.elim0 a, Inference.forget t.erase = u := by
  constructor
  · rintro ⟨l, h, g⟩
    exact ⟨h.recover, by rw [h.erase_recover, g]⟩
  · rintro ⟨t, g⟩
    exact ⟨_, t.erase_typed, g⟩

theorem uniqueInstance_iff {F n d} (Γ : Ctx n d) (u : Inference.Expr F d) (a : Ty n) :
    UniqueInstance Γ u a ↔ Inference.Unambiguous Γ u a := by
  constructor
  · intro h x y hx hy
    exact Term.erase_injective (h _ _ x.erase_typed y.erase_typed hx hy)
  · intro h x y tx ty hx hy
    obtain ⟨s, rfl⟩ := tx.exists_term
    obtain ⟨t, rfl⟩ := ty.exists_term
    rw [h s t hx hy]

theorem agreement (t : Checked w ns sig.params [] Fin.elim0 e sig.result) :
    SignatureOK w ns e spec sig t.term.erase ↔ Admitted w ns e spec sig t.term := by
  have hp : PrincipalType w ns e sig.scheme t.term.erase ↔ Principal w ns e sig.scheme t.term := by
    simp only [PrincipalType, Principal, instances, uniqueInstance_iff]
  have hq : (Annotation.Proposable ns e sig.scheme ∧ sig.UsesParams) ↔ Proposed w ns e sig t.term :=
    ⟨fun h => ⟨h.1, h.2, t.lowers⟩, fun h => ⟨h.annotations, h.used⟩⟩
  simp only [SignatureOK, Admitted, hp, hq]

theorem equation_iff {k} {src : Surface.Expr} {b} :
    (Lowers w ns sig.params [] Fin.elim0 src.val sig.result b ∧
      SignatureOK w ns src.val spec sig b ∧ w.lookup k = none ∧ w.familyAt k = none) ↔
    ∃ u, Equation w u k ns spec src sig b ∧ ∀ v, Equation w v k ns spec src sig b → v = u := by
  constructor
  · rintro ⟨low, ok, fresh⟩
    obtain ⟨a, ha⟩ := low.hasType.exists_term
    refine ⟨w.extend k sig.scheme a (Shape.exportKey w ns spec src sig), ⟨low, ok, fresh, ?_⟩, fun _ h => (h.next a ha).symm⟩
    intro c hc
    rw [Term.erase_injective (hc.trans ha.symm)]
  · rintro ⟨_, h, _⟩
    exact ⟨h.lowers, h.agrees, h.fresh⟩

theorem matrix_typed (c : ClaimBody w ns e) : (eraseMatrix c).Typed w ns e := by
  cases c with
  | concrete t => exact t.lowers
  | schema _ _ _ closes t => exact ⟨closes, t.lowers⟩

theorem matrix_names (rs) (c : ClaimBody w ns e) :
    (eraseMatrix c).Names rs ns e ↔ NameRestriction.BodyOK rs c := by cases c <;> rfl

variable {jobs : List Job}

theorem code_typed (c : Code w jobs v) : (eraseCode c).Typed := by
  induction c with
  | done => exact True.intro
  | claim b _ ih => exact ⟨matrix_typed b, ih⟩
  | install i h _ ih => exact ⟨i.justified, h, ih⟩
  | defn sig t a fresh _ ih =>
    exact ⟨⟨t.lowers, (agreement t).mpr a, fresh, fun _ h => by rw [Term.erase_injective h]⟩, ih⟩

theorem code_names (rs) (c : Code w jobs v) :
    (eraseCode c).Names rs ↔ NameRestriction.CodeOK rs c := by
  induction c with
  | done => rfl
  | claim b _ ih => exact and_congr (matrix_names rs b) ih
  | install _ _ _ ih | defn _ _ _ _ _ ih => exact and_congr Iff.rfl ih

theorem file_typed {t reg f} (a : TypedFile t reg w f v) : (eraseFile a).Typed t reg f := by
  refine ⟨a.named, a.fresh, a.ready, a.layout, code_typed a.code, fun h => ?_⟩
  obtain ⟨ok, inactive⟩ := a.namesChecked h
  exact ⟨(code_names _ a.code).mpr ok, inactive⟩

theorem files_typed {t reg fs out} (a : Files t reg w fs out v) : (eraseFiles a).Typed t := by
  induction a with
  | nil => exact True.intro
  | cons head _ ih => exact ⟨file_typed head, ih⟩

end Silmaril.Logic.Lem.Reconstruction.Proofs
