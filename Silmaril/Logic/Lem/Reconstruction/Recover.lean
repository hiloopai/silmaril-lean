module

public import Silmaril.Logic.Lem.Reconstruction.Erase
public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Erase

/-! # Reconstruct typed jobs without repeating source elaboration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction
open Core Elaboration
variable {w u v : World} {ns : Namespace} {e : Surface.ExprNode} {sig : Signature} {spec : Option Signature}

theorem uniqueInstance_iff {F n d} (Γ : Ctx n d) (u : Inference.Expr F d) (a : Ty n) :
    UniqueInstance Γ u a ↔ Inference.Unambiguous Γ u a :=
  Proofs.uniqueInstance_iff Γ u a

theorem signature_iff (t : Checked w ns sig.params [] Fin.elim0 e sig.result) :
    SignatureOK w ns e spec sig t.term.erase ↔ Admitted w ns e spec sig t.term :=
  Proofs.agreement t

/-- No choice of successor world is needed for a fresh, admissible ordinary
definition. Its source lowering supplies an inhabitant of the Core type. -/
theorem equation_iff {k} {src : Surface.Expr} {b} :
    (Lowers w ns sig.params [] Fin.elim0 src.val sig.result b ∧
      SignatureOK w ns src.val spec sig b ∧ w.lookup k = none ∧ w.familyAt k = none) ↔
    ∃ u, Equation w u k ns spec src sig b ∧ ∀ v, Equation w v k ns spec src sig b → v = u :=
  Proofs.equation_iff

theorem matrix_typed (c : ClaimBody w ns e) : (eraseMatrix c).Typed w ns e :=
  Proofs.matrix_typed c

theorem code_typed {jobs} (c : Code w jobs v) : (eraseCode c).Typed :=
  Proofs.code_typed c

theorem code_names {jobs} (rs) (c : Code w jobs v) :
    (eraseCode c).Names rs ↔ NameRestriction.CodeOK rs c :=
  Proofs.code_names rs c

theorem file_typed {t reg f} (a : TypedFile t reg w f v) : (eraseFile a).Typed t reg f :=
  Proofs.file_typed a

theorem files_typed {t reg fs out} (a : Files t reg w fs out v) : (eraseFiles a).Typed t :=
  Proofs.files_typed a

def reify {ps ls Γ a b} (h : Lowers w ns ps ls Γ e a b) : Checked w ns ps ls Γ e a :=
  ⟨h.hasType.recover, by rw [HasType.erase_recover]; exact h⟩

@[simp] theorem erase_reify {ps ls Γ a b} (h : Lowers w ns ps ls Γ e a b) :
    (reify h).term.erase = b := h.hasType.erase_recover

@[simp] theorem reify_lowers {ps ls Γ a} (c : Checked w ns ps ls Γ e a) :
    reify c.lowers = c := by
  cases c; simp only [reify, Term.recover_erase]

def Matrix.recover (b : Matrix w.frag) (h : b.Typed w ns e) : ClaimBody w ns e :=
  match b, h with
  | .concrete _, h => .concrete (reify h)
  | .schema ls ds src _, h => .schema ls ds src h.1 (reify h.2)

theorem Equation.admitted {k src b} (h : Equation w u k ns spec src sig b) :
    Admitted w ns src.val spec sig (reify h.lowers).term :=
  (signature_iff _).mp (by rw [erase_reify h.lowers]; exact h.agrees)

def Script.recover {w jobs v} (s : Script w jobs v) (h : s.Typed) : Code w jobs v :=
  match s, h with
  | .done w, _ => .done w
  | .install ext rest, h => .install ⟨_, ext, h.1⟩ h.2.1 (rest.recover h.2.2)
  | .claim b rest, h => .claim (b.recover h.1) (rest.recover h.2)
  | .defn sig _ rest, h =>
    .defn sig (reify h.1.lowers) h.1.admitted h.1.fresh
      ((h.1.next _ (erase_reify h.1.lowers)).symm ▸ rest.recover h.2)

end Silmaril.Logic.Lem.Reconstruction
