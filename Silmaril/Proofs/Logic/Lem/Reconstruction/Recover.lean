module

public import Silmaril.Logic.Lem.Reconstruction.Recover

/-! # Round trips for arbitrary typed scripts -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Proofs
open Core Elaboration
variable {w u v : World} {ns : Namespace} {e : Surface.ExprNode} {jobs : List Job}

theorem erase_matrix (b : Matrix w.frag) (h : b.Typed w ns e) : eraseMatrix (b.recover h) = b := by
  cases b with
  | concrete _ => exact congrArg Matrix.concrete (erase_reify h)
  | schema ls ds src _ => exact congrArg (Matrix.schema ls ds src) (erase_reify h.2)

theorem recover_matrix (c : ClaimBody w ns e) : (eraseMatrix c).recover (matrix_typed c) = c := by
  cases c <;> simp only [eraseMatrix, Matrix.recover, reify_lowers]

private theorem cast_defn {k ns spec src sig} (b : Checked w ns sig.params [] Fin.elim0 src.val sig.result)
    (ok : Admitted w ns src.val spec sig b.term) (fresh : w.lookup k = none ∧ w.familyAt k = none)
    (hu : w.extend k sig.scheme b.term (Shape.exportKey w ns spec src sig) = u) (tail : Code u jobs v) :
    eraseCode (.defn (k := k) (e := src) sig b ok fresh (hu.symm ▸ tail)) =
      .defn sig b.term.erase (eraseCode tail) := by cases hu; rfl

theorem erase_code (s : Script w jobs v) (h : s.Typed) : eraseCode (s.recover h) = s := by
  induction s with
  | done => rfl
  | install f rest ih => exact congrArg (Script.install f) (ih h.2.2)
  | claim b rest ih =>
    change Script.claim (eraseMatrix (b.recover h.1)) (eraseCode (rest.recover h.2)) = _
    rw [erase_matrix, ih]
  | defn sig b rest ih =>
    rw [Script.recover, cast_defn _ _ _ (h.1.next _ (erase_reify h.1.lowers)), erase_reify h.1.lowers, ih]

private theorem congr_defn {k ns spec src sig} {b c : Checked w ns sig.params [] Fin.elim0 src.val sig.result}
    (h : b = c) (a : Admitted w ns src.val spec sig b.term) (a' : Admitted w ns src.val spec sig c.term)
    (fresh : w.lookup k = none ∧ w.familyAt k = none) (tail : Code (w.extend k sig.scheme c.term (Shape.exportKey w ns spec src sig)) jobs v) :
    Code.defn (e := src) sig b a fresh ((congrArg (fun t => w.extend k sig.scheme t.term (Shape.exportKey w ns spec src sig)) h).symm ▸ tail) =
      .defn sig c a' fresh tail := by cases h; rfl

theorem recover_code (c : Code w jobs v) : (eraseCode c).recover (code_typed c) = c := by
  induction c with
  | done => rfl
  | install i ok rest ih => exact congrArg (Code.install i ok) ih
  | claim b rest ih =>
    change Code.claim ((eraseMatrix b).recover _) ((eraseCode rest).recover _) = _
    rw [recover_matrix, ih]
  | defn sig t a fresh rest ih =>
    simp only [eraseCode, Script.recover, ih]
    exact congr_defn (reify_lowers t) _ a fresh rest

end Silmaril.Logic.Lem.Reconstruction.Proofs
