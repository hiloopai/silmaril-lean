module

public import Silmaril.Logic.Lem.Directives.Cmm.Defs
public import Mathlib.Data.Set.Countable
import Silmaril.Proofs.Logic.Lem.Directives.Cmm.Meaning

/-! # Denotation and the exact conditions for agreement with Isabelle -/

public section
namespace Silmaril.Logic.Lem.Directives.Cmm
open Core Sugar
variable {D : TypeModel} {F : Fragment} {M : Model F}
  (L : Sugar.Library M) (k : Sets.Codec M) (q : Full M) (δ : TyEnv 1)

theorem body_law (o : Op) : Law k.realizes δ o ((body L k q o).value M δ) := by
  cases o
  · exact Proofs.countable L k q δ
  · exact Proofs.minimal L k q δ

theorem countableOn_iff {A : Type} (s : A → Bool) : CountableOn s ↔ Set.Countable {x | s x = true} :=
  Proofs.countableOn_iff s

variable {δ} {h : Sets.Realizes D}

theorem Law.countable_eq_iff {f : Val δ Op.countable.type} (ok : Law h δ .countable f)
    (s : Val δ set) : f s = true ↔ Set.Countable {x | members h δ elt s x = true} :=
  (ok s).trans (countableOn_iff _)

theorem minimal_pred_eq_iff {A : Type} {s u : A → Bool} {r : A × A → Bool}
    (ok : ∀ x, u x = true ↔ Minimal s r x) : u = s ↔ DiagonalOn s r :=
  Proofs.minimal_pred_eq_iff ok

theorem Law.minimal_eq_iff {f : Val δ Op.minimal.type} (ok : Law h δ .minimal f)
    (s : Val δ set) (r : Val δ rel) :
    f s r = s ↔ DiagonalOn (members h δ elt s) (members h δ (elt.prod elt) r) :=
  ((members h δ elt).injective.eq_iff).symm.trans (minimal_pred_eq_iff (ok s r))

end Silmaril.Logic.Lem.Directives.Cmm
