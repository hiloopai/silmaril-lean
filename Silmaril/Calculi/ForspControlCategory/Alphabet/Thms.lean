module

public import Silmaril.Calculi.ForspControlCategory.Alphabet.Defs
import Silmaril.Proofs.Calculi.ForspControlCategory.Alphabet

/-! # Naturality of the single-entry and table compilers -/

public section
namespace Silmaril.Calculi.ForspControlCategory

open Silmaril.Isotope.LambdaSSA (Region)

variable {α Φ Ψ : Type} (f : Φ → Ψ) {m : Nat}

theorem rename_entry (r : Region Φ) :
    ForspCategory.rename (alphabetMap α f) (compileEntry r) = compileEntry (r.mapInstr f) :=
  Proofs.rename_entry f r

theorem rename_compile (a : Entries Φ m) :
    ForspCategory.rename (alphabetMap α f) (compile a) = compile (fun i => (a i).mapInstr f) :=
  Proofs.rename_compile f a

end Silmaril.Calculi.ForspControlCategory
