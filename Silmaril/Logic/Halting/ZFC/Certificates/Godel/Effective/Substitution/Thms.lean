module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Formula.Thms
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.FormulaCanonical
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.SubstitutionEffective

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

open SetTheory.Inductive

theorem substCode_prim : Primrec₂ substCode :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.substCode_prim

theorem weakenCode_prim : Primrec₂ weakenCode :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.weakenCode_prim

theorem weakenContext_prim : Primrec₂ weakenContext :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.weakenContext_prim

theorem instantiateCode_prim :
    Primrec (fun q : Nat × Nat × Nat => instantiateCode q.1 q.2.1 q.2.2) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.instantiateCode_prim

/-- A successful scoped decode yields the formula of the exact input code. -/
theorem encodeFormula_of_decode {n code : Nat} {p : Formula n}
    (decoded : decodeFormula n code = some p) : encodeFormula p = code :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.encodeFormula_of_decode decoded

/-- Simultaneous substitution on raw codes agrees with native capture-avoiding substitution. -/
theorem substCode_decode {n m code : Nat} {p : Formula n}
    (decoded : decodeFormula n code = some p) (σ : Fin n → Fin m) :
    substCode (substitutionImages σ) code = some (encodeFormula (p.subst σ)) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.substCode_decode decoded σ

/-- A valid source code and a bounded list of images produce a valid target code. -/
theorem substCode_scoped {target code : Nat} {images : List Nat}
    (well : formulaWellScoped images.length code = true)
    (bounded : ∀ i ∈ images, i < target) :
    ∃ result, substCode images code = some result ∧ formulaWellScoped target result = true :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.substCode_scoped well bounded

theorem weakenCode_decode {n code : Nat} {p : Formula n}
    (decoded : decodeFormula n code = some p) :
    weakenCode n code = some (encodeFormula p.weaken) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.weakenCode_decode decoded

theorem weakenContext_encode {n : Nat} (context : List (Formula n)) :
    weakenContext n (context.map encodeFormula) = some (context.map (encodeFormula ∘ Formula.weaken)) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.weakenContext_encode context

theorem instantiateCode_decode {n code : Nat} {p : Formula (n + 1)}
    (decoded : decodeFormula (n + 1) code = some p) (t : Fin n) :
    instantiateCode n t.val code = some (encodeFormula (p.instantiate t)) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.instantiateCode_decode decoded t

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
