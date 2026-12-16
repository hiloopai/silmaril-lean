module

public import Silmaril.SSA.SSAParameters.Prune.Defs
import Silmaril.Proofs.SSA.SSAParameters.Prune

/-! Equational and executable criteria for deleting syntactically reachable blocks. -/

public section

namespace SSA.Parameters

variable {S : Sig} {Γ K L D M : Ctx S}

/-- Each finite number of passes preserves inherited equality. -/
theorem simplify_eqv (n : Nat) (r : Rgn S Γ K) : Rgn.Eqv (simplify n r) r :=
  Proofs.simplify_eqv n r

/-- Exact syntactic absence of jumps to a prefix, including in nested blocks. -/
theorem cut_iff (D : Ctx S) (r : Rgn S Γ (D ++ K)) (s : Rgn S Γ K) :
    cut? D r = some s ↔ s.lren (Ren.appR D) = r :=
  Proofs.cut_iff D r s

/-- Arbitrary local equality proofs can certify absence, even when simplification fails. -/
theorem prune_of_eqv (r : Rgn S Γ (D ++ (M ++ L))) (W : Rgn.LSubst S Γ M (D ++ (M ++ L)))
    (U : Blocks S Γ (M ++ L) D) (s : Rgn S Γ (M ++ L)) (V : Blocks S Γ L M)
    (hr : Rgn.Eqv r (s.lren (Ren.appR D)))
    (hw : ∀ ⦃A⦄ (x : Var M A), Rgn.Eqv (W x) ((V x).lren (Ren.appR D))) :
    Rgn.Eqv (group D M r W U) (.wh M s V) :=
  Proofs.prune_of_eqv r W U s V hr hw

/-- A successful check permits deletion for every implementation of the removed blocks. -/
theorem prune_sound (n : Nat) (D M : Ctx S) (r : Rgn S Γ (D ++ (M ++ L)))
    (W : Rgn.LSubst S Γ M (D ++ (M ++ L))) (U : Blocks S Γ (M ++ L) D)
    (s : Rgn S Γ L) (h : prune? n D M r W = some s) : Rgn.Eqv (group D M r W U) s :=
  Proofs.prune_sound n D M r W U s h

end SSA.Parameters
