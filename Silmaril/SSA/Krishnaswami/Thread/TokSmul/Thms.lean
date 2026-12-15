module

public import Silmaril.SSA.Krishnaswami.Thread.Tok.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TokSmul

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TokSmul.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Permutations of the parts with one token

* `smul_hdl`: a permutation of a handle.
* `smul_cell`: a permutation of a cell of a lock.
* `smul_runTok`: a permutation of a run token.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

/-- A permutation of a handle. -/
theorem smul_hdl (π : FinPerm 𝔸) (a : 𝔸) (Q : Fml) :
    π • hdl W a Q = hdl W (π a) (π • Q) :=
  proof_smul_hdl π a Q

/-- A permutation of a cell of a lock. -/
theorem smul_cell (π : FinPerm 𝔸) (ℓ : 𝔸) (c : LCell Fml) :
    π • cell W ℓ c = cell W (π ℓ) (π • c) :=
  proof_smul_cell π ℓ c

/-- A permutation of a run token. -/
theorem smul_runTok (π : FinPerm 𝔸) (a : 𝔸) (Q : Fml) :
    π • runTok W a Q = runTok W (π a) (π • Q) :=
  proof_smul_runTok π a Q

end SSA
