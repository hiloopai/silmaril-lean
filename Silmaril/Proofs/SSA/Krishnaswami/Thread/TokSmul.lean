module

public import Silmaril.SSA.Krishnaswami.Thread.Tok.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TokSmul.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

theorem proof_smul_hdl (π : FinPerm 𝔸) (a : 𝔸) (Q : Fml) :
    π • hdl W a Q = hdl W (π a) (π • Q) := by
  show (π • (emp : W), π • FMap.single a (Excl.mk Q), π • (FMap.empty : FMap 𝔸 (LCell Fml)),
    π • (FMap.empty : FMap 𝔸 (Excl Fml))) = _
  rw [NomSepAlg.smul_emp, FMap.smul_single, FMap.smul_empty, FMap.smul_empty]
  rfl

theorem proof_smul_cell (π : FinPerm 𝔸) (ℓ : 𝔸) (c : LCell Fml) :
    π • cell W ℓ c = cell W (π ℓ) (π • c) := by
  show (π • (emp : W), π • (FMap.empty : FMap 𝔸 (Excl Fml)), π • FMap.single ℓ c,
    π • (FMap.empty : FMap 𝔸 (Excl Fml))) = _
  rw [NomSepAlg.smul_emp, FMap.smul_single, FMap.smul_empty]
  rfl

theorem proof_smul_runTok (π : FinPerm 𝔸) (a : 𝔸) (Q : Fml) :
    π • runTok W a Q = runTok W (π a) (π • Q) := by
  show (π • (emp : W), π • (FMap.empty : FMap 𝔸 (Excl Fml)),
    π • (FMap.empty : FMap 𝔸 (LCell Fml)), π • FMap.single a (Excl.mk Q)) = _
  rw [NomSepAlg.smul_emp, FMap.smul_single, FMap.smul_empty, FMap.smul_empty]
  rfl

end SSA
