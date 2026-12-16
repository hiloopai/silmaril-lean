module

import Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Thms

/-! Partial run safety with the premise Neel Krishnaswami records in decision 69. -/

namespace SSA.Designated.Ref

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

-- Choose L1's first disjunct. Neither the exit assertion nor the frame needs this premise.
example {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {r : CTm T Γ ξ l .reg}
    {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ}
    (hW : NomSepAlg.W1 𝔸 W) (hv : (scRuns T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      (∃ x : I.lab l, Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q.1) ∨
      Pool.LeRet I.Mt T.sem D (r.den γ) ⊥ q.1)
    (hF' : ∀ γ, NoLockset (F'.sat γ)) (φ : Fx) :
    (scRuns T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  scRuns_roInv_leRet hW (Or.inl hF') hv hro φ

-- Fixing the token's level passes this test. Fixing its lockset fails it.
example (m : WithTop ℕ) :
    NoLockset (T := T) {q | ∃ O, q.2 = Obs.obs m O} := by
  rintro q U ⟨O, h⟩
  exact ⟨U, by rw [h]; rfl⟩

example (m : WithTop ℕ) {O U : Finset ℕ} (hne : O ≠ U) :
    ¬ NoLockset (T := T) {q | q.2 = Obs.obs m O} := by
  intro h
  have hu : Obs.obs m U = Obs.obs m O := h (emp, Obs.obs m O) U rfl
  exact hne (Obs.obs.inj hu).2.symm

end SSA.Designated.Ref
