module

public import Silmaril.SSA.HeapInterference.Replace
public import Silmaril.SSA.HeapInterference.Static

public section

namespace SSA.HeapInterference.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem Counterexample.ignoreUnit {p : Option ℕ} {n : ℕ} {r s : Region 𝔸}
    (h : Counterexample p n r s) :
    Counterexample p n (.slet (.lam (done 𝔸).wk) r) s := by
  obtain ⟨ε, hr⟩ := h.left
  refine ⟨⟨ε, CDer.sletReg .part ?_ hr⟩, h.right, fun he => h.separated ?_⟩
  · exact CDer.lam .part (cDer_wk (done_typed (𝔸 := 𝔸) .part n) .unit)
  · intro γ q hq D hγ hD
    have hd : (CTm.slet (.lam (done 𝔸).wk) r).den γ = r.den γ := by
      change Tree.bind (r.den γ) _ = _
      conv_rhs => rw [← Tree.bind_ret (r.den γ)]
      congr 1
    have hq' := he γ q hq D hγ hD
    rwa [hd] at hq'

theorem discard (n : ℕ) :
    Counterexample (some n) n
      (.slet (.lam (done 𝔸).wk) (CTm.havoc (cell 𝔸 (some n)) (done 𝔸))) (done 𝔸) := by
  exact Counterexample.ignoreUnit (exhale_inhale n)

end SSA.HeapInterference.Proofs
