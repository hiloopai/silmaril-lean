module

public import Silmaril.SSA.PoolTraces.Uniformity.Ledger.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolNom.Thms

/-! Heredity and equivariance of compatibility. -/

public section

namespace SSA.Pool.PoolTraces.Uniformity.Proofs

open SSA Nom SepAlg

theorem extendsMap {h g w : Ledger} (hj : Join h g w)
    {a b} (he : h.val a = some b) : w.val a = some b :=
  (FMap.join_val_right_none hj (FMap.not_mem_dom_iff.1
    (Finset.disjoint_left.1 (FMap.join_excl_disjoint hj) (FMap.mem_dom_of_eq_some he)))).trans he

theorem validSmul (π : FinPerm ℤ) {w : Ledger} (hw : Valid w) : Valid (π • w) := by
  intro a b i x y hx hy
  have h := hw (π⁻¹ a) (π⁻¹ b) i (π⁻¹ • x) (π⁻¹ • y)
    (FMap.val_of_smul_val hx) (FMap.val_of_smul_val hy)
  cases x <;> cases y
  · exact h
  · exact h
  · exact h
  · exact π⁻¹.injective h

theorem validSingle (a : ℤ) (v : Credit) : Valid (FMap.single a ⟨v⟩) := by
  intro b c i x y hb hc
  have h₁ := Finset.mem_singleton.1 (FMap.mem_dom_of_eq_some hb)
  have h₂ := Finset.mem_singleton.1 (FMap.mem_dom_of_eq_some hc)
  subst b
  subst c
  have he := congrArg (fun z => z.val.1) (Option.some.inj (hb.symm.trans hc))
  exact Nat.ne_of_lt (Nat.lt_succ_self i) he |>.elim

end SSA.Pool.PoolTraces.Uniformity.Proofs
