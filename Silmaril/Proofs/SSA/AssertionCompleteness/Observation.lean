module

public import Silmaril.SSA.AssertionCompleteness.Defs

public section

namespace Silmaril.SSA.AssertionCompleteness.Proofs

open _root_.SSA
open SepAlg
variable {S : Sig} {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Ref.Model N S W} {Γ : Ctx S} {r s : Ref.RTm I Γ (.arr .unit) .reg}

/-- The least solution of the unguarded loop is divergence. -/
theorem spin_den (γ : I.env Γ) : (spin (I := I)).den γ = ⊥ := by
  let c : PUnit → I.T (PUnit ⊕ PUnit) := fun u => Tree.ret (.inr u)
  change Tree.bind (Tree.dagger c .unit) Tree.ret = ⊥
  rw [Tree.bind_ret]
  apply bot_unique
  exact Tree.dagger_le c (φ := fun _ => ⊥) (fun x => by simp [Tree.dagF, c, Tree.ret_bind]) _

private theorem safe (P : Ref.Assn I Γ)
    (form : ∀ γ, r.den γ = Tree.ret .unit ∨ r.den γ = ⊥) :
    Ref.ValidReg .part (.arr .unit .top .none) r P .none := by
  apply Ref.validReg_none_iff.mpr
  intro γ
  rcases form γ with h | h <;> rw [h]
  · exact Machine.Triple.ret (Ref.LTyR.supports_post _ γ) (fun _ _ => trivial)
  · exact fun _ _ _ _ _ => ⟨I.M.not_faults_bot, fun _ _ _ ex => (I.M.not_exits_bot ex).elim⟩

theorem equivalent_iff (P : Ref.Assn I Γ)
    (hr : ∀ γ, r.den γ = Tree.ret .unit ∨ r.den γ = ⊥)
    (hs : ∀ γ, s.den γ = Tree.ret .unit ∨ s.den γ = ⊥) :
    Equivalent r s P ↔ ∀ γ, (P.sat γ).Nonempty → r.den γ = s.den γ := by
  constructor
  · rintro ⟨_, _, h⟩ γ ⟨w, hw⟩
    have eq := h γ w hw emp w (join_emp w)
    rcases hr γ with a | a <;> rcases hs γ with b | b <;> rw [a, b] at eq ⊢
    all_goals simp [Machine.out_ret, Machine.out_bot] at eq
  · exact fun h => ⟨safe P hr, safe P hs, fun γ w hw _ _ _ => by rw [h γ ⟨w, hw⟩]⟩

end Silmaril.SSA.AssertionCompleteness.Proofs
