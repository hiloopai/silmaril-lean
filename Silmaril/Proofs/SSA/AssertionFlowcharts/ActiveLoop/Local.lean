module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Model
public import Silmaril.SSA.Krishnaswami.Par.Acts.Defs

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA Ref Nom SepAlg

theorem changed (w : Cell) : w.flip ≠ w := by
  rcases w with ⟨_ | _⟩ <;> decide

theorem deterministic : model.Deterministic .tick := by
  intro a w O h x hx y hy
  obtain rfl := Option.some.inj h
  exact hx.trans hy.symm

theorem not_readOnly : ¬ model.ReadOnly .tick := by
  intro h
  obtain ⟨b, eq⟩ := h .unit emp _ rfl
  have k := Res.eq_of_mk_eq_mk_empty (Set.singleton_injective eq)
  exact changed emp (congrArg Prod.snd k.1)

private theorem flip_frame {h g w : Cell} (k : Join h g w) : Join h.flip g w.flip := by
  change xor (!h.bit) g.bit = !w.bit
  change xor h.bit g.bit = w.bit at k
  rw [← k]
  cases h.bit <;> cases g.bit <;> rfl

/-- Both real instructions satisfy the stronger, frame-changing
locality condition (I9), even though sequential soundness needs less. -/
theorem localAct (a : (actSigOf sig base).Act) : machine.LocalAct a := by
  obtain ⟨f, x⟩ := a
  constructor
  · intro _ _ _ _ _
    cases f <;> exact Option.some_ne_none _
  · intro _ g _ _ _ _ w' _ _ _ _ _ _ _
    obtain ⟨q, h⟩ := frame g w'
    exact ⟨q, join_comm h⟩
  · intro h g w O B b w' h' g₂ w₂ _ hj he ho hb _ _ hj' hk _
    have : B = ∅ := Finset.subset_empty.mp (hb.trans (pair_empty f b w').subset)
    subst B
    cases f with
    | tick =>
      obtain rfl := Option.some.inj he
      have eq := Res.eq_of_mk_eq_mk_empty ho
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq.1
      have : h' = h.flip := join_cancel hj' (flip_frame hj)
      subst h'
      exact ⟨_, _, flip_frame hk, rfl, rfl⟩
    | choose =>
      obtain rfl := Option.some.inj he
      have : w' = w := by
        rcases ho with ho | ho <;> exact congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty ho).1
      subst w'
      have : h' = h := join_cancel hj' hj
      subst h'
      refine ⟨_, _, hk, rfl, ?_⟩
      cases b
      · exact .inl rfl
      · exact .inr rfl

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
