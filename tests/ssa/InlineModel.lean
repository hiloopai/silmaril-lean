module

import Silmaril.SSA.BasePreservation.InlineModel.Thms

/-! Clients for the isolated-cell counterexample in Neel Krishnaswami’s base SSA.
See `NOTICES/KrishnaswamiSSA`. -/

open SSA SSA.Ref SSA.Std SSA.BaseStructure SSA.BasePreservation
open Escape JointExits InlineModel ObservedBlock.Example

-- Spell out the full judgment, including the shifted stoup and entry.
example (k : ℕ) :
    let b := (inlined ℕ k).c
    let c := RTm.specTm (input ℕ) (output ℕ k)
    let L : LTyR (model ℕ) Params (.arr .unit) := .arr _ .top .one
    let j : Site.J ℕ := .eqReg (L.wk (A := Addr)) b.wk c.wk (input ℕ).wk
    Proven (.eqReg L b c (input ℕ)) ∧ j.Valid ∧ ¬ Proven j :=
  counterexample ℕ k

-- Restricting the inputs, or changing the exits, cannot rescue the comparison.
example (Q : Assn (model ℕ) (.unit :: Addr :: Params)) (φ : Fx) :
    ¬ Proven (.eqReg (.arr .unit Q φ) (inlined ℕ 7).c.wk
      (RTm.specTm (input ℕ) (output ℕ 7)).wk ((input ℕ).wk.and .fresh)) :=
  not_at 7 (.arr .unit Q φ)

-- Both spellings have the same isolated output. Only the block has this equation.
example (k : ℕ) :
    IsolatedCell.Remaining (inlined ℕ k) ∧ Proven (ProtectedNames.trial (inlined ℕ k)) ∧
    Proven (ProducerTest.fresh (code ℕ k)) ∧ ¬ Proven (ProducerTest.fresh (inlined ℕ k)) :=
  ⟨(isolated ℕ k).2.2, inline_trial ℕ k, comparison ℕ k, not_fresh ℕ k⟩

-- The extension is strictly stronger on this judgment.
example (k : ℕ) :
    let j := wk Addr (ProducerTest.equation (inlined ℕ k))
    Parameters.Checked j ∧ ¬ Proven j :=
  strict_extension ℕ k

-- The interpretation also constrains proofs of label equations.
example {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR (model ℕ) Γ l} {M : LTyR (model ℕ) Γ k}
    {t u : RTm (model ℕ) Γ l (.lab k)} (a : Keys Γ) (d : Proven (.eqLab L t u M)) :
    AgreeLab (instrument a t) (instrument a u) (M.star (a.cells none)) :=
  (InlineModel.sound d a).2.2

-- Equality of the constant labels holds at every grade in the parameter context.
example (k : ℕ) (φ : Fx) :
    let j := labelEquation ℕ k φ
    Proven j ∧ (wk Addr j).Valid ∧ ¬ Proven (wk Addr j) :=
  label_counterexample ℕ k φ

-- Preserving nonblocking is possible. Retaining determinism fails even in partial mode.
example (k : ℕ) :
    Proven (regionTyping ℕ k .tot .detNb) ∧ Proven (labelTyping ℕ k .tot .detNb) ∧
    Proven (wk Addr (regionTyping ℕ k .tot .nbOnly)) ∧
    ¬ Proven (wk Addr (regionTyping ℕ k .part .detNb)) ∧
    ¬ Proven (wk Addr (labelTyping ℕ k .part .detNb)) :=
  let h := typing_counterexamples ℕ k
  ⟨h.1.1, h.2.1, region_nb ℕ k, no_determinism ℕ k .part .detNb trivial⟩

#print axioms SSA.BasePreservation.InlineModel.sound
#print axioms SSA.BasePreservation.InlineModel.counterexample
