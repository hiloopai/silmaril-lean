module

import Silmaril.SSA.RestrictiveExits.Refill.Thms

/-! Public client for the inner response tests in Neel Krishnaswami's concurrent calculus. -/

open SSA SSA.Ref SSA.Std SSA.HavocDerivations SSA.HavocIndependence
open scoped ProdAlg

noncomputable section
local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)

example (a : Instruction) :
    TEqAt (exit (𝔸 := ℕ) .two a) (program .two a .both) (program .two a .after) (entry .two a) ∧
    ¬ D (.eqReg false (exit .two a) (program .two a .both) (program .two a .after) (entry .two a)) :=
  ⟨(semantics .two a .both (.inl rfl)).1, no_past a _⟩

-- Return the left or right response of the original scheduler instruction.
example :
    let Q := ptAny (𝔸 := ℕ) x
    let r := response (𝔸 := ℕ) (Γ := Γ) (sig.etrg SEOp.ch)
    ¬ D (.eqReg false (resultType Q .ch .unit .unit)
      (CTm.havoc Q (.op SEOp.ch .unit r)) (.op SEOp.ch .unit (CTm.havoc Q.wk r))
      (liftA (thr ℕ) (Q.star .emp))) :=
  no_exchange .one .choice _

-- Failure persists with the unrestricted write precondition.
example :
    let Q := ptAny (𝔸 := ℕ) x
    let v := Tm.pair y (numT 1)
    let r := response (𝔸 := ℕ) (Γ := Γ) .unit
    ¬ D (.eqReg false (resultType Q .write v .unit)
      (CTm.havoc Q (.op SEOp.write v r)) (.op SEOp.write v (CTm.havoc Q.wk r))
      (liftA (thr ℕ) (Q.star (ptAny y)))) := by
  dsimp only
  intro d
  apply no_exchange .one .write (exit (𝔸 := ℕ) .one .write)
  exact d.eqConseq (liftA_mono (fun _ _ ⟨u, w, i, j, k⟩ => ⟨u, w, i, ⟨_, j⟩, k⟩))

-- One precise cell does permit absorption across free.
example : D (.eqReg false (exit .one .free) (program .one .free .both)
    (program .one .free .after) (entry .one .free)) :=
  (past_iff .one .free).mpr rfl
