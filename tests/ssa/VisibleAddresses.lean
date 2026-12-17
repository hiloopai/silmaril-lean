module

import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Example.Thms

/-! Public clients for visible fresh outputs in Neel Krishnaswami's base SSA. -/

open SSA SSA.Std SSA.Ref SSA.Nom SSA.BaseStructure SSA.BasePreservation
open Standard Escape Visibility

-- A functional ghost witness can follow several links, but cannot name a disconnected cycle.
example {Γ : Ctx sig} {A : sig.Ty} (P : Assn (model ℕ) (A :: Γ)) (γ : (model ℕ).env Γ)
    (a : (model ℕ).ty A) (w : Heap ℕ) (b : ℕ) (hf : (P.fam γ).Functional)
    (hw : w ∈ P.sat (γ, a)) (hb : ¬ Reachable (supp γ) w b) : b ∉ supp (𝔸 := ℕ) a :=
  fun k => hb (reachable hf hw k)

-- Exclude an isolated private address only on enabled parameters.
-- The second program does not need a total typing or any effect promises.
example {Γ : Ctx sig} (p : Parameters.Code ℕ Γ) (r : RTm (model ℕ) (Addr :: Γ) (.arr p.A) .reg)
    (visible : ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ)
    (d : Proven (ProtectedNames.trial p))
    (b : Proven (.reg .part (.arr p.A (freshExit (p.Q.substS (Subst.ofRen Ren.wk).lift.lift)) .one)
      r (p.P.wk.and .fresh) Fx.none))
    (e : Proven (.eqReg (.arr p.A .top .one) p.c.wk r (p.P.wk.and .fresh))) :
    Proven (ProducerTest.fresh p) :=
  Visibility.fresh visible d b e

-- Neither of the supplied programs has the required total typing.
example (m : Mode) (ε : Fx) (K : LTyR (model ℕ) [Addr] (.arr Addr)) :
    ¬ Proven (.reg m (Example.restricted ℕ) (ghostProducer ℕ []).wk .emp ε) ∧
    ¬ Proven (.reg .tot K (Example.separated ℕ) .emp ε) ∧
    Proven (.reg .part (Example.restricted ℕ) (Example.separated ℕ) .emp Fx.none) ∧
    Proven (ProducerTest.fresh (Generation.Test.code ℕ)) :=
  ⟨ghost_no_fresh ℕ m ε, Example.no_total ℕ ⟨((), 0), SepAlg.emp, rfl⟩,
    (Example.scratch ℕ).1, Example.comparison ℕ⟩

#check Visibility.adapter
#check Visibility.promote
#print axioms SSA.BasePreservation.Visibility.fresh
