module

import Silmaril.SSA.RunEffectInvariant.Thms

/-! Clients of Neel Krishnaswami's §7.3 (G1) at a named heap cell. -/

namespace SSA.RunEffects.TotalInvariant

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom
open scoped ProdAlg

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

-- A total triple together with the run effect still does not suffice.
example : ¬ (∀ {L : LTyR T.parts Γ K} {P F' F : CAssn T Γ} {r : CTm T Γ (Comp.all Γ) K .reg}
    {δ : Fx}, (scTot T).ValidReg L r P → CEffRegR L r P δ → δ.ro →
    F'.LocksetFree → ∀ φ : Fx, (scTot T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F)) :=
  fun law => not_total (law receiver.1 counterexample.2.1 trivial independent Fx.one)

example : Der (.eqReg true post parallel serial pre) ∧
    ¬ Der (.eqReg false post parallel serial pre) :=
  ⟨equation, not_inner⟩

example : Reserved.Reg .tot post parallel pre Fx.one ∧ ¬ Der (.reg .tot post parallel pre Fx.one) :=
  ⟨receiver, not_derivable trivial⟩

-- There is an actual return with the original cell, even with no observer moves.
example : ∃ D, Pool.Ends (model ℕ).Mt T.sem (Pool.Env.still _ SepAlg.emp) D
    (Pool.Cfg.closed 1 (parallel.den (.unit, 0)) (cell 0 0)) .unit
    (((Pool.Cfg.closed 1 (Tree.ret ()) (cell 0 0)).dropThr 1).putOut 1 () (cell 0 0)) .unit := by
  let D : Finset ℕ := supp ((.unit, 0) : (model ℕ).env Γ) ∪ supp (cell 0 0)
  refine ⟨insert 1 D, ends 0 1 _ (Finset.mem_insert_self ..) ?_ ?_⟩
  · exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  · exact Finset.subset_union_right.trans (Finset.subset_insert _ _)

end SSA.RunEffects.TotalInvariant
