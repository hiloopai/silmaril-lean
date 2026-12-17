module

public import Silmaril.SSA.GuardedLiberalJoin.Thms
public import Silmaril.SSA.GuardedLiberalJoin.Detach.Defs
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Detach

/-! Detach can expose a formula with a private name even when its only payload is empty.
Independent Silmaril extension of Neel Krishnaswami's ssa-v2, refinement §4.15.
See NOTICES/KrishnaswamiSSA and tests/ssa/guarded-liberal-join/README.md. -/

public section

namespace SSA.GuardedLiberalJoin.Detach

open Pool Nom SepAlg
open SC.Pool (stripTok LibSt)
open LiberalJoinCounterexample (S M Resource Config D outside orphan resourceAlg)
open scoped ProdAlg Pointwise
attribute [local instance] resourceAlg

noncomputable section

/-- The singleton-emp interpretation is equivariant. -/
theorem interp_smul (π : FinPerm ℕ) (φ : Std.Fml ℕ) (p : Resource) (hp : p ∈ interp φ) :
    π • p ∈ interp (π • φ) :=
  Proofs.interp_smul π φ p hp

/-- It satisfies token naming even for formulas with nonempty support. -/
theorem tokNamed : TokNamed interp :=
  Proofs.tokNamed

/-- The observer has no permanent names. -/
theorem named : env.Named ∅ :=
  Proofs.named

/-- All initial clauses hold. The sole run token has a running entry. -/
theorem initial {P : Finset ℕ} (hP : P ⊆ D) (h1 : 1 ∉ P) (b : Bool) (good : Std.Fml ℕ → Prop) :
    Guarded M interp env ∅ good 1 (before P b) (target b) (cfg b) :=
  Proofs.initial hP h1 b good

/-- The thread owns the handle and really detaches. -/
theorem detaches_step {P : Finset ℕ} (hp : 1 ∉ P) :
    (sys M interp liberal).step (before P false) (after P false) :=
  Proofs.detaches_step hp

/-- The observer owns the handle and carries out a marked inherited detach. -/
theorem detaches_move {P : Finset ℕ} (hp : 1 ∉ P) :
    Inherited interp env (before P true) true (after P true) :=
  Proofs.detaches_move hp

/-- Even the original relation forces the orphan in the fitting merged whole. -/
theorem orphan_after {P : Finset ℕ} {b : Bool} {π : FinPerm ℕ} {u : Target S env} {m : Config}
    (h : V6807f849.SC.Pool.LibJoin M interp env ∅ π (after P b) u m) :
    ∃ w, FitsAt interp m (env.part (q false)) w ∧ Orphan (nextCfg b).toTbl w 1 (orphan 0) :=
  Proofs.orphan_after h

/-- No renaming, target or merge can preserve the syntactic guard for private key 0. -/
theorem not_fresh (b : Bool) (π : FinPerm ℕ) (u : Target S env) (m : Config) :
    ¬ Guarded M interp env ∅ (Fresh {0}) π (after {0} b) u m :=
  Proofs.not_fresh b π u m

end

end SSA.GuardedLiberalJoin.Detach
