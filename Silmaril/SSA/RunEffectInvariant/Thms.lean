module

public import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms
public import Silmaril.SSA.RunEffectInvariant.Defs
public import Silmaril.SSA.RunEffectSound.Thms
public import Silmaril.SSA.RunEffects.EffectRules.Thms
public import Silmaril.SSA.RunEffects.Structural.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms

import Silmaril.Proofs.SSA.RunEffectInvariant.Join

/-! Neel Krishnaswami, *ssa-v2*, invariant safety §7.3 (G1)
and §7.8 at `91606423ed9193770e48350c67aa21fd6071f21c`.
Silmaril formalization of his example in the revised SC heap calculus. -/

public section

namespace SSA.RunEffects.TotalInvariant

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

noncomputable section

/-- The total fork and join rules give the wide post. -/
theorem typed : Der (.reg .tot post parallel pre initialFx) :=
  Proofs.typed

/-- Two serial returns promise all three effects. -/
theorem linear : Der (.reg .part post serial pre Fx.one) :=
  Proofs.linear

/-- The thread law is an outer equation of the published calculus. -/
theorem equation : Der (.eqReg true post parallel serial pre) :=
  Proofs.equation

/-- The original total triple and all three run effects hold simultaneously. -/
theorem receiver : Reserved.Reg .tot post parallel pre Fx.one :=
  Proofs.receiver

/-- The invariant respects every change of lockset. -/
theorem independent (γ : (model ℕ).env Γ) : NoLockset (inv.sat γ) :=
  Proofs.independent γ

/-- The strengthened post and effects hold on runs. -/
theorem partialInvariant : Reserved.Reg .part target parallel start (Fx.one.both Fx.one) :=
  Proofs.partialInvariant

/-- The strengthened input admits the zero cell and a token at infinity. -/
theorem admits (l : ℕ) : (cell l 0, Obs.obs ⊤ ∅) ∈ start.sat (.unit, l) :=
  Proofs.admits l

/-- The strengthened post forces ownership of the original cell. -/
theorem exact_cell {l : ℕ} {q : LPart ℕ (Heap ℕ) T.Fml} (h : q ∈ target.at (.unit, l) ()) :
    q.1 = cell l 0 :=
  Proofs.exact_cell h

/-- This program contains no heap action. -/
theorem shape (l : ℕ) : parallel.den (.unit, l) =
    Pool.fjThen (SSA.Std.Fml.ptAnyF l) (fun e : PEmpty => e.elim) (Tree.ret ()) :=
  Proofs.shape l

/-- At the join, threadwise safety also tests a cell containing 1. -/
theorem not_threadwise : ¬ (scPart T).ValidReg target parallel start :=
  Proofs.not_threadwise

/-- Total safety implies threadwise safety and hence fails at the stronger post. -/
theorem not_total : ¬ (scTot T).ValidReg target parallel start :=
  Proofs.not_total

/-- A closed execution finishes with the original cell. -/
theorem ends (l t : ℕ) (D : Finset ℕ) (ht : t ∈ D)
    (env : supp ((.unit, l) : (model ℕ).env Γ) ⊆ D) (part : supp (cell l 0) ⊆ D) :
    Pool.Ends (model ℕ).Mt T.sem (Pool.Env.still _ emp) D
      (Pool.Cfg.closed t (parallel.den (.unit, l)) (cell l 0)) .unit
      (((Pool.Cfg.closed t (Tree.ret ()) (cell l 0)).dropThr t).putOut t () (cell l 0)) .unit :=
  Proofs.ends l t D ht env part

/-- (G1) in the author's effect relation. Even a lockset-free invariant
fails for total safety. The same conclusion is valid on runs. -/
theorem counterexample :
    (scTot T).ValidReg post parallel pre ∧ CEffRegR post parallel pre Fx.one ∧
      inv.LocksetFree ∧ (scRuns T).ValidReg target parallel start ∧
      ¬ (scTot T).ValidReg target parallel start :=
  ⟨receiver.1, Reserved.CEffReg.author_iff.mp receiver.2, independent, partialInvariant.1, not_total⟩

/-- No read-only total typing at the wide post is derivable in the frozen calculus. -/
theorem not_derivable {δ : Fx} (ro : δ.ro) : ¬ Der (.reg .tot post parallel pre δ) :=
  Proofs.not_derivable ro

/-- The same equation cannot have flag false. Otherwise eq-effect gives the forbidden type. -/
theorem not_inner : ¬ Der (.eqReg false post parallel serial pre) :=
  Proofs.not_inner

end
end SSA.RunEffects.TotalInvariant
