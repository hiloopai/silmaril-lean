module

public import Silmaril.SSA.OuterSoundness.Defs
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.ThreadLaws.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqPoolRoCut.Thms

import Silmaril.Proofs.SSA.OuterSoundness.Laws

/-!
# Typed outer laws
Adaptation of Neel Krishnaswami's assembly in `Conc/EqPoolGoals.lean`
at the reference revision, using individual proofs on the pinned semantics.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.OuterSoundness

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {𝓔 : CEffAlg T} {Ax : CAx T} {Es : EffSem I}

/-- From the inner laws derive the pinned satisfaction condition at the outer
flag. The fork-join proof needs scoping only on denotations of actual children. -/
theorem sat_outer (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
    (hInner : (EqSem.pool T hE hI hW1 hL).Sat Es 𝓔 Ax false) :
    (EqSem.pool T hE hI hW1 hL).Sat Es 𝓔 Ax true :=
  Proofs.sat_outer hE hI hW1 hL hLP hInner

/-- The typed outer law package is inhabited by the standard heap model. -/
theorem sat_standard : (Std.poolEq 𝔸).Sat (Std.effSem 𝔸) (Std.eff 𝔸) (Std.ax 𝔸) true :=
  sat_outer Std.equivariant Std.noInvent Heap.w1 Std.localAct
    (locksPrecise_of_precise Std.thr_precise) Std.sat_poolEq_inner_proved

end SSA.OuterSoundness
