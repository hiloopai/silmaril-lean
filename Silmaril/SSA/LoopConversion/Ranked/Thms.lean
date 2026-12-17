module

public import Silmaril.SSA.LoopConversion.Alternatives.Thms
public import Silmaril.SSA.LoopConversion.Divergence.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankDerivation.Thms
import Silmaril.Proofs.SSA.LoopConversion.Ranked.Equation

/-!
# Well-founded mark tests in Neel Krishnaswami's loop simulation square

Case (c) of *ssa-v2*, `notes/concurrent/ghost.md`, lines 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`. These are independent
proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/loop-ranks.md`.
-/

public section

namespace SSA.LoopConversion.Ranked

open Nom SepAlg Pool Designated.SC Designated.Ref Labels
open Sys.MarkRank Pool.UniformSwap
open scoped ProdAlg

section General

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)

include he hi hw hl in
/-- A forward backup is necessarily silent at any final label type.
Use immediate feedback in both loops. -/
theorem silent (L : LTyR T.parts Γ l)
    (aux : ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) J J' h) :
    SilentAt l J h :=
  Proofs.silent he hi hw hl L aux

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
  (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)
  (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u))
  (rank : Designated.Ref.UniformSwap.NoRankDrop J (t.ssubst (edge h)) (h.ssubst u))

include he hi hw hl ve vt vu vh sq rank

/-- Transfer every well-founded demand from the original to the converted
loop. Only a one-way round comparison and the ordinal test on the same
rounds are needed. No silence, totality or finite branching is required. -/
theorem backward_tests {γ : I.env Γ} {x : I.lab m} {p : LPart A W T.Fml} {D : Finset A}
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (j : Test) :
    RankAt I.Mt T.sem j D ((CTm.fix e t).den γ x) ((h.ssubst (.fix e u)).den γ x) p.1 :=
  Proofs.backward_tests he hi hw hl ve vt vu vh sq rank had env j

/-- The backward simulation for all five run observations. No limit
on the number of outcomes or loss of private names is needed. -/
theorem backward (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (quiet : SilentAt l J h) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  Proofs.backward he hi hw hl ve vt vu vh sq rank fin quiet

omit sq vh in
/-- A forward backup and the ordinal check on one round imply the
loop equation. The backup supplies partial validity and silence of
the conversion, and the other direction of simulation. -/
theorem simulation (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h)
    (aux : ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) J J' h) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.simulation he hi hw hl ve vt vu rank fin sq aux

end General

open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)

section Standard

variable {A : Type} [DecidableEq A] [Infinite A] {R : Bool → SSA.Ref.CRuleD16 → Prop}
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}
  (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (der : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R
    (.eqLab true (.prod K J') (t.ssubst (edge h)) (h.ssubst u) J))

include ve vt vu der

/-- On the standard SC heap the revised outer equation rules discharge
the ordinal test. Silence suffices for the original-to-converted order. -/
theorem standard_backward (vh : CValidLab J' h J) (quiet : SilentAt l J h) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  backward equivariantD16 noInventD16 Heap.w1 localActD16 ve vt vu vh
    (fun γ x p a D g w => (RunOrder.SC.Std.sound_runs _ der γ x p a D g w).2.2.1)
    (RunOrder.SC.Std.noRankDrop_of_derivation der) (finiteBranching _) quiet

/-- For a derived square the forward backup suffices for the full
equation. In particular, private stores need no name-retention test. -/
theorem standard (aux : ForwardBackup (PoolOrders.SC.Std.poolEq A) J J' h) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  simulation equivariantD16 noInventD16 Heap.w1 localActD16 ve vt vu
    (RunOrder.SC.Std.noRankDrop_of_derivation der) (finiteBranching _) (RunOrder.SC.Std.sound_runs _ der) aux

end Standard

end SSA.LoopConversion.Ranked
