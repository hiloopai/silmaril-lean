module

public import Silmaril.SSA.LoopConversion.Divergence.Defs
public import Silmaril.SSA.LocalDivergence.Orbits.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Choices.Thms
import Silmaril.Proofs.SSA.LoopConversion.Divergence.Equation

/-!
# Infinite observations in Neel Krishnaswami's loop square

Independent extension of the finite cuts in `SSA.LoopConversion.Labels`.
See *ssa-v2*, `notes/concurrent/ghost.md`, case (c) at
`40205948d21147ae5b2b42aff969102051e0c930`, and `NOTICES/KrishnaswamiSSA`.
The guide is `docs/ssa/ssa-v2/comparisons/loop-divergence.md`.
-/

public section

namespace SSA.LoopConversion.Divergence

open Nom SepAlg Pool Designated.SC Designated.Ref Labels
open scoped ProdAlg

universe u

/-- A partial safety postcondition excluding right results of the
finite rounds is a sufficient bound in any fitting observer.
The rounds may themselves diverge or wait. -/
theorem no_feedback_of_leftPost {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
    [NomSepAlg A W] [Nominal A F] [Nominal A X] [Nominal A Y]
    [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {M : Machine A S W} {sem : F → Set (Part A W F)} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
    {D : Finset A} {a : Y} {p : Part A W F} {E : Pool.Env A W F X} {q : E.Q}
    {U : Tbl A W F} {t : A} {o : Option F} {n : ℕ}
    (ok : M.SafeD sem leftPost (fun _ => ∅) D (Tree.rounds c n a) p)
    (fit : Fits sem (Cfg.one U t (Tree.rounds c n a) p o) (E.part q)) :
    ¬ LiveFeedback M sem c E D U t a p o q n :=
  Proofs.no_feedback_of_leftPost ok fit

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

variable {E : Pool.Env A W T.Fml (I.lab l)} [MulAction (FinPerm A) E.Q]
  {γ : I.env Γ} {x : I.lab m} {p : LPart A W T.Fml} {D : Finset A} {q : E.Q}
  {σ : Cfg A I.sig W T.Fml (I.lab l)} {i : A} {v : T.Tr (I.lab l)}

variable {c : CTm T Γ ξ (.prod l m') (.lab m')}

include he hi hw hl

/-- Test autonomous divergence of a prefixed loop beside any fixed good
pool. All finite budgets use the same context. The prefix can change
the part, fork, block or have several outcomes. -/
theorem prefixed_cuts (vh : CValidLab J' h J) (vc : CValidLab (.prod L J') c J')
    (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (part : supp p.1 ⊆ D)
    (ht : σ.pool.val i = some (v, p.1)) (hk : Known E D σ q) (hg : Good I.Mt T.sem D σ (E.part q)) :
    let run := fun w => (sys I.Mt T.sem E).Div (D, σ.setThr i w p.1, q)
    let full := Tree.bind (h.den γ x) (Tree.dagger (c.den γ))
    let cut := fun n => Tree.bind (h.den γ x) (Tree.cutOff (c.den γ) (fun _ => ⊥) n)
    run full ↔ ∀ n, run (cut n) :=
  let cuts := Proofs.prefixed_cuts he hi hw hl vh vc had env part ht hk hg
  ⟨cuts.2.2.1, cuts.2.2.2 fin⟩

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
  (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)
include ve vt vu vh

/-- From the converted loop to the original. Internal branching of the
original shadow pools must be finite up to renaming. -/
theorem forward (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m))
    (sq : Ordered J (h.ssubst u) (t.ssubst (edge h))) (quiet : SilentAt l J h)
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (part : supp p.1 ⊆ D)
    (ht : σ.pool.val i = some (v, p.1)) (hk : Known E D σ q) (hg : Good I.Mt T.sem D σ (E.part q)) :
    (sys I.Mt T.sem E).Div (D, σ.setThr i ((h.ssubst (.fix e u)).den γ x) p.1, q) →
      (sys I.Mt T.sem E).Div (D, σ.setThr i ((CTm.fix e t).den γ x) p.1, q) :=
  (Proofs.stationary he hi hw hl ve vt vu vh quiet had env part ht hk hg).1 fin sq

/-- From the original loop to the converted loop. The extra state on the
right records whether the prefix has run. Neither direction checks which
names the prefix keeps or counts its outcomes. -/
theorem backward (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u)) (quiet : SilentAt l J h)
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (part : supp p.1 ⊆ D)
    (ht : σ.pool.val i = some (v, p.1)) (hk : Known E D σ q) (hg : Good I.Mt T.sem D σ (E.part q)) :
    (sys I.Mt T.sem E).Div (D, σ.setThr i ((CTm.fix e t).den γ x) p.1, q) →
      (sys I.Mt T.sem E).Div (D, σ.setThr i ((h.ssubst (.fix e u)).den γ x) p.1, q) :=
  (Proofs.stationary he hi hw hl ve vt vu vh quiet had env part ht hk hg).2 fin sq

/-- Transfer divergence at the same observer state after any finite
interaction. Only the order from original to converted is used.
No branching restriction is imposed on the observer. -/
theorem backward_divAt (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u)) (quiet : SilentAt l J h)
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D)
    {U : Tbl A W T.Fml} {o : Option T.Fml} {q' : E.Q}
    (hs : Start E D U i p.1 o q) (hf : Fits T.sem (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) (E.part q)) :
    DivAt I.Mt T.sem E D (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) q q' →
      DivAt I.Mt T.sem E D (Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o) q q' :=
  Proofs.backward_divAt he hi hw hl ve vt vu vh fin sq quiet had env hs hf

/-- The converted loop adds no divergence at this observer if one
finite depth of original feedback is unavailable while it can still move. -/
theorem forward_divAt (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m))
    (sq : Ordered J (h.ssubst u) (t.ssubst (edge h))) (quiet : SilentAt l J h)
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D)
    {U : Tbl A W T.Fml} {o : Option T.Fml} {q' : E.Q} {n : ℕ}
    (hs : Start E D U i p.1 o q) (hf : Fits T.sem (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) (E.part q))
    (no : ¬ LiveFeedback I.Mt T.sem ((UniformDer.withExit e t).den γ) E D U i x p.1 o q n) :
    DivAt I.Mt T.sem E D (Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o) q q' →
      DivAt I.Mt T.sem E D (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) q q' :=
  Proofs.forward_divAt he hi hw hl ve vt vu vh fin sq quiet had env hs hf no

/-- At such a depth, each round inclusion implies the same inclusion
for infinitely many marked moves. Neither silence nor finite branching
is needed here. -/
theorem marked
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D)
    {U : Tbl A W T.Fml} {o : Option T.Fml} {n : ℕ}
    (hs : Start E D U i p.1 o q) (hf : Fits T.sem (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) (E.part q))
    (no : ¬ LiveFeedback I.Mt T.sem ((UniformDer.withExit e t).den γ) E D U i x p.1 o q n) :
    let old := Infs I.Mt T.sem E D (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) q
    let new := Infs I.Mt T.sem E D (Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o) q
    (Ordered J (h.ssubst u) (t.ssubst (edge h)) → new → old) ∧
    (Ordered J (t.ssubst (edge h)) (h.ssubst u) → old → new) :=
  Proofs.marked he hi hw hl ve vt vu vh had env hs hf no

/-- Under the square and silence, equality fails precisely at a
separating observer with live original feedback at every depth. -/
theorem feedback_iff (fo : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m))
    (fn : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h)
    (quiet : SilentAt l J h) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J ↔
      ¬ Separation J e t u h :=
  Proofs.feedback_iff he hi hw hl ve vt vu vh fo fn sq quiet

/-- Obtain the full equation if, at each input, a finite number
of original rounds is partially safe with a left-only postcondition.
This requires no termination bound on the individual rounds. -/
theorem feedback_of_leftPost (fo : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m))
    (fn : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h)
    (quiet : SilentAt l J h)
    (bound : ∀ γ x, ∀ p ∈ J.at γ x, ∀ D, supp γ ∪ supp x ⊆ D → supp p.1 ⊆ D →
      ∃ n, I.Mt.SafeD T.sem leftPost (fun _ => ∅) D (Tree.rounds ((UniformDer.withExit e t).den γ) n x) p.1) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.feedback_of_leftPost he hi hw hl ve vt vu vh fo fn sq quiet bound

end General

open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)

/-- On the designated standard SC heap, the original invariant and
loop alone determine which inputs still need infinite tests. -/
theorem standard {A : Type} [DecidableEq A] [Infinite A]
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
    {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
    {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
    {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
    {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}
    (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
    (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
    (quiet : SilentAt l J h) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J ↔ ¬ Separation J e t u h :=
  feedback_iff equivariantD16 noInventD16 Heap.w1 localActD16 ve vt vu vh
    (finiteBranching _) (finiteBranching _) sq quiet

end SSA.LoopConversion.Divergence
