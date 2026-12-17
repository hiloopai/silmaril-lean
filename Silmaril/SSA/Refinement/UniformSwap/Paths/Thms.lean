module

public import Silmaril.SSA.Refinement.UniformSwap.Paths.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Paths

/-!
# Single-thread schedules at two inputs of the same projected value

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg Pool.PoolTraces.History
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

variable (pure : h.Pure) (hs : CValidLab L s K)
  (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
  (hh : CValidLab M' h M) (eq : UniformDer.Square (EqSem.pool T he hi hw hl) K M M' t t' h)

include he hi hw hl pure hs ht ht' hh eq

/-- Forward inclusion holds for all finite histories, even ending in divergence.
Reverse inclusion also matches each marked path coherently. -/
theorem feedback_histories (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m'))
    {γ : I.env Γ} {x : I.lab m} {q : LPart A W T.Fml} (hx : q ∈ M.at γ x)
    {D : Finset A} (dx : supp γ ∪ supp x ⊆ D)
    {E : Pool.Env A W T.Fml (I.lab l)} [MulAction (FinPerm A) E.Q]
    {U : Tbl A W T.Fml} {i : A} {o : Option T.Fml} {z : E.Q}
    (start : Start E D U i q.1 o z)
    (fit : Fits T.sem (Cfg.one U i ((CTm.fix s t).den γ x) q.1 o) (E.part z)) :
    let σ := Cfg.one U i ((CTm.fix s t).den γ x) q.1 o
    let σ' := Cfg.one U i ((h.ssubst (.fix s t')).den γ x) q.1 o
    FiniteInclusion I.Mt T.sem E D σ σ' z ∧ Inclusion I.Mt T.sem E D σ' σ z :=
  Proofs.feedback_histories he hi hw hl pure hs ht ht' hh eq hf hx dx start fit

/-- Within any admitted fiber, every literal finite observer history is
possible at both inputs, including divergence at its end. -/
theorem fiber_histories (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m'))
    {γ : I.env Γ} {x y : I.lab m} {q : LPart A W T.Fml}
    (hx : q ∈ M.at γ x) (hy : q ∈ M.at γ y) (same : h.den γ x = h.den γ y)
    {D : Finset A} (dx : supp γ ∪ supp x ⊆ D) (dy : supp γ ∪ supp y ⊆ D)
    {E : Pool.Env A W T.Fml (I.lab l)} [MulAction (FinPerm A) E.Q]
    {U : Tbl A W T.Fml} {i : A} {o : Option T.Fml} {z : E.Q}
    (start : Start E D U i q.1 o z)
    (fit : Fits T.sem (Cfg.one U i ((CTm.fix s t).den γ x) q.1 o) (E.part z)) :
    FiniteInclusion I.Mt T.sem E D (Cfg.one U i ((CTm.fix s t).den γ x) q.1 o)
      (Cfg.one U i ((CTm.fix s t).den γ y) q.1 o) z :=
  Proofs.fiber_histories he hi hw hl pure hs ht ht' hh eq hf hx hy same dx dy start fit

/-- With finite internal branching, any failure has a single-thread
witness distinguishing the source from a private swap of itself. -/
theorem feedback_failure_iff (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m')) :
    ¬ CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      SeparatesSwap M (.fix s t) h :=
  Proofs.feedback_failure_iff he hi hw hl pure hs ht ht' hh eq hf

end SSA.Designated.Ref.UniformSwap
