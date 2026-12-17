module

public import Silmaril.SSA.Refinement.RunUniformity.Typed.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolThr.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Standard.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqTEqEff.Thms
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Standard

/-!
# The revised standard-heap square

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RunOrder.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.SC _root_.SSA.Designated.SC.Std
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open _root_.SSA.Designated.Ref.UniformSwap
open Nom Pool SepAlg Pool.PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l k m m' : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'} {s : CTm (thr A) Γ ξ l (.lab k)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

/-- Determinacy for the standard pool equality on runs. This uses
the stronger conclusion of the earlier determinacy theorem. -/
theorem detSound_std : (poolEq A).DetSound (effSem A) :=
  Proofs.detSound_std (A := A)

/-- Unrestricted partial label typing under the revised law table. -/
theorem validLabel_of_der {u : CTm (thr A) Γ ξ l (.lab m)}
    (d : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part L u M)) : CValidLab L u M :=
  Proofs.validLabel_of_der d

/-- T2 with all the revised thread laws, inner rules and determinacy.
The sole excluded rule is unrestricted outer uniformity. -/
theorem sound_of_no_fixUnif {R : Bool → CRuleD16 → Prop} (no : ¬ R true .fixUnif)
    {j : CEqJ (thr A)} (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (j.judg true)) :
    j.Holds (poolEq A) :=
  CEq.sound_std (fun _ => detSound_std) (fun u => (no u).elim) d

variable (pure : h.Pure)
    (ds : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part L s K))
    (dt : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part (.prod K M) t M))
    (dt' : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part (.prod K M') t' M'))
    (dh : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part M' h M))
    (eq : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) Rules (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M))

include pure ds dt dt' dh eq

omit pure ds dt dt' dh in
/-- Only the premise needs a restricted derivation. -/
theorem square_runs : UniformDer.Square (poolEq A) K M M' t t' h :=
  sound_of_no_fixUnif (by simp [Rules]) (j := .lab _ _ _ _) eq

/-- The two pool equations are equivalent at these loops, given a
round derivation in the *revised* calculus. -/
theorem fixUnif_iff_pool :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      CEqLab (Designated.SC.Std.poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M :=
  Designated.Ref.RunUniformity.feedback_iff_pool equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh) (square_runs eq)

/-- All finite histories transfer both ways and marked paths transfer in reverse. -/
theorem fixUnif_histories
    {γ : (model A).env Γ} {x : (model A).lab m} {q : LPart A (Heap A) (thr A).Fml} (hx : q ∈ M.at γ x)
    {D : Finset A} (dx : supp γ ∪ supp x ⊆ D)
    {E : Pool.Env A (Heap A) (thr A).Fml ((model A).lab l)} [MulAction (FinPerm A) E.Q]
    {U : Tbl A (Heap A) (thr A).Fml} {i : A} {o : Option (thr A).Fml} {z : E.Q}
    (start : Start E D U i q.1 o z)
    (fit : Fits (thr A).sem (Cfg.one U i ((CTm.fix s t).den γ x) q.1 o) (E.part z)) :
    let σ := Cfg.one U i ((CTm.fix s t).den γ x) q.1 o
    let σ' := Cfg.one U i ((h.ssubst (.fix s t')).den γ x) q.1 o
    FiniteInclusion (model A).Mt (thr A).sem E D σ σ' z ∧ Inclusion (model A).Mt (thr A).sem E D σ' σ z :=
  feedback_histories equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh)
    (Designated.Ref.RunUniformity.forget_square equivariantD16 noInventD16 Heap.w1 localActD16 (square_runs eq))
    (finiteBranching _) hx dx start fit

/-- Failure of all-five equality is exactly separation of the source
from a single private swap by a marked path. -/
theorem fixUnif_failure_iff :
    ¬ CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M ↔ SeparatesSwap M (.fix s t) h :=
  (not_congr (fixUnif_iff_pool pure ds dt dt' dh eq)).trans <|
  feedback_failure_iff equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh)
    (Designated.Ref.RunUniformity.forget_square equivariantD16 noInventD16 Heap.w1 localActD16 (square_runs eq))
    (finiteBranching _)

end SSA.RunOrder.SC.Std
