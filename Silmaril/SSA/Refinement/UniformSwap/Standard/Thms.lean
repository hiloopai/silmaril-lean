module

public import Silmaril.SSA.Refinement.UniformSwap.Footprint.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Choices.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Paths.Thms
public import Silmaril.SSA.Refinement.UniformDer.Standard.Thms

/-!
# Private inputs and the fixed standard-heap square

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open _root_.SSA.Designated.Ref.UniformSwap
open Nom Pool SepAlg Pool.PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l k m m' : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'} {s : CTm (thr A) Γ ξ l (.lab k)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

variable (pure : h.Pure)
    (ds : CDer (specs A) (eff A) (ax A) (.lab .part L s K))
    (dt : CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M) t M))
    (dt' : CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M') t' M'))
    (dh : CDer (specs A) (eff A) (ax A) (.lab .part M' h M))
    (eq : CDerOn (specs A) (eff A) (ax A) Rules (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M))

include pure ds dt dt' dh eq

/-- Under exactly the fixed-heap premise and four unrestricted
typings, failure of the outer equation means one good context isolates
one private name of the source, at *all* fresh replacements. -/
theorem fixUnif_iff_no_isolation :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M ↔ ¬ IsolatedInput M (.fix s t) h :=
  feedback_iff_no_isolation equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh) (sound_rules (j := .lab _ _ _ _) eq)

/-- Equivalently, compare the source to itself after a private swap,
starting with a single thread and both names known. -/
theorem fixUnif_iff_swaps :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M ↔ PrivateSwaps M (.fix s t) h :=
  feedback_iff_swaps equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh) (sound_rules (j := .lab _ _ _ _) eq)

/-- Exact retention test. The finite set on the right depends on the
source label and context only, and has no computability claim. -/
theorem fixUnif_iff_retains :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M ↔ Retains M (.fix s t) h :=
  (fixUnif_iff_no_isolation pure ds dt dt' dh eq).trans retains_iff.symm

/-- Every divergence observation agrees, without a retention, variant,
absence-of-choice or bound on scheduling assumption. -/
theorem fixUnif_divAt
    {γ : (model A).env Γ} {x : (model A).lab m} {q : LPart A (Heap A) (thr A).Fml} (hx : q ∈ M.at γ x)
    {D : Finset A} (dx : supp γ ∪ supp x ⊆ D)
    {E : Pool.Env A (Heap A) (thr A).Fml ((model A).lab l)} [MulAction (FinPerm A) E.Q]
    {U : Tbl A (Heap A) (thr A).Fml} {i : A} {o : Option (thr A).Fml} {e e' : E.Q}
    (start : Start E D U i q.1 o e)
    (fits : Fits (thr A).sem (Cfg.one U i ((CTm.fix s t).den γ x) q.1 o) (E.part e)) :
    DivAt (model A).Mt (thr A).sem E D (Cfg.one U i ((CTm.fix s t).den γ x) q.1 o) e e' ↔
      DivAt (model A).Mt (thr A).sem E D (Cfg.one U i ((h.ssubst (.fix s t')).den γ x) q.1 o) e e' :=
  feedback_divAt equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh)
    (sound_rules (j := .lab _ _ _ _) eq) (finiteBranching _) hx dx start fits

/-- The only possible obstruction is a fixed pool in which the original
input enables infinitely many marks and no fresh replacement does. -/
theorem fixUnif_iff_no_marked :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      ∀ γ x q y a, q ∈ M.at γ x → h.den γ x = Tree.ret y →
        a ∈ supp x → a ∉ supp γ ∪ supp y ∪ supp q.1 →
        ¬ Pool.UniformSwap.Signal.marked.isolates (model A).Mt (thr A).sem ((CTm.fix s t).den γ) (supp γ) x q.1 a :=
  feedback_iff_no_marked equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh)
    (sound_rules (j := .lab _ _ _ _) eq) (finiteBranching _)

/-- The seven unconditional inclusions on actual observer histories. -/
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
    (sound_rules (j := .lab _ _ _ _) eq) (finiteBranching _) hx dx start fit

/-- A counterexample exists for this square exactly when one observer
distinguishes two admitted inputs of the source differing by one private
swap, despite equality of all finite histories. -/
theorem fixUnif_failure_iff :
    ¬ CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M ↔ SeparatesSwap M (.fix s t) h :=
  feedback_failure_iff equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh)
    (sound_rules (j := .lab _ _ _ _) eq) (finiteBranching _)

end SSA.Designated.SC.Std
