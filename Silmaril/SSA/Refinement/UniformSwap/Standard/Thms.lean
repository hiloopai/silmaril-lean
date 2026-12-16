module

public import Silmaril.SSA.Refinement.UniformSwap.Footprint.Thms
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
open Nom Pool SepAlg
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

end SSA.Designated.SC.Std
