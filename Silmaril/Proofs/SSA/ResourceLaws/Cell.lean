module

public import Silmaril.SSA.ResourceLaws.Loop.Thms
public import Silmaril.SSA.FixIgnores.HeapExample.Thms

/-! Neel Krishnaswami's base calculus §4.9. New derivations for the
nondeterministic cell loop. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws.Proofs

open Nom Ref BaseStructure SSA.Std Silmaril.SSA.FixIgnores Silmaril.SSA.FixIgnores.HeapExample

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {sg : Specs (model 𝔸)}

private theorem dispatch_cut {l : sig.LTy} {L : LTyR (model 𝔸) ctx l}
    {z : RTm (model 𝔸) ctx l (.lab (.prod label label))}
    (d : Der sg (HeapTypicality.effects 𝔸) (.lab .part L z (.prod invariant invariant))) :
    Der sg (HeapTypicality.effects 𝔸) (.lab .part L (dispatch.ssubst z) invariant) := by
  let E := HeapTypicality.effects 𝔸
  have h := weaken_nameFree (heapSubst 𝔸) (weaken_nameFree (heapSubst 𝔸) d flag supp_choice)
    .unit supp_punit
  change Der sg E (.lab .part (L.wk (A := flag) |>.wk (A := .unit)) z.wk.wk
    (.prod invariant.wk.wk invariant.wk.wk)) at h
  refine Der.subLab (M := .arr flag (Assn.emp.star owns) (Fx.none.both Fx.none)) ?_
    (.arr (fun _ _ h => h) (Fx.le_none _))
  refine Der.lam (𝓔 := E) (ε := Fx.none.both Fx.none) ?_
  refine Der.case (𝓔 := E) (ε := Fx.none) (ε' := Fx.none) ?_ ?_
  · exact (Der.app h.fst (.inl .unit) (Fx.le_none _)).conseq (fun _ _ h => h.1)
  · exact (Der.app h.snd (.inl .unit) (Fx.le_none _)).conseq (fun _ _ h => h.1)

/-- The actual M9 premise for the standard two-round loop. No signature equation is used. -/
theorem cell_premise (sg : Specs (model 𝔸)) :
    Der sg (HeapTypicality.effects 𝔸) (.eqLab (.prod invariant invariant)
      (onBack owns body) (hv owns (onBack owns body)) invariant) := by
  have st : Der sg (HeapTypicality.effects 𝔸)
      (.lab .part (.prod invariant invariant) .stoup (.prod invariant invariant)) := Der.stoup
  have back := Der.pair st.fst (hv_of_typed (heapSubst 𝔸) precise supp_choice st.snd)
  unfold onBack body
  rw [hv_cut]
  exact (hv_idempotent (heapSubst 𝔸) precise supp_choice (dispatch_cut back)).symmLab

/-- Both iterations of the nondeterministic cell example in the base equational calculus. -/
theorem cell_loop (sg : Specs (model 𝔸)) :
    Der sg (HeapTypicality.effects 𝔸) (.eqLab invariant
      (.fix .stoup body) (hv owns (.fix .stoup body)) invariant) := by
  have ht : Der sg (HeapTypicality.effects 𝔸) (.lab .part (.prod invariant invariant)
      dispatch invariant) := dispatch_cut Der.stoup
  have hs : Der sg (HeapTypicality.effects 𝔸) (.lab .part invariant .stoup invariant) := Der.stoup
  have loop := Der.fix hs (hv_of_typed (heapSubst 𝔸) precise supp_choice ht)
  exact fix_prefix (heapSubst 𝔸) precise supp_choice hs ht (dispatch_cut (Der.pair hs loop))

end SSA.ResourceLaws.Proofs
