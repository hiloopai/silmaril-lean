module

public import Silmaril.SSA.Refinement.UniformDer.Local.Thms
public import Silmaril.SSA.Refinement.UniformDer.Finite.Thms
public import Silmaril.SSA.Refinement.UniformDer.Syntax.Thms
public import Silmaril.SSA.Refinement.UniformDer.Reflag.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.MetaAx.Thms
public import Silmaril.SSA.Refinement.Outer.Standard.Thms
import Silmaril.SSA.Refinement.TypedEndpoints.Examples.Thms

/-!
# Standard-heap uniformity from local, varied or inner squares

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l k m m' : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'} {s : CTm (thr A) Γ ξ l (.lab k)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

/-- A typing in the unrestricted standard calculus gives partial validity. -/
theorem validLabel_of_der {u : CTm (thr A) Γ ξ l (.lab m)}
    (d : CDer (specs A) (eff A) (ax A) (.lab .part L u M)) : CValidLab L u M :=
  (d.valid equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (EffGens.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff A) (eff_actValid A))
    (teqEq A) sat_teqEq_inner keepsEff_teqEq detSound_teqEq unif_teqEq).1

/-- The rules used by `derive_feedback` have unconditional standard pool soundness. -/
theorem sound_rules {j : CEqJ (thr A)} (d : CDerOn (specs A) (eff A) (ax A) Rules (j.judg true)) :
    j.Holds (poolEq A) :=
  sound_of_no_fixUnif (by simp [Rules]) d

/-- An outer equation proved without outer law steps holds at its type.
This permits unrestricted uniformity, including nested uses. -/
theorem sound_without_outer_law {R : Bool → CRuleD16 → Prop} (no : ¬ R true .law)
    {j : CEqJ (thr A)} (d : CDerOn (specs A) (eff A) (ax A) R (j.judg true)) :
    j.Holds (teqEq A) :=
  CEq.sound_std_teq (reflag_inner no d).toOn

/-- Take the premise from the fixed standard axioms and allow thread laws.
Only the premise's proof must exclude unrestricted outer uniformity.
Neither forward infinite test is assumed by the typing rules. -/
theorem fixUnif_iff_of_der (pure : h.Pure)
    (ds : CDer (specs A) (eff A) (ax A) (.lab .part L s K))
    (dt : CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M) t M))
    (dt' : CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M') t' M'))
    (dh : CDer (specs A) (eff A) (ax A) (.lab .part M' h M))
    (eq : CDerOn (specs A) (eff A) (ax A) Rules (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      ∀ γ x, ∀ q ∈ M.at γ x, ∀ D : Finset A, supp γ ∪ supp x ⊆ D → supp q.1 ⊆ D →
        Pool.ShowsInfS (model A).Mt (thr A).sem (fun _ => ∅) D
          ((CTm.fix s t).den γ x) ((h.ssubst (.fix s t')).den γ x) q.1 :=
  feedback_iff_infinite equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh)
    (sound_rules (j := .lab _ _ _ _) eq)

/-- With a variant there is no residual test. Unlike the syntactic
elimination, this allows all typing rules including `roInv`. -/
theorem fixUnif_variant_of_der {O : sigD16.Ty} {V : LTyR (thr A).parts (O :: Γ) m}
    (ρ : (thr A).parts.ty O → (thr A).parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm A) a b, ρ a b → ρ (π • a) (π • b)) (wf : WellFounded ρ)
    (ds : CDer (specs A) (eff A) (ax A) (.lab .part L s K))
    (dt : CDer (specs A) (eff A) (ax A) (.lab .part (.prod K.wk (V.lower ρ hρ)) t.wkG V))
    (dt' : CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M') t' M'))
    (eq : CDerOn (specs A) (eff A) (ax A) Rules (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') V.ex)) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) V.ex :=
  feedback_variant equivariantD16 Heap.w1 ρ hρ wf (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (sound_rules (j := .lab _ _ _ _) eq)

variable (hp : h.Pure) (hs : CValidLab L s K) (ht : CValidLab (.prod K M) t M)
  (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)

include hp hs ht ht' hh

/-- On the standard heap, a local outer square suffices, even if the
pure change of state discards names and the loops never terminate. -/
theorem fixUnif_local (empty : AdmitsEmpty M) (a : t.Local) (b : t'.Local)
    (eq : Square (poolEq A) K M M' t t' h) :
    CEqLab (teqEq A) L (.fix s t) (h.ssubst (.fix s t')) M :=
  feedback_local equivariantD16 noInventD16 Heap.w1 localActD16 empty hp a b hs ht ht' hh eq

/-- An inner derivation of the premise suffices even for bodies with thread
nodes, with no restriction on names, tokens, or the inner rules. -/
theorem fixUnif_of_inner {R : Bool → CRuleD16 → Prop}
    (eq : CDerOn (specs A) (eff A) (ax A) R (.eqLab false (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)) :
    CEqLab (teqEq A) L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLab.fixUnif equivariantD16 Heap.w1 unif_teqEq hp hs ht ht' hh
    (CEq.sound_std_teq (j := .lab _ _ _ _) eq)

omit hp hs ht ht' hh in
/-- Either result yields both the released pool equation and the full R0
order in both directions, including the stuck and infinite-path clauses. -/
theorem pool_and_runs_of_teq {u v : CTm (thr A) Γ ξ l (.lab m)} (eq : CEqLab (teqEq A) L u v M) :
    CEqLab (poolEq A) L u v M ∧
      ∀ γ x, ∀ q ∈ M.at γ x, ∀ D : Finset A, supp γ ∪ supp x ⊆ D → supp q.1 ⊆ D →
        Pool.EquivRet (model A).Mt (thr A).sem D (u.den γ x) (v.den γ x) q.1 :=
  ⟨CEqJ.holds_pool_of_teq equivariantD16 noInventD16 Heap.w1 localActD16 (j := .lab L u v M) eq,
    label_runs equivariantD16 noInventD16 Heap.w1 localActD16 Refinement.TypedEndpoints.standard_I0 eq⟩

end SSA.Designated.SC.Std
