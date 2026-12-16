module

public import Silmaril.SSA.Refinement.UniformDer.Local.Thms
public import Silmaril.SSA.Refinement.Outer.Standard.Thms
import Silmaril.SSA.Refinement.TypedEndpoints.Examples.Thms

/-!
# Standard-heap uniformity from local or inner squares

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
  (hp : h.Pure) (hs : CValidLab L s K) (ht : CValidLab (.prod K M) t M)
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
