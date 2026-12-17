module

public import Silmaril.Proofs.SSA.HeapObservationCongruence.Finite
public import Silmaril.Proofs.SSA.HeapObservationCongruence.Stage
public import Silmaril.SSA.RuleCorrespondence.Heap

/-! Build a nonblocking implementation using the real unframed runs.
Compare the original producer in the smaller table. At a general caller
stage the entire left binding, keeping the label and its contract intact. -/

public section
namespace SSA.HeapObservationCongruence.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Standard BasePreservation Escape AllocationCongruence HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {m : Mode} {ε : Fx} {d n : ℕ}
  {r : RTm (model N) Γ (.arr A) .reg} {P : Assn (model N) Γ} {V : Assn (model N) (A :: Γ)}
  {p : Parameters.Code N Γ} {K : LTyR (model N) Γ (.arr p.A)}

theorem localPost {φ : Fx} (t : WithHeap (.reg m (.arr A V φ) r P ε)) : LocalPost n r P V := by
  have h := (RuleCorrespondence.base_sound t).typ
  intro γ w hw
  refine ⟨(h γ w hw _ _ (join_emp w)).1, fun C a u hx hd _ => ?_⟩
  obtain ⟨q, hj, hq⟩ := (h γ).exits ((LTyR.arr A V φ).supports_post γ) hw (join_emp w) hx
    (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hd)
  rwa [join_func hj (join_emp q)]

theorem equation (σ : Subst Γ Δ) (path : Observed.Path p.A d n p.c) (t : WithHeap (.reg m K p.c p.P ε))
    (ok : LocalPost n p.c p.P (freshExit p.Q)) :
    WithAlloc (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  rw [ProducerTest.specialized]
  have a := Observed.strong σ path p.exactPre ok
  exact .transReg (compare σ path t) (of_base (ProducerTest.normalize (fun _ => p.exactPre _)
    (subst_noChoice p.uniquePost σ) (ε := Fx.nbOnly) trivial a))

theorem fresh (path : Observed.Path p.A d n p.c) (t : WithHeap (ProtectedNames.trial p)) :
    WithAlloc (ProducerTest.fresh p) := by
  have a : WithHeap (.reg .tot (.arr p.A (freshExit p.Q) .one) p.c p.P Fx.nbOnly) := by
    refine .conseq (.exReg (𝓔 := effects N) (ε := Fx.nbOnly) t) ?_
    intro γ w hw
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
    refine ⟨x, hw, ?_⟩
    change Disjoint (supp x) (supp γ)
    rwa [supp_name, Finset.disjoint_singleton_left]
  have e := equation (Subst.ofRen (Ren.wk (A := Addr))) path a (localPost a)
  have h := wk_subst (ProducerTest.equation p) Addr ▸ e
  exact .conseqEq h (fun _ _ a => a.1)

theorem call (u : Parameters.Call p Δ) (path : Observed.Path p.A d n p.c)
    (ok : LocalPost n p.c p.P (freshExit p.Q)) {δ δ' : Fx}
    (a : WithHeap (u.site δ δ').left) (b : WithHeap (u.site δ δ').right) : WithHeap (u.site δ δ').equation := by
  have h := to_heap (of_base (Observed.strong u.args path p.exactPre ok))
  obtain ⟨left, eq⟩ := staged a
  exact .transReg eq (.replace u.r h trivial (fun _ => p.exactPre _) (subst_noChoice p.uniquePost u.args)
    (fun x => ⟨x, rfl⟩) left b)

theorem site (s : Site N) (σ : Subst s.Γ Δ) (path : Observed.Path s.A d n s.c)
    (p : WithHeap s.produce) (a : WithHeap (subst (heapSubst N) s.left σ))
    (b : WithHeap (subst (heapSubst N) s.right σ)) : WithHeap (subst (heapSubst N) s.equation σ) := by
  let u : Parameters.Call (ProducerTest.code s) Δ := ⟨σ, s.l, s.L.substS σ, s.F.substS σ, s.r.subst σ.lift⟩
  simp only [Site.left, Site.right, Site.equation, subst, Standard.statement, RTm.subst, csubst,
    subst_skip, subst_ren_wk_lift] at a b ⊢
  exact call u path (localPost p) (δ := s.ε₁) (δ' := s.ε₂) a b

end SSA.HeapObservationCongruence.Proofs
