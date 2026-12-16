module

public import Silmaril.Proofs.SSA.Refinement.RunBind.Invariant

/-! The only return that can enable a continuation in a run-valid
unit is the principal's. Neel Krishnaswami's `resume_norm` transfers
its part and run token while leaving the other threads in place. -/

public section

namespace SSA.Refinement.RunBind.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F Y} [MulAction (FinPerm A) E.Q]
  {d : X → Tree (thrSigF A F S).R Y}
  {K : Finset A} {q : E.Q} {σ : Cfg A S W F Y} {τ : Cfg A S W F X} {t : A}
  {Mid : Finset A → Set (X × Part A W F)} {Post : Finset A → Set (Y × Part A W F)}
  {Sp : Finset A → Set (Part A W F)}

/-- A synthetic return and outbox removal add no names to the
reservation of a known fitting pool. -/
private theorem whole_known (hn : Known E K σ q) {z : Part A W F}
    (fit : FitsAt sem σ (E.part q) z) : supp z.1 ⊆ K := by
  have hg := supports_iff_supp.mpr (hn.env.supp_part (Finset.Subset.refl _) hn.state)
  have hz := Cfg.supports_prod hn.pool hg fit.prod
  exact supp_subset fun π hπ => congrArg Prod.fst (hz π hπ)

theorem side_known (hn : Known E K σ q) (ht : t ∈ K) {g : Part A W F}
    (prod : BigJoin ((((σ.dropThr t).dropTok t).withTbl Tbl.nil).part (E.part q))
      (((σ.dropThr t).dropTok t).withTbl Tbl.nil).slots g) :
    Supports (↑K : Set A) (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g, q) := by
  have hp := Cfg.supports_withTbl (Cfg.supports_dropTok (Cfg.supports_dropThr hn.pool ht) ht)
    Tbl.supports_nil
  have hg := supports_iff_supp.mpr (hn.env.supp_part (Finset.Subset.refl _) hn.state)
  exact supports_pair hp (supports_pair (Cfg.supports_prod hp hg prod) hn.state)

private theorem at_return (hn : Known E K σ q) (fit : Fits sem σ (E.part q))
    (h : Future M sem E Post Sp t (K, σ, q)) {s : A} {y : Y} {p : Part A W F}
    (hr : σ.pool.val s = some (Tree.ret y, p)) : s = t ∧ (y, p) ∈ Post K := by
  obtain ⟨z, hz⟩ := fit
  have ret : (sys M sem E).step (K, σ, q)
      (K ∪ ∅ ∪ supp z.1, (σ.dropThr s).putOut s y p, q) :=
    .mk hz (.ret hr) (Finset.disjoint_empty_left _)
  rw [Finset.union_empty, Finset.union_eq_left.mpr (whole_known hn hz)] at ret
  exact (h _ (.step ret)).out s y p (by simp [Cfg.putOut])

/-- Normalize a state without taking a step of the composite. -/
theorem normalize (hw : NomSepAlg.W1 A W) (hn : Known E K σ q)
    (named : (E.beside M sem (fun _ => True)).Named K)
    (fit : Fits sem σ (E.part q)) (tok : t ∈ σ.pool.dom → StopOk sem Sp (σ.tok.val t))
    (next : ∀ x p, supp x ⊆ K → supp p ⊆ K → (x, p) ∈ Mid K →
      ValidRuns M sem Post Sp K (d x) p)
    (h : Invariant M sem E d Mid Post Sp t K σ q τ) :
    ∃ τ', Invariant M sem E d Mid Post Sp t K σ q τ' ∧ NoReturn τ' := by
  by_cases nr : NoReturn τ
  · exact ⟨τ, h, nr⟩
  simp only [NoReturn, not_forall, not_not] at nr
  obtain ⟨s, x, p, hr⟩ := nr
  obtain ⟨l, r, g, rel, sp, prod, names, old, k⟩ := h
  obtain ⟨z, hz⟩ := fit
  have fτ : Fits sem τ g := ⟨z, rel.fitsAt_iff.mp (sp.fitsAt_left prod hz)⟩
  obtain ⟨eq, mid⟩ := at_return names fτ old hr
  subst s
  obtain ⟨u, hl, hu⟩ := rel.thr hr
  rw [show u = Tree.bind (Tree.ret x) d from hu, Tree.ret_bind] at hl
  have hlive := FMap.mem_dom_of_eq_some hl
  rcases k with ⟨ep, eo⟩ | ⟨gone, _⟩
  swap
  · exact (gone hlive).elim
  have noOut : σ.out.dom = ∅ := by
    ext a
    simp [sp.out.mem_dom, empty_out rel, eo]
  -- Return and resume in the first projection.
  obtain ⟨g', ret, take, rel', sp', prod'⟩ := resume_norm (M := M) K rel sp prod hz hr
  simp only [Finset.union_empty, Finset.union_eq_left.mpr (whole_known hn hz)] at ret take
  let τ' := (τ.dropThr t).dropTok t
  let r' := (r.setThr t (d x) p).putTok t (τ.tok.val t)
  have path : (sys M sem (E.resume M sem d (fun _ => True))).Reach
      (K, τ, (r, g, q)) (K, τ', (r', g', q)) :=
    reach_resume_iff.mpr ((Sys.Reach.step (Or.inl ret)).trans (.step (Or.inr take)))
  have noRet : NoReturn τ' := by
    intro s y b hy
    have ne : s ≠ t := (Finset.mem_erase.mp (FMap.mem_dom_of_eq_some hy)).1
    have hr' : τ.pool.val s = some (Tree.ret y, b) := by
      simpa [τ', Cfg.dropTok, Cfg.dropThr, ne] using hy
    exact ne (at_return names fτ old hr').1
  refine ⟨τ', ⟨_, r', g', rel', sp', prod', Known.reach hw path names, old.after path,
    Or.inr ⟨Finset.notMem_erase _ _, ?_⟩⟩, noRet⟩
  -- Put all old children on the other side of the new principal.
  have hc := sp.pool.left hl
  have j := Split.start hc (by simp [noOut])
  obtain ⟨g₂, prod₂⟩ := j.side_exists hz.prod
  obtain ⟨ht, hs, hp⟩ := Cfg.supports_thr names.pool hr
  have cont := next x p (supp_subset (Tree.supports_of_ret hs)) hp mid
  let n := ((σ.dropThr t).dropTok t).withTbl Tbl.nil
  have start : Start (E.beside M sem (fun _ => True)) K σ.toTbl t p (σ.tok.val t) (n, g₂, q) :=
    ⟨named, ht, Cfg.supports_tbl hn.pool, hp, fun _ e => (Cfg.supports_tok hn.pool e).2,
      side_known hn ht prod₂⟩
  refine ⟨_, n, g₂, j, prod₂, ?_, noOut, ?_⟩
  · change insert t r.pool.dom = {t}
    rw [ep]
    rfl
  · rintro ⟨D, ρ, state⟩ reach
    exact cont.runs _ K _ t _ _ (Finset.Subset.refl _) start (tok (sp.pool.dom_left hlive))
      ⟨z, j.fitsAt_left prod₂ hz⟩ D ρ state reach

end SSA.Refinement.RunBind.Proofs
