module

public import Silmaril.SSA.RunCong.Closed.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms

public section

namespace SSA.Pool.RunCong.Closed.Proofs

open Nom SepAlg
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {s D : Finset A} {w : W} {t : A}
  {c d : Tree (thrSigF A F S).R X} {p g : Part A W F} {τ : Tok A F}

open Refinement.SchedulerAdequacy

-- The first step already avoids the initial state support and adds it to
-- the next reservation. Starting with it known gives exactly the same index.
omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem first_step {σ σ' : Cfg A S W F X} {B K : Finset A}
    (fit : FitsAt sem σ g (w, τ)) (step : GStep M sem g D σ B K σ') :
    GStep M sem g (D ∪ supp w) σ B K σ' := by
  cases step with
  | mk fit' act fresh =>
    cases fit'.prod.func fit.prod
    have step' := GStep.mk (D := D ∪ supp w) fit act
      (Finset.disjoint_union_right.mpr ⟨fresh, fresh.mono_right Finset.subset_union_right⟩)
    simpa only [Prod.fst, Finset.union_assoc, Finset.union_left_comm, Finset.union_self] using step'

theorem initial (eqv : M.Equivariant) (w1 : NomSepAlg.W1 A W)
    (hv : ValidRuns M sem Q (fun _ => ∅) D c p)
    (fit : FitsAt sem (Cfg.closed t c p) g (w, τ)) (ids : τ.2.2.dom ⊆ D) (ht : t ∈ D)
    (hp : supp p ⊆ D ∪ supp w) (hg : supp g ⊆ D ∪ supp w) :
    RelRuns M sem Q t g D (St.init c.forget) w (Cfg.closed t c p) := by
  have big := of_validRuns hv Finset.subset_union_left
    (start_still hg (Finset.mem_union_left _ ht) hp) fit
  apply RelRuns.iff_related.mpr
  refine of_prefixes hv.sup ht ids fit ?_
  intro B K ρ path
  cases path with
  | refl =>
    refine ⟨?_, fun _ _ _ ho => nomatch ho⟩
    rintro ⟨i, a, k, hi, hf⟩
    have named : TreeNames D (Cfg.closed t c p) := TreeNames.one (T := Tbl.nil) (o := none) hv.sup
    exact (big.future (.refl _ _)).1.nofault
      ⟨i, a, k, hi, hf.more eqv w1 (named i a k hi) (supp w)⟩
  | step h tail =>
    have ok := (big.future (RunG.step (first_step fit h) tail)).1
    exact ⟨ok.nofault, ok.out⟩

theorem of_join (eqv : M.Equivariant) (w1 : NomSepAlg.W1 A W) {h f : W}
    (hv : ValidRuns M sem Q (fun _ => ∅) D c (h, emp)) (hj : Join h f w) (ht : t ∈ D) :
    RelRuns M sem Q t (f, emp) D (St.init c.forget) w (Cfg.closed t c (h, emp)) := by
  refine initial eqv w1 hv (fitsAt_closed ⟨hj, join_emp _⟩) (Finset.empty_subset _) ht ?_ ?_
  · rw [supp_prod, supp_emp, Finset.union_empty, w1 _ _ _ hj]
    exact Finset.subset_union_left.trans Finset.subset_union_right
  · rw [supp_prod, supp_emp, Finset.union_empty, w1 _ _ _ hj]
    exact Finset.subset_union_right.trans Finset.subset_union_right

end SSA.Pool.RunCong.Closed.Proofs
