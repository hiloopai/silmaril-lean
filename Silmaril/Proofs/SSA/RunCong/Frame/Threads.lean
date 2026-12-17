module

public import Silmaril.Proofs.SSA.RunCong.Frame.Pools

/-! The common initial observer state follows Neel Krishnaswami's
`ValidRuns.frame` in `lean/SSA/SC/Thread/PoolValidFrame.lean`. -/

public section
namespace SSA.RunCong.Frame.Proofs
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {D : Finset A}
  {c c' : Tree (thrSigF A F S).R X} {p f pf : Part A W F}

private theorem one (hW : NomSepAlg.W1 A W)
    (hsem : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    (h : LeRet M sem D c c' p) (j : Join p f pf)
    (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] {B : Finset A} {q : E.Q}
    {t : A} {T : Tbl A W F} {o : Option F}
    (sub : D ⊆ B) (start : Pool.Start E B T t pf o q) (stop : StopOk sem (fun _ => ∅) o)
    (fits : Fits sem (Cfg.one T t c pf o) (E.part q)) :
    PoolLeR M sem E B (Cfg.one T t c pf o) (Cfg.one T t c' pf o) q := by
  obtain ⟨z, hz⟩ := fits
  obtain ⟨gf, jf⟩ := hz.join_of_thr (FMap.val_single_self _ _) j
  have hw := part_W1 (Fml := F) hW
  have names := start.part
  rw [hw _ _ _ j, Finset.union_subset_iff] at names
  have hg : supp gf ⊆ B := by
    rw [hw _ _ _ jf]
    exact Finset.union_subset (start.env.supp_part (Finset.Subset.refl _) start.state) names.2
  have init : Pool.Start (E.framed sem t f) B T t p o (q, some gf) :=
    ⟨start.env.framed hW hsem start.id names.2, start.id, start.tbl, names.1, start.tok,
      supports_pair start.state fun π hπ => congrArg some (supports_iff_supp.2 hg π hπ)⟩
  have fit : Fits sem (Cfg.one T t c p o) ((E.framed sem t f).part (q, some gf)) := by
    rw [← Cfg.one_setThr T t c p pf o] at hz
    exact ⟨z, (fitsAt_thr_iff (FMap.val_single_self _ _) j jf).1 hz⟩
  have relate (a : Tree (thrSigF A F S).R X)
      (v : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D a p) :
      Rel M sem E t f (B, Cfg.one T t a pf o, q) (B, Cfg.one T t a p o, (q, some gf)) := by
    have ok := v.valid hW sub init stop (fits_one_iff.1 fit)
    refine FrRelOf.one ?_ j jf
    exact fun u r => ⟨(ok u r).1, fun κ b ht => (ok u r).2.stop κ b ht⟩
  exact transport (relate c h.valid) (relate c' h.valid') (h.poolLeR_one _ sub init stop fit)

theorem frame_runs (hW : NomSepAlg.W1 A W)
    (hsem : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    (h : LeRet M sem D c c' p) (j : Join p f pf) : LeRet M sem D c c' pf := by
  refine ⟨(h.valid.frame hW hsem j).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl),
    (h.valid'.frame hW hsem j).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl), ?_, ?_⟩
  · exact showsLeS_iff.2 fun E _ _ _ _ _ _ sub init stop fit => (one hW hsem h j E sub init stop fit).le
  · exact fun E _ _ _ _ _ _ sub init stop fit => (one hW hsem h j E sub init stop fit).stuck

end SSA.RunCong.Frame.Proofs
