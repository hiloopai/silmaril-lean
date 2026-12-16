module

public import Silmaril.Proofs.SSA.RAVPool.Initial
public import Silmaril.Proofs.SSA.RAVPool.Simulation

public section

namespace SSA.RAV.OpenPool.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F] [Nominal A X]
  {M : Machine A S W}
  {H : Over M U} {sem : F → Set (Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {c d : Tree (thrSigF A F S).R X} {p : Part A U F} {D : Finset A} {V : RA.View A}

theorem refine_iff (hm : ∀ K L, K ⊆ L → Sp K ⊆ Sp L)
    (hc : H.Cur V p.1) (hv : supp (𝔸 := A) V ⊆ D) (hp : supp (𝔸 := A) p.1 ⊆ D) :
    Refines H sem Sp D V c d p ↔ LeSRev M sem Sp D c d (H.eraseP p) := by
  have safe (k : Tree (thrSigF A F S).R X) :=
    H.rSafeD_iff (sem := sem) (Q := fun _ => Set.univ) (c := k) (fun _ _ _ => Set.Subset.rfl) hm hc hv hp
  constructor
  · intro hr
    have hs := (safe c).mp hr.safe
    have ht := (safe d).mp hr.safe'
    have all (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] {K q t T o}
        (hd : D ⊆ K) (hk : Start E K T t (H.eraseP p) o q) (ho : StopOk sem Sp o)
        (hf : Fits sem (Cfg.one T t c (H.eraseP p) o) (E.part q)) (a : Report S E)
        (h : scShows M sem E (K, Cfg.one T t c (H.eraseP p) o, q) a) :
        scShows M sem E (K, Cfg.one T t d (H.eraseP p) o, q) a := by
      have hkn := hk.known (hs.unfold.sup.mono (Finset.coe_subset.mpr hd))
      have hcur : Current H K (footprint (Cfg.one T t c (H.eraseP p) o) (E.part q) (.thr t))
          (p.1, V) :=
        ⟨by simp [footprint, Cfg.part, Cfg.one, Over.eraseP], hc, hp.trans hd, hv.trans hd⟩
      obtain ⟨r, ha, he⟩ := extend hkn hcur
      have h1 := calibratedOne hs hd hk ho hf ha
      have h2 := calibratedOne ht hd hk ho hf ha
      exact (compare h2 a).mp (hr.compare E _ _ _ _ _ r hd hk ho hf ha he a ((compare h1 a).mpr h))
    exact ⟨hs, ht,
      fun E _ _ _ _ _ _ hd hk ho hf y q => all E hd hk ho hf (.ends y q),
      fun E _ _ _ _ _ _ hd hk ho hf q => all E hd hk ho hf (.covers q),
      fun E _ _ _ _ _ _ hd hk ho hf q => all E hd hk ho hf (.divAt q),
      fun E _ _ _ _ _ _ hd hk ho hf => all E hd hk ho hf .infs⟩
  · intro hs
    refine ⟨(safe c).mpr hs.safe, (safe d).mpr hs.safe', ?_⟩
    intro E _ K q t T o r hd hk ho hf ha _ a h
    have h1 := (compare (calibratedOne hs.safe hd hk ho hf ha) a).mp h
    apply (compare (calibratedOne hs.safe' hd hk ho hf ha) a).mpr
    cases a with
    | ends y q' => exact hs.shows.ends E K q t T o hd hk ho hf y q' h1
    | covers q' => exact hs.shows.covers E K q t T o hd hk ho hf q' h1
    | divAt q' => exact hs.shows.divAt E K q t T o hd hk ho hf q' h1
    | infs => exact hs.shows.infs E K q t T o hd hk ho hf h1

end SSA.RAV.OpenPool.Proofs
