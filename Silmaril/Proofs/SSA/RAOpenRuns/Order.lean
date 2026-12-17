module

public import Silmaril.SSA.RAOpenRuns.Order.Defs

/-! Exact comparison with Neel Krishnaswami’s SC order on runs. -/

public section

namespace SSA.RAOpenRuns.Proofs

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {R : Over M Mem} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {C : Plan S E} {u : State S E Mem} {x : Base S E}

theorem external_compatible : Compatible M E (external S E) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro

theorem reach_iff (hc : Compatible M E C) (hr : Ready R sem E u) :
    (∃ h, (system R sem E C).Reach u (x, h)) ↔ (sys M sem E).Reach u.1 x := by
  constructor
  · rintro ⟨_, run⟩
    obtain ⟨_, hs, rfl⟩ := (project R C).reach rfl run
    exact hs
  · intro hs
    obtain ⟨⟨_, h⟩, run, rfl, _⟩ := (replay R hc).reach ⟨rfl, hr⟩ hs
    exact ⟨h, run⟩

theorem div_iff (hc : Compatible M E C) (hr : Ready R sem E u) :
    (system R sem E C).Div u ↔ (sys M sem E).Div u.1 :=
  ⟨(project R C).div rfl, (replay R hc).div ⟨rfl, hr⟩⟩

theorem shows_iff (hc : Compatible M E C) (hr : Ready R sem E u) (o : Observation S E) :
    shows R sem E C u o ↔ showsSC M sem E u.1 o := by
  cases o with
  | ends σ q => simp only [shows, showsSC, Ends, reach_iff hc hr]
  | covers q => simp only [shows, showsSC, Covers, reach_iff hc hr]
  | infs => exact ⟨(project R C).inf rfl, (replay R hc).inf ⟨rfl, hr⟩⟩
  | divAt q =>
    constructor
    · rintro ⟨D, σ, h, run, hd⟩
      exact ⟨D, σ, (reach_iff hc hr).mp ⟨h, run⟩, (div_iff hc (ready_reach hc hr run)).mp hd⟩
    · rintro ⟨D, σ, hs, hd⟩
      obtain ⟨h, run⟩ := (reach_iff hc hr).mpr hs
      exact ⟨D, σ, h, run, (div_iff hc (ready_reach hc hr run)).mpr hd⟩
  | stuck q =>
    constructor
    · rintro ⟨D, σ, h, run, ne, hd⟩
      exact ⟨D, σ, (reach_iff hc hr).mp ⟨h, run⟩, ne, (dead_iff hc (ready_reach hc hr run)).mp hd⟩
    · rintro ⟨D, σ, hs, ne, hd⟩
      obtain ⟨h, run⟩ := (reach_iff hc hr).mpr hs
      exact ⟨D, σ, h, run, ne, (dead_iff hc (ready_reach hc hr run)).mpr hd⟩

variable {s D : Finset A} {σ σ' : Cfg A S W F X} {q : E.Q} {h h' : History A Mem}

theorem poolLe_iff (hc : Compatible M E C) (hr : Ready R sem E ((D, σ, q), h))
    (hr' : Ready R sem E ((D, σ', q), h')) :
    PoolLe R sem E C ((D, σ, q), h) ((D, σ', q), h') ↔ Pool.PoolLeR M sem E D σ σ' q := by
  simp only [RAOpenRuns.PoolLe, shows_iff hc hr, shows_iff hc hr']
  constructor
  · intro le
    exact ⟨⟨fun τ u => le (.ends τ u), fun u => le (.covers u), fun u => le (.divAt u), le .infs⟩,
      fun u => le (.stuck u)⟩
  · intro le o
    cases o with
    | ends τ u => exact le.le.ends τ u
    | covers u => exact le.le.covers u
    | divAt u => exact le.le.divAt u
    | infs => exact le.le.infs
    | stuck u => exact le.stuck u

variable {Sp : Finset A → Set (Part A W F)} {Post : Finset A → Set (X × Part A W F)}
  {T : Tbl A W F} {t : A} {p : Part A W F} {o : Option F} {c c' : Tree (thrSigF A F S).R X}

theorem start (hv : ValidRuns M sem Post Sp s c p) (hd : s ⊆ D) (hk : Start E D T t p o q)
    (hs : StopOk sem Sp o) (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hu : Current R D (Cfg.one T t c p o) (E.part q) h) :
    Ready R sem E ((D, Cfg.one T t c p o, q), h) :=
  ⟨hk.known (hv.mono hd).sup, (hv.valid R.sc_w1 hd hk hs hf).sound, hu⟩

theorem leR_iff (R : Over M Mem) : LeR R sem Sp s c c' p ↔ Pool.LeR M sem Sp s c c' p := by
  constructor
  · intro h
    have sc (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] (D : Finset A) (q : E.Q)
        (t : A) (T : Tbl A W F) (o : Option F) (hd : s ⊆ D) (hk : Start E D T t p o q)
        (hs : StopOk sem Sp o) (hf : Fits sem (Cfg.one T t c p o) (E.part q)) :
        Pool.PoolLeR M sem E D (Cfg.one T t c p o) (Cfg.one T t c' p o) q := by
      obtain ⟨z, hz⟩ := hf
      have hz' := (fitsAt_one_iff (c' := c')).mp hz
      have hn := (hk.known (h.valid.mono hd).sup).supp_whole hz
      have cur := initial R hz.prod hn
      have cur' := initial R hz'.prod hn
      exact (poolLe_iff external_compatible (start h.valid hd hk hs ⟨z, hz⟩ cur)
        (start h.valid' hd hk hs ⟨z, hz'⟩ cur')).mp
          (h.compare E _ external_compatible D q t T o hd hk hs ⟨z, hz⟩ _ _ cur cur')
    exact ⟨h.valid, h.valid', showsLeS_iff.mpr (fun E _ D q t T o hd hk hs hf =>
      (sc E D q t T o hd hk hs hf).le), fun E _ D q t T o hd hk hs hf =>
        (sc E D q t T o hd hk hs hf).stuck⟩
  · intro le
    refine ⟨le.valid, le.valid', ?_⟩
    intro E _ C hc D q t T o hd hk hs hf h h' hu hu'
    exact (poolLe_iff hc (start le.valid hd hk hs hf hu)
      (start le.valid' hd hk hs (fits_one_iff.mp hf) hu')).mpr (le.poolLeR_one E hd hk hs hf)

end SSA.RAOpenRuns.Proofs
