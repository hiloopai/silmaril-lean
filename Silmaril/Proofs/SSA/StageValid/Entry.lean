module

public import Silmaril.SSA.StageValid.Defs
import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Finite.Thms
import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreStart.Thms

/-! Specializing Neel Krishnaswami's round validity at the actual observers.
See `docs/ssa/ssa-v2/comparisons/stage-valid.md`. -/

public section

universe u

namespace SSA.Pool.StageValid

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {G sd D sn : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {R : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {a : A} {T : Tbl 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {p : Part 𝔸 W Fml}
  {o : LibSt 𝔸 S W Fml Y E.Q}

namespace Proofs

theorem entries (H : UnifHypR M sem J J' sd c c' τ) (sdD : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (named : E.Named D) (mark : ∀ π : FinPerm 𝔸, (∀ b ∈ D, π b = b) → ∀ q, F q → F (π • q)) :
    let g := (SSA.SC.Pool.Env.liberal M sem E F).part o
    Start (Env.lazyOf M sem E G R F) D T t p tk (.inl (LzSt.start S Y g o sn)) →
    Fits sem (Cfg.one T t (c a) p tk) g → Entries M sem E G R F J J' c c' τ D T t a p tk o sn := by
  intro g st fit
  let L := SSA.SC.Pool.Env.liberal M sem E F
  let real := SSA.Vc314fd3e.SC.Pool.Env.goOn M sem E F (Tree.go c)
  let x := LzSt.start S Y g o sn
  obtain ⟨rest, prod, state, _⟩ := LzSt.supports_iff.mp (supports_lzOf st.state)
  have lib : L.Named D := SSA.SC.Pool.Env.Named.liberal H.hW H.hM H.hE H.hI H.hsem named mark
  have resume : real.Named D := Env.Named.resume H.hW H.hM H.hE H.hI H.hsem H.hcs.resume sdD lib
    (fun π hπ q h => mark π hπ q.env h)
  have re : Start real D T t p tk (x.pool, g, o) :=
    ⟨resume, st.id, st.tbl, st.part, st.tok,
      fun π hπ => Prod.ext (rest π hπ) (Prod.ext (prod π hπ) (state π hπ))⟩
  have lo : Start L D T t p tk o := ⟨lib, st.id, st.tbl, st.part, st.tok, state⟩
  have hs : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
    Tree.supports_ret_iff.mpr ha
  have ht : Supports (↑D : Set 𝔸) (Tree.ret (τ a) : Tree (thrSigF 𝔸 Fml S).R A') :=
    Tree.supports_ret_iff.mpr fun π hπ =>
      (H.hτs π (fun i hi => hπ i (sdD hi)) a).trans (congrArg τ (ha π hπ))
  have orig := H.hc D a p sdD hs mem
  have pub := H.hc' D (τ a) p sdD ht (H.hτJ D a p mem)
  have stop := stopOk_empty (sem := sem) tk
  obtain ⟨w, hw⟩ := fit
  have shown : (Env.lazyOf M sem E G R F).part (.inl x) = g := LzSt.shown_start _ _ _
  have fits (r : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) :
      Fits sem (Cfg.one T t r p tk) ((Env.lazyOf M sem E G R F).part (.inl x)) := by
    rw [shown]
    exact ⟨w, fitsAt_one_cast hw⟩
  exact ⟨orig.valid H.hW subset_rfl re stop ⟨w, hw⟩,
    (H.valid_rmap sdD orig).valid H.hW subset_rfl st stop (fits _),
    pub.valid H.hW subset_rfl st stop (fits _),
    (H.valid_dagger sdD hs mem).valid H.hW subset_rfl lo stop ⟨w, fitsAt_one_cast hw⟩⟩

end Proofs
end SSA.Pool.StageValid
