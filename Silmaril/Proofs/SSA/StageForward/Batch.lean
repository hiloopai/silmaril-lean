module

public import Silmaril.SSA.StageForward.Transfer.Thms
import Silmaril.SSA.StageValid.Entry.Thms
import Silmaril.SSA.StageLink.Batches.Thms
import Silmaril.SSA.StageBatch.Thms
import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Thms
import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms

/-! The F0 alternative and positive public batches.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-forward.md`. -/

public section

universe u

namespace SSA.Pool.StageForward

open Nom SepAlg
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {tk : Option Fml}
  {E : Env 𝔸 W Fml Y} {q : E.Q}

open SSA.Ve2a996fe.SC.Pool (LzSt)
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool.Env (lazyOf)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸}
  {τ : A → X} {own : W → Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

open SSA.Ve2a996fe.SC.Pool (PreStart)
open SSA.SC.Pool.Env (liberal)

variable {o : LibSt 𝔸 S W Fml Y E.Q}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}

namespace Proofs

open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)

/-- Batch both bodies without changing the result map or either invariant. -/
theorem unif_rounds (h : UnifHypR M sem J J' sd c b τ) (n : ℕ) :
    UnifHypR M sem J J' sd (Tree.rounds c n) (Tree.rounds b n) τ :=
  { h with
    hcs := funSupports_rounds h.hcs n
    hcs' := funSupports_rounds h.hcs' n
    hc := fun _ _ _ => ValidRuns.rounds h.hW h.hM h.hE h.hI h.hsem h.hJ h.hcs h.hc n
    hc' := fun _ _ _ => ValidRuns.rounds h.hW h.hM h.hE h.hI h.hsem h.hJ' h.hcs' h.hc' n }

omit [Nominal 𝔸 A] [MulAction (FinPerm 𝔸) E.Q] in
private theorem merge_start (ht : t ∈ D) (n : ℕ)
    (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q)) :
    BRel sem E (Tree.go c) (D, Cfg.one T t (Tree.rounds c n a) p tk, (cfg0 S Y, E.part q, q))
      (D, Cfg.one T t (Tree.dagger c a) p tk, q) := by
  let σ := Cfg.one T t (Tree.dagger c a) p tk
  have sp : Split σ σ (cfg0 S Y) := by
    refine ⟨rfl, rfl, Mix.empty_right _, Mix.empty_right _, ?_, fun _ _ => rfl,
      Mix.empty_right _, join_emp _⟩
    intro i hi
    change i ∈ (∅ : Finset 𝔸) ∪ ∅ at hi
    simp at hi
  exact BRel.of_cont (prel_singleD16 T t p tk (Tree.rounds_go c n a).symm)
    (.mk sp (bigJoin_cfg0 _) fit subset_rfl (Finset.empty_subset _)) (Cfg.one_idsD16 T ht _ _ _)

/-- Every sufficiently long batch admitting a guarded simulation works. -/
theorem active_batches
    (h : UnifHypR M sem J J' sd c b τ) (hle : Compare M sem J sd c b τ)
    (sdG : sd ⊆ G) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D) (named : E.Named D) :
    let H := liberal M sem E (fun _ => False)
    let g := H.part o
    PreStart M sem E G (StageLink.Rs G J c τ) (fun _ => False) D (Cfg.one T t (b (τ a)) p tk) g o D →
    Fits sem (Cfg.one T t (c a) p tk) g →
    Infs M sem H D (Cfg.one T t (Tree.dagger c a) p tk) o →
    Active M sem H t (D, Cfg.one T t (Tree.dagger c a) p tk, o) →
    ∃ k, 0 < k ∧ ∀ n, k ≤ n → Launch M sem E own G J c τ D T t a p tk o n →
      PublicBatch M sem E G J J' c b τ D T t a p tk o n := by
  intro H g pre fit hi live
  have sdD := sdG.trans pre.seen.2.1
  have hs := pre.known.start
  have hn : H.Named D := SSA.SC.Pool.Env.Named.liberal
    h.hW h.hM h.hE h.hI h.hsem named (fun _ _ _ h => h)
  have st : Start H D T t p tk o := ⟨hn, hs.id, hs.tbl, hs.part, hs.tok, pre.seen.2.2.1⟩
  have ret : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
    Tree.supports_ret_iff.mpr ha
  obtain ⟨w, fw⟩ := fit
  have fits : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) g := ⟨w, fitsAt_one_cast fw⟩
  have hv := (h.valid_dagger sdD ret mem).valid h.hW subset_rfl st (stopOk_empty tk) fits
  obtain ⟨k, pos, all⟩ := StageBatch.eventually_inf h.hW hs.id hv.sound hi
  refine ⟨k, pos, ?_⟩
  intro n ge launch
  have positive := lt_of_lt_of_le pos ge
  have ent := StageValid.entries (unif_rounds h n) sdD ha mem named (fun _ _ _ h => h) hs
    ⟨w, fitsAt_one_cast fw⟩
  have rv := ent.real
  rw [Tree.go_rounds c positive] at rv
  obtain ⟨R, resp, src⟩ := launch
  have inf := gated_inf h.hW h.hM resp (fun K _ _ sub h => ⟨K, sub, h⟩) hs.id rfl
    ⟨_, _, _, _, src⟩ (merge_start hs.id n fits) hv rv ent.mapped.sound live (all n ge)
  let L := lazyOf M sem E G (StageLink.Rs G J c τ) (fun _ => False)
  let x := LzSt.start S Y g o D
  let gate := L.gate (fun _ => False)
  have start : Start gate D T t p tk (.inl x, false) :=
    ⟨hs.env.gate (fun _ _ _ h => h), hs.id, hs.tbl, hs.part, hs.tok, Env.gate_supports hs.state false⟩
  exact ⟨ent.publicRound, (LeRet.rounds_unif_runs h hle n sdD ret mem).shows.infs
    gate D _ t T tk subset_rfl start (stopOk_empty tk) ent.mapped.sound.here.fits inf⟩

/-- F0 gives the public liberal loop directly. Only the active case needs
arbitrarily large widths with a guarded simulation. -/
theorem alternative
    (h : UnifHypR M sem J J' sd c b τ) (hle : Compare M sem J sd c b τ)
    (sdG : sd ⊆ G) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D) (named : E.Named D) :
    let H := liberal M sem E (fun _ => False)
    let g := H.part o
    PreStart M sem E G (StageLink.Rs G J c τ) (fun _ => False) D (Cfg.one T t (b (τ a)) p tk) g o D →
    Fits sem (Cfg.one T t (c a) p tk) g →
    Infs M sem H D (Cfg.one T t (Tree.dagger c a) p tk) o →
    (Active M sem H t (D, Cfg.one T t (Tree.dagger c a) p tk, o) →
      ∀ k, 0 < k → ∃ n, k ≤ n ∧ Launch M sem E own G J c τ D T t a p tk o n) →
    Infs M sem H D (Cfg.one T t (Tree.dagger b (τ a)) p tk) o ∨
      ∃ n, 0 < n ∧ PublicBatch M sem E G J J' c b τ D T t a p tk o n := by
  intro H g pre fit hi launches
  by_cases live : Active M sem H t (D, Cfg.one T t (Tree.dagger c a) p tk, o)
  · obtain ⟨k, pos, all⟩ := active_batches (own := own) h hle sdG ha mem named pre fit hi live
    obtain ⟨n, ge, launch⟩ := launches live k pos
    exact .inr ⟨n, lt_of_lt_of_le pos ge, all n ge launch⟩
  unfold Active at live
  obtain ⟨v, bad⟩ := not_forall.mp live
  obtain ⟨path, bad⟩ := not_imp.mp bad
  obtain ⟨tail, left⟩ := not_imp.mp bad
  have sdD := sdG.trans pre.seen.2.1
  have hs := pre.known.start
  have hn : H.Named D := SSA.SC.Pool.Env.Named.liberal
    h.hW h.hM h.hE h.hI h.hsem named (fun _ _ _ h => h)
  have st : Start H D T t p tk o := ⟨hn, hs.id, hs.tbl, hs.part, hs.tok, pre.seen.2.2.1⟩
  have ret : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
    Tree.supports_ret_iff.mpr ha
  obtain ⟨w, fw⟩ := fit
  have fits : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) g := ⟨w, fitsAt_one_cast fw⟩
  exact .inl (SSA.SC.Pool.LeRet.unif_infs_of_left h hle sdD ret mem subset_rfl st fits path left tail)

end Proofs

end SSA.Pool.StageForward
