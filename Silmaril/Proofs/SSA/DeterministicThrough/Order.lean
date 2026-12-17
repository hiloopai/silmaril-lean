module

public import Silmaril.SSA.DeterministicThrough.Clean.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms
import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms
import Silmaril.SSA.RunEffects.Reservation.Thms
import Silmaril.SSA.Refinement.NoFault.Rigidity.Thms

/-! Refinement and its converse for Neel Krishnaswami's §7.14 (T2, T7). -/

public section

universe u

namespace SSA.Pool.DeterministicThroughProofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable {c c' : Tree (thrSigF A F S).R X}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {K L : Finset A} {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q} {σ : Cfg A S W F X}

private theorem transfer (le : LeRet M sem D c c' p) (sub : D ⊆ K)
    (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (run : (sys M sem E).SReach (K, Cfg.one T t c p o, q) (L, σ, q)) (empty : σ.pool.dom = ∅) :
    ∃ B, (sys M sem E).SReach (K, Cfg.one T t c' p o, q) (B, σ, q) := by
  have frozen : (sys M sem E.noMv).SReach (K, Cfg.one T t c p o, q) (L, σ, q) := run
  obtain ⟨_, B, path⟩ := le.shows.ends E.noMv K q t T o sub st.noMv (stopOk_empty o) fit
    σ q ⟨empty, L, frozen.reach⟩
  exact ⟨B, noMv_sreach path⟩

include hw he hs in
private theorem through_lower (le : LeRet M sem D c c' p) (h : DetThru M sem D c' p)
    (sub : D ⊆ K) (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (run : (sys M sem E).SReach (K, Cfg.one T t c p o, q) (L, σ, q)) (empty : σ.pool.dom = ∅) :
    ShLeB387 M sem E K (K, Cfg.one T t c' p o, q) (L, σ, q) := by
  obtain ⟨B, path⟩ := transfer le sub st fit run empty
  have replay := h E K q t T o sub st (fits_one_iff.mp fit) B σ path empty
  have known := Known.reach hw path.reach (st.known (le.valid'.sup.mono sub))
  have more := ShLeB387.more hw he hs known (reach_names path.reach)
    (Finset.subset_union_left : B ⊆ B ∪ L)
  exact replay.trans (more.fewer Finset.subset_union_right)

include hw he hs in
/-- (T2) Replay alone is downward closed, even for a blocking lower thread. -/
theorem DetThru.of_le (le : LeRet M sem D c c' p) (h : DetThru M sem D c' p) :
    DetThru M sem D c p := by
  intro E _ K q t T o sub st fit L σ run empty
  exact (ShLeB387.of_poolLe (le.poolLeR_one E sub st (stopOk_empty o) fit).le).trans
    (through_lower hw he hs le h sub st fit run empty)

private theorem lower_completion (le : LeRet M sem D c c' p) (nb : NbR M sem (fun _ => ∅) D c p)
    (sub : D ⊆ K) (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (nd : ¬ (sys M sem E).Div (K, Cfg.one T t c' p o, q)) :
    ∃ L σ, (sys M sem E).SReach (K, Cfg.one T t c p o, q) (L, σ, q) ∧ σ.pool.dom = ∅ := by
  have lower : ¬ (sys M sem E.noMv).Div (K, Cfg.one T t c p o, q) := by
    intro div
    obtain ⟨_, _, path, div'⟩ := le.shows.divAt E.noMv K q t T o sub st.noMv (stopOk_empty o) fit
      q ⟨_, _, .refl _, div⟩
    exact nd (Sys.Div.of_sreach (noMv_sreach path) (noMv_div div'))
  obtain ⟨⟨L, σ, q'⟩, path, bot, rest⟩ := rest_of_not_div lower
  have run := noMv_sreach path.reach
  have same : q' = q := sreach_env run
  subst q'
  refine ⟨L, σ, run, ?_⟩
  by_contra live
  obtain ⟨v, step⟩ := Refinement.NoFault.avoids_dead_iff.mp (RunEffects.Reserved.NbR.iff_nb.mp nb)
    E.noMv K q t T o sub st.noMv (stopOk_empty o) fit _ path.reach live bot
  exact rest v step

/-- A clean autonomous return rules out autonomous divergence at the same start. -/
theorem DetThruDone.not_div_of_return (h : DetThruDone M sem D c p)
    (sub : D ⊆ K) (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    {z : X} {r : Part A W F}
    (run : (sys M sem E).SReach (K, Cfg.one T t c p o, q) (L, Cfg.oneRet T t z r o, q)) :
    ¬ (sys M sem E).Div (K, Cfg.one T t c p o, q) := by
  intro div
  have through := (h E.noMv K q t T o sub st.noMv fit).2 L z r run
  obtain ⟨_, path, _, tail⟩ := through.fin (fun _ => True) true
    ⟨fun _ _ _ => Or.inr fun _ => trivial, fun _ _ _ _ _ => trivial⟩
    ⟨_, .refl _, trivial, fun _ => div⟩
  exact not_div_oneRet (Sys.Div.of_sreach (noMv_sreach path) (noMv_div (tail rfl)))

include hw he hs in
/-- (T2) Conditional existence transfers down to a nonblocking lower thread. -/
theorem DetThruDone.of_le (le : LeRet M sem D c c' p) (nb : NbR M sem (fun _ => ∅) D c p)
    (h : DetThruDone M sem D c' p) : DetThruDone M sem D c p := by
  have thru := DetThru.of_le hw he hs le h.thru
  intro E _ K q t T o sub st fit
  refine ⟨?_, fun L z r run => thru E K q t T o sub st fit L _ run rfl⟩
  rintro ⟨σ, q', done⟩
  have fit' : Fits sem (Cfg.one T t c' p o) (E.part q) := fits_one_iff.mp fit
  obtain ⟨_, _, _, ret⟩ := (h E K q t T o sub st fit').1
    ⟨σ, q', le.shows.ends E K q t T o sub st (stopOk_empty o) fit σ q' done⟩
  obtain ⟨L, τ, run, empty⟩ := lower_completion le nb sub st fit
    (DetThruDone.not_div_of_return h sub st fit' ret)
  obtain ⟨_, upper⟩ := transfer le sub st fit run empty
  obtain ⟨z, r, rfl⟩ := h.clean sub st fit' upper empty
  exact ⟨L, z, r, run⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem quiet_div (h : (sys M sem E).Div (K, σ, q)) :
    (sys M sem (Env.quiet A W F X)).Div (K, σ, E.part q) := by
  obtain ⟨I, init, go⟩ := h
  refine ⟨fun v => ∃ q', I (v.1, v.2.1, q') ∧ E.part q' = v.2.2, ⟨q, init, rfl⟩, ?_⟩
  rintro ⟨B, τ, g⟩ ⟨q', ok, rfl⟩
  rcases go _ ok with bot | ⟨_, step, next⟩
  · exact .inl bot
  cases step with
  | mk fit move fresh => exact .inr ⟨_, .mk fit move fresh, q', next, rfl⟩

include hw he hs in
/-- (T7) Refinement reverses below a nonblocking upper thread with replay.
Exclude divergence only at fitting quiet starts. -/
theorem DetThru.reverse_of_quiet (le : LeRet M sem D c c' p) (h : DetThru M sem D c' p)
    (nb : NbR M sem (fun _ => ∅) D c' p)
    (nd : ∀ K g t T o, D ⊆ K → Start (Env.quiet A W F X) K T t p o g →
      Fits sem (Cfg.one T t c' p o) g →
      ¬ (sys M sem (Env.quiet A W F X)).Div (K, Cfg.one T t c' p o, g)) :
    LeRet M sem D c' c p := by
  refine ⟨le.valid', le.valid, showsLeS_iff.mpr ?_, ?_⟩
  · intro E _ K q t T o sub st _ fit'
    have quiet : Start (Env.quiet A W F X) K T t p o (E.part q) :=
      ⟨Env.quiet_named K, st.id, st.tbl, st.part, st.tok,
        supports_iff_supp.mpr (st.env.supp_part subset_rfl st.state)⟩
    have fit : Fits sem (Cfg.one T t c p o) (E.part q) := fits_one_iff.mp fit'
    obtain ⟨L, σ, run, empty⟩ := lower_completion le (le.stuck.trans nb) sub st fit
      (fun div => nd K _ t T o sub quiet fit' (quiet_div div))
    have upper := through_lower hw he hs le h sub st fit run empty
    exact (upper.of_reach run.reach).poolLe he hs (st.known (le.valid.sup.mono sub))
  · intro E _ K q t T o sub st ok fit q' dead
    exact (not_stuckAt_bot (nb E K q t T o sub st ok fit q' dead)).elim

include hw he hs in
/-- (T7) The revised predicate gives the same converse under quiet nondivergence. -/
theorem DetThruDone.reverse_of_quiet (le : LeRet M sem D c c' p) (h : DetThruDone M sem D c' p)
    (nb : NbR M sem (fun _ => ∅) D c' p)
    (nd : ∀ K g t T o, D ⊆ K → Start (Env.quiet A W F X) K T t p o g →
      Fits sem (Cfg.one T t c' p o) g →
      ¬ (sys M sem (Env.quiet A W F X)).Div (K, Cfg.one T t c' p o, g)) :
    LeRet M sem D c' c p :=
  DetThru.reverse_of_quiet hw he hs le h.thru nb nd

end SSA.Pool.DeterministicThroughProofs
