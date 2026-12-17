module

public import Silmaril.SSA.DeterministicThrough.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.EffRConv.Thms
import Silmaril.SSA.DeterministicDoneBind.Thms
import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffRBind.Thms

/-! Neel Krishnaswami's §7.14 (T6) and §7.13 (C) for inductive determinacy. -/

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

variable (hi : M.NoInvent) (hm : ∀ a, M.PersAct a) (h0 : ∀ a w, M.step a w ≠ some ∅)
  {c d : Tree (thrSigF A F S).R X}

include hw he hs hi hm h0

private theorem descend {K : Finset A} {v : Tree (thrSigF A F S).R X} (sub : D ⊆ K)
    (hc : Supports (↑D : Set A) c) (det : V4b3f8f5b.SC.Pool.DetR M sem D c p)
    (le : LeRet M sem K c v p) (top : DetThruDone M sem K v p) : DetThruDone M sem D c p := by
  have nb := V4b3f8f5b.SC.Pool.DetR.nbR hw hm he hi hs h0 hc det
  have lower := DetThruDone.of_le hw he hs le (nb.mono sub) top
  rw [← Finset.union_eq_right.mpr sub] at lower
  exact DetThruDone.forget hw he hs hc lower

/-- (T6) Inductive determinacy gives conditional clean return and replay.
Only the code must be supported by the minimum reservation. -/
theorem DetThruDone.of_detR (hc : Supports (↑D : Set A) c) (det : V4b3f8f5b.SC.Pool.DetR M sem D c p) :
    DetThruDone M sem D c p := by
  induction det with
  | thr b dk hb one le =>
    have acts := Machine.Acts.mono (fun a _ => hm a) (Machine.acts_true b)
    exact descend hw he hs hi hm h0 dk hc (.thr b dk hb one le) le
      (DetThruDone.thrF hw he hs hi acts h0 hb one)
  | seq v k Mid dk hk sub valid dv dnext le ihv ihn =>
    have top := DetThruDone.seq hw hm he hi hs valid (ihv valid.sup)
      (fun H z r kh hz hr post => ihn H z r kh (Tree.supports_ret_iff.mpr hz) hr
        ⟨H, subset_rfl, post⟩ (hk.apply_of (sub.trans kh) hz)) le.valid'
    exact descend hw he hs hi hm h0 dk hc (.seq v k Mid dk hk sub valid dv dnext le) le top
  | loop b J a dk grows hb sub valid dbody ha entry le ih =>
    have top := DetThruDone.dagger hw hm he hi hs hb valid
      (fun H z r sh hz post => ih H z r sh hz post (valid H z r sh hz post).sup) sub ha entry
    exact descend hw he hs hi hm h0 dk hc (.loop b J a dk grows hb sub valid dbody ha entry le) le top

/-- (T6) Every autonomous completion of a supported inductively deterministic
thread replays all the observations, even with the endpoint left unspecified. -/
theorem DetThru.of_detR (hc : Supports (↑D : Set A) c) (det : V4b3f8f5b.SC.Pool.DetR M sem D c p) :
    DetThru M sem D c p :=
  (DetThruDone.of_detR hw he hs hi hm h0 hc det).thru

/-- (T6–T7) Reverse a refinement below inductive determinacy. It suffices
to exclude divergence at fitting quiet starts of the upper thread. -/
theorem reverse_of_inductive (le : LeRet M sem D c d p) (det : V4b3f8f5b.SC.Pool.DetR M sem D d p)
    (nd : ∀ K g t T o, D ⊆ K → Start (Env.quiet A W F X) K T t p o g →
      Fits sem (Cfg.one T t d p o) g →
      ¬ (sys M sem (Env.quiet A W F X)).Div (K, Cfg.one T t d p o, g)) :
    LeRet M sem D d c p :=
  DetThru.reverse_of_quiet hw he hs le (DetThru.of_detR hw he hs hi hm h0 le.valid'.sup det)
    (V4b3f8f5b.SC.Pool.DetR.nbR hw hm he hi hs h0 le.valid'.sup det) nd

/-- Krishnaswami's exact (C) at any machine satisfying the stated laws.
Neither a collapse to one witness nor a composition hypothesis is needed. -/
theorem detConv_of_progress : V4b3f8f5b.SC.Pool.DetConv M sem :=
  fun _ le det nd => reverse_of_inductive hw he hs hi hm h0 le det
    (fun K g t T o sub _ _ => nd _ K T t o g sub)

end SSA.Pool.DeterministicThroughProofs
