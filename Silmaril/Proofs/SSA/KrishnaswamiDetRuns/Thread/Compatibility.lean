module

public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Thms
public import Silmaril.SSA.RunEffects.DetClosure.Basic.Thms

/-! Silmaril's comparison of Neel Krishnaswami's two formulations of §7.13 (F). -/

public section

namespace SSA.V4b3f8f5b.SC.Pool.CompatibilityProofs

open Nom SepAlg
open scoped ProdAlg

universe u

variable {N W F : Type u} [DecidableEq N] [Infinite N] {S : ActSig.{u}}
  [NomSepAlg N W] [Nominal N F] [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)]
  {M : Machine N S W} {sem : F → Set (Part N W F)} {X : Type u} [Nominal N X]
  {D : Finset N} {c : Tree (thrSigF N F S).R X} {p : Part N W F}

theorem toClosure (h : DetR M sem D c p) : RunEffects.DetClosure.DetR M sem D c p := by
  induction h with
  | @thr _ _ D K _ _ b dk sup det le =>
    refine .thr ⟨K, b, ?_, det, ?_⟩ <;> rw [Finset.union_eq_right.mpr dk] <;> assumption
  | seq v k Mid dk hk sk hv _ _ le ih next =>
    exact .seq dk hk sk hv ih (fun L z r kl hz hr mem => next L z r kl hz hr ⟨L, subset_rfl, mem⟩) le
  | loop b J a dk grow hb sk hv _ _ mem le ih =>
    exact .loop dk hb sk (fun _ _ sub => grow _ _ sub) hv ih mem le

theorem closed : RunEffects.DetClosure.Closed M sem (DetR M sem) where
  single := by
    rintro X _ D p c ⟨s, b, sup, det, le⟩
    exact DetR.of_thr sup det le
  lower := fun dk le hd => (DetR.of_le le hd).anti dk
  bind := by
    intro X Z _ _ K sd p v k Mid hk sk hv hd next valid
    refine DetR.bind hk sk hv hd ?_ valid
    rintro L z r kl hz hr ⟨U, lu, mem⟩
    exact (next U z r (kl.trans lu) (supports_mono lu hz) (hr.trans lu) mem).anti lu
  dagger := by
    intro X A _ _ K sd p b J a hb sk grow hv hd mem valid
    -- The loop may discard names of a. Reserve them in the clause itself.
    have sub : K ⊆ K ∪ supp a := Finset.subset_union_left
    exact .loop b J a sub (fun _ _ h => grow h) hb (sk.trans sub) hv hd
      (Machine.supports_ret_of_supp Finset.subset_union_right) (grow sub mem) (.refl (valid.mono sub))

end SSA.V4b3f8f5b.SC.Pool.CompatibilityProofs
