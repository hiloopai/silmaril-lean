module

import Silmaril.SSA.StageValid.Liberal.Thms
import Silmaril.SSA.Krishnaswami.Conc.Thread.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import all tests.ssa.«stage-link».Binding

/-! Even validity of a nonempty outside pool cannot certify an arbitrary
old thread inside the liberal observer. Neel Krishnaswami's standard SC heap. -/

namespace SSA.Pool.StageValid.Client.Liberal

open SSA.Pool.StageLink.Binding

open Nom SepAlg
open SSA.Ve4af7af9.SC.Pool (LibJoinF libJoinF_start)
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev d : Finset ℕ := {0, 1}
abbrev main : Code Y := Tree.ret (.num 0)
abbrev outside := Cfg.one Tbl.nil 0 main (emp : R) none
abbrev peer := Cfg.one Tbl.nil 1 (Tree.stopT : Code Y) (emp : R) none
abbrev q : lib.Q := ⟨peer, emp, (), ∅, ∅⟩
abbrev merged := outside.setThr 1 Tree.stopT emp
abbrev v := (d, outside, q)
abbrev u := (d, merged, ())

private theorem knownThreads :
    Supports (↑d : Set ℕ) outside ∧ Supports (↑d : Set ℕ) peer := by
  have st (i : ℕ) (hi : i ∈ d) : Start E d Tbl.nil i emp none () :=
    ⟨laws.back.named.mono (Finset.empty_subset _), hi, Tbl.supports_nil, by simp [supp_emp],
      (fun _ e => nomatch e), fun _ _ => rfl⟩
  exact ⟨((st 0 (by simp [d])).known (fun π _ => Tree.smul_ret π _)).pool,
    ((st 1 (by simp [d])).known (Tree.supports_stopT _)).pool⟩

private theorem fit : FitsAt Std.Fml.sem outside emp emp := fitsAt_one (join_emp emp)

private theorem fitMerged : FitsAt Std.Fml.sem merged emp emp := by
  refine ⟨?_, fit.agree, fit.good, Finset.disjoint_empty_right _⟩
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  have noTok : merged.tok.dom = ∅ := rfl
  rw [Cfg.slots, noTok] at hi
  simp [merged, outside, Cfg.setThr, Cfg.one, Tbl.nil] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

private theorem related : LibJoinF M Std.Fml.sem E d 1 v u merged := by
  have H := laws.back
  have hn := H.named.mono (Finset.empty_subset d)
  obtain ⟨hs, hp⟩ := knownThreads
  have unit : Supports (↑d : Set ℕ) (emp : R) := fun π _ => NomSepAlg.smul_emp π
  have hm := Cfg.supports_setThr hs (by simp [d] : 1 ∈ d)
    (Tree.supports_stopT (↑d : Set ℕ)) unit
  have hl : lib.Named d := SSA.SC.Pool.Env.Named.liberal H.w1 H.pers H.equiv H.noInv H.semEq hn
    (fun _ _ _ h => h)
  have hq : Supports (↑d : Set ℕ) q := LibSt.supports_iff.mpr
    ⟨hp, unit, fun _ _ => rfl, Finset.empty_subset _, Finset.empty_subset _⟩
  have src : Fits Std.Fml.sem outside (lib.part q) := by
    change Fits _ _ (SSA.SC.Pool.stripTok ∅ emp)
    rw [SSA.SC.Pool.stripTok_empty]
    exact ⟨_, fit⟩
  have pf : FitsAt Std.Fml.sem peer emp emp := fitsAt_one (join_emp emp)
  have clear : Disjoint d q.free := Finset.disjoint_empty_right _
  have mix : Mix merged.pool outside.pool peer.pool := by
    intro i
    by_cases eq : i = 1
    · subst i
      exact .inr ⟨by simp [merged, peer, Cfg.setThr, Cfg.one], by simp [outside, Cfg.one]⟩
    · exact .inl ⟨by simp [merged, Cfg.setThr, eq], by simp [peer, Cfg.one, eq]⟩
  refine ⟨⟨⟨fun _ _ => rfl, ?_, (one_smul _ _).symm, rfl, src, ⟨_, fitMerged⟩, pf.prod,
    ⟨hl, hs, hq⟩, ⟨hn, hm, fun _ _ => rfl⟩, ⟨d, hs, hp, fun _ _ => rfl, clear⟩, ?_,
    Finset.disjoint_empty_left _⟩, ⟨d, subset_rfl, subset_rfl, hs, hp, fun _ _ => rfl, clear⟩,
    Finset.disjoint_empty_left _⟩, fun _ _ _ _ _ _ _ p _ => SSA.SC.Pool.stripTok_empty p,
    Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
  · exact ⟨mix, Mix.empty_right _, Mix.empty_right _, join_emp _,
      fun _ => (ite_self _).symm, fun _ => (ite_self _).symm⟩
  · simp [peer, Cfg.one, Tbl.nil]

/-- At a supplied related pair, the outside round is valid on every run.
The real pool already faults because the old thread lacks a stop token. -/
theorem validOutsideFaultInside :
    LibJoinF M Std.Fml.sem E d 1 v u merged ∧
    Valid M Std.Fml.sem lib (fun _ => Set.univ) (fun _ => ∅) 0 v ∧ ¬ Sound M Std.Fml.sem E u := by
  have r : ValidRuns M Std.Fml.sem (fun _ => Set.univ) (fun _ => ∅) d main emp :=
    ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => True.intro)
  have h := related.base.base
  have init := r.valid Heap.w1 subset_rfl h.knownS.start (stopOk_empty _) h.fitS
  refine ⟨related, init, fun safe => ?_⟩
  have fault : LFault M Std.Fml.sem d peer :=
    ⟨1, Tree.stopT, emp, FMap.val_single_self .., .stop Tree.stopT_eq (fun _ h => nomatch h)⟩
  exact safe.here.nofault ((StageValid.joined_fault_iff Heap.w1 laws.back.equiv laws.back.semEq related).mpr
    (.inr fault))

/-- When the liberal observer starts empty, a run can be replayed
from the admitted real start. *That* start supplies real validity. -/
theorem fromValidStart :
    Sound M Std.Fml.sem lib (d, outside, old) ∧
    ∀ w, (sys M Std.Fml.sem lib).Reach (d, outside, old) w →
      ∃ π w' m, (sys M Std.Fml.sem E).Reach (d, outside, ()) w' ∧
        LibJoinF M Std.Fml.sem E d π w w' m ∧
        Valid M Std.Fml.sem E (fun _ => Set.univ) (fun _ => ∅) 0 w' := by
  have H := laws.back
  have known : Known E d outside () :=
    ⟨H.named.mono (Finset.empty_subset _), knownThreads.1, fun _ _ => rfl⟩
  have r : ValidRuns M Std.Fml.sem (fun _ => Set.univ) (fun _ => ∅) d main emp :=
    ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => True.intro)
  have init := r.valid H.w1 subset_rfl known.start (stopOk_empty _) ⟨_, fit⟩
  have rel := libJoinF_start H.w1 H.equiv H.noInv H.pers H.semEq subset_rfl known ⟨_, fit⟩
  refine ⟨(StageValid.liberal_sound H.w1 H.equiv H.noInv H.pers H.loc H.semEq H.tokNamed
    known.env F rel init.sound).1, fun _ hr => ?_⟩
  obtain ⟨π, w', m, path, h⟩ := SSA.Ve4af7af9.SC.Pool.libJoinF_reach H.w1 H.equiv H.noInv
    H.pers H.loc H.semEq H.tokNamed known.env F rel hr
  exact ⟨π, w', m, path, h, init.reach path⟩

end
end SSA.Pool.StageValid.Client.Liberal
