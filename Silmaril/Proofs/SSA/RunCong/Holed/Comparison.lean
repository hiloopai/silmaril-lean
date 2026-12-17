module

public import Silmaril.SSA.RunCong.Holed.Defs
import Silmaril.Proofs.SSA.RunCong.Holed.Validity
import Silmaril.SSA.RunCong.Frame.Thms
import Silmaril.SSA.RunCong.Bind.Thms
import Silmaril.SSA.RunCong.Iter.Thms

/-! Neel Krishnaswami's *ssa-v2*, refinement §4.15, row 6.
Silmaril proofs, 17 December 2026. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.RunCong.Holed.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

include hW hM hE hI hsem

variable {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r : Fill 𝔸 S Fml H}
  {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}

variable {r' : Fill 𝔸 S Fml H}

theorem leR (hr : Fill.HasRuns M sem ty sr r) (hr' : Fill.HasRuns M sem ty sr r')
    (hle : Fill.LeR M sem ty sr r r') (h : HoledRuns M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    LeR M sem Sp D (Φ r) (Φ r') p := by
  induction h with
  | tree hc =>
    exact LeR.refl (hc.conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
  | hole hj hp hγ hp₁ _ =>
    exact ((hle _ _ _ _ hsr hγ hp₁ hp).frame_runs hW hsem hj).stop_mono fun _ => Set.empty_subset _
  | bind hQ₁ hSp hsΨ hΨ hΦ hnext ihΦ ihNext =>
    -- Change the continuation first. This also certifies the mixed tree for bind_left.
    have hsd := Finset.union_subset hsΨ hsr
    have v := validRuns hW hM hE hI hsem hr hΦ hsr
    have first := LeR.bind_right_runs hW hM hE hI hsem
      (hΨ sr r hr.1) (hΨ sr r' hr'.1) hsd
      (v.conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _)
      fun K z q hd hz hm => ihNext K z q hd hz hm (hsr.trans hd)
    have last := validRuns hW hM hE hI hsem hr' (.bind hQ₁ hSp hsΨ hΨ hΦ hnext) hsr
    exact first.trans (LeRet.bind_left hW hM hE hI hsem (hΨ sr r' hr'.1) hsd
      (ihΦ hsr) first.valid' (last.conseq (fun _ _ _ => trivial) fun _ => subset_rfl))
  | fork hP hpc hj hsK hact hK hc hp ihc ihp =>
    have hF := HoledRuns.fork (M := M) (ty := ty) hP hpc hj hsK hact hK hc hp
    exact LeR.fork hW hM hE hI hsem
      ((validRuns hW hM hE hI hsem hr hF hsr).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      ((validRuns hW hM hE hI hsem hr' hF hsr).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      (fun a ha pc pp hp hj => ihc a ha pc pp hp hj (hsr.trans (Finset.subset_insert _ _)))
      (fun a ha pc pp pp' hp hj hh => ihp a ha pc pp pp' hp hj hh
        (hsr.trans (Finset.subset_insert _ _)))
  | loop _ hsC hC hbody ha hm ih =>
    -- The loop order can forget the exit post but must retain the feedback invariant.
    refine LeRet.dagger_of_body_runs hW hM hE hI hsem (hC sr r hr.1) (hC sr r' hr'.1) ?_ ?_
      (fun K a q hs ha hm => ih K a q (Finset.subset_union_left.trans hs) ha hm
        (Finset.subset_union_right.trans hs))
      (Finset.union_subset hsC hsr) ha hm
    · intro K a q hs ha hm
      exact (validRuns hW hM hE hI hsem hr (hbody K a q (Finset.subset_union_left.trans hs) ha hm)
        (Finset.subset_union_right.trans hs)).conseq (fun _ => sumPost_subset_univ) fun _ => subset_rfl
    · intro K a q hs ha hm
      exact (validRuns hW hM hE hI hsem hr' (hbody K a q (Finset.subset_union_left.trans hs) ha hm)
        (Finset.subset_union_right.trans hs)).conseq (fun _ => sumPost_subset_univ) fun _ => subset_rfl
  | conseq _ _ hS ih => exact (ih hsr).stop_mono hS

end SSA.RunCong.Holed.Proofs
