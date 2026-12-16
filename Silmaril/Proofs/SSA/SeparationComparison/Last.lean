module

public import Silmaril.SSA.SeparationComparison.Frames.Defs

/-! Neel Krishnaswami's last-frame argument, *ssa-v2* §7.4(a).
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine

variable {A W : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  {X : Type} [Nominal A X] {M : Machine A S W} {E F : Env A W}
  {D B N : Finset A} {c d : Tree S.R X} {h k : W} {q r : E.Q}

variable (grow : ∀ i L b j, E.move i L b j → ∀ v, E.Fits v i → E.Fits v j)

include grow in
private theorem move_first (run : M.ARuns E D c h q B N d k r) {v : W}
    (fit : E.Fits v q) (hd : Disjoint N (supp v)) :
    E.Fits v r ∧ E.Moves v D q N r := by
  induction run with
  | refl => exact ⟨fit, .refl ..⟩
  | step _ _ _ _ _ ih =>
    obtain ⟨e, mv⟩ := ih fit hd
    exact ⟨e, mv.anti Finset.subset_union_left⟩
  | move m _ fresh _ _ ih =>
    obtain ⟨w, j⟩ := grow _ _ _ _ m _ fit
    obtain ⟨l, t⟩ := Finset.disjoint_union_left.mp hd
    obtain ⟨e, mv⟩ := ih ⟨w, j⟩ t
    exact ⟨e, .move m j fresh l mv⟩

include grow in
private theorem still_fits (run : M.ARuns E D c h q B N d k r) {v : W}
    (fit : E.Fits v q) : E.Fits v r := by
  induction run with
  | refl => exact fit
  | step _ _ _ _ _ ih => exact ih fit
  | move m _ _ _ _ ih => exact ih (grow _ _ _ _ m _ fit)

include grow in
private theorem step_last {J : Tree S.R X → W → Prop} (inv : M.PersInv J)
    (run : M.ARuns E D c h q B N d k r) (hc : J c h)
    (bd : Disjoint B (supp (𝔸 := A) (E.frame r))) :
    M.ARuns E.still D c h r B ∅ d k r := by
  induction run with
  | refl => exact .refl ..
  | move _ _ _ _ _ ih => exact (ih hc bd).anti Finset.subset_union_left
  | step j s j' hd run ih =>
    obtain ⟨_, j₁, hc'⟩ := inv.frame hc j s
    rw [join_cancel j₁ j'] at hc'
    obtain ⟨_, e⟩ := still_fits grow run ⟨_, j⟩
    obtain ⟨_, e'⟩ := still_fits grow run ⟨_, j'⟩
    obtain ⟨l, t⟩ := Finset.disjoint_union_left.mp bd
    exact .step e (inv.move hc j s j' e e' l) e' hd (ih hc' t)

theorem last_frame_iff {J : Tree S.R X → W → Prop} (inv : M.PersInv J) (hc : J c h)
    (grow : ∀ i L b j, E.move i L b j → ∀ v, E.Fits v i → E.Fits v j)
    (fit : E.Fits h q) (hd : Disjoint N (supp h)) (bd : Disjoint B (supp (𝔸 := A) (E.frame r))) :
    M.ARuns E D c h q B N d k r ↔
      E.Moves h D q N r ∧ M.ARuns E.still (D ∪ N) c h r B ∅ d k r := by
  constructor
  · intro run
    exact ⟨(move_first grow run fit hd).2, (step_last grow inv run hc bd).change
      (by simpa only [Finset.union_empty] using run.disjoint)⟩
  · rintro ⟨mv, st⟩
    simpa only [Finset.union_empty] using mv.pre_runs st.of_still

end SSA.SeparationComparison.Proofs
