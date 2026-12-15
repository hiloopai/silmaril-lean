module

public import Silmaril.SSA.Krishnaswami.Par.GhostMoves.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostMoves.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

section Env

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]

variable {E : Env 𝔸 W} {h : W} {D : Finset 𝔸} {q q' : E.Q} {N : Finset 𝔸}

namespace Env.Moves

theorem proof_disjoint (m : E.Moves h D q N q') : Disjoint N D := by
  induction m with
  | refl => exact Finset.disjoint_empty_left _
  | move _ _ hd _ _ ih =>
    rw [Finset.disjoint_union_left]
    exact ⟨hd, ih.mono_right Finset.subset_union_left⟩

theorem proof_disjoint_part (m : E.Moves h D q N q') : Disjoint N (supp h) := by
  induction m with
  | refl => exact Finset.disjoint_empty_left _
  | move _ _ _ hdh _ ih => exact Finset.disjoint_union_left.2 ⟨hdh, ih⟩

theorem proof_change (m : E.Moves h D q N q') :
    ∀ {D' : Finset 𝔸}, Disjoint N D' → E.Moves h D' q N q' := by
  induction m with
  | refl D q => exact fun _ => Moves.refl _ _
  | move hm hj _ hdh m ih =>
    intro D' hD'
    have h1 := m.proof_disjoint
    rw [Finset.disjoint_union_left] at hD'
    refine Moves.move hm hj hD'.1 hdh (ih ?_)
    rw [Finset.disjoint_union_right]
    exact ⟨hD'.2, h1.mono_right Finset.subset_union_right⟩

theorem proof_anti (m : E.Moves h D q N q') {D' : Finset 𝔸} (hD : D' ⊆ D) : E.Moves h D' q N q' :=
  m.proof_change (m.proof_disjoint.mono_right hD)

theorem proof_part {h₂ : W} (m : E.Moves h D q N q')
    (hroom : ∀ g, (∃ w, Join h g w) → ∃ w, Join h₂ g w) :
    Disjoint N (supp h₂) → E.Moves h₂ D q N q' := by
  induction m with
  | refl D q => exact fun _ => Moves.refl _ _
  | move hm hj hd _ _ ih =>
    intro hN
    rw [Finset.disjoint_union_left] at hN
    obtain ⟨w₂, hj₂⟩ := hroom _ ⟨_, hj⟩
    exact Moves.move hm hj₂ hd hN.1 (ih hN.2)

theorem proof_trans (m : E.Moves h D q N q') :
    ∀ {N' : Finset 𝔸} {q'' : E.Q}, E.Moves h (D ∪ N) q' N' q'' → E.Moves h D q (N ∪ N') q'' := by
  induction m with
  | refl D q =>
    intro N' q'' m'
    rw [Finset.union_empty] at m'
    rwa [Finset.empty_union]
  | move hm hj hd hdh _ ih =>
    intro N' q'' m'
    rw [Finset.union_assoc]
    refine Moves.move hm hj hd hdh (ih ?_)
    rwa [← Finset.union_assoc] at m'

theorem proof_state_supports [MulAction (FinPerm 𝔸) E.Q] (m : E.Moves h D q N q') :
    ∀ {G : Finset 𝔸}, E.Named G → Supports (↑G : Set 𝔸) q → Supports (↑(G ∪ N) : Set 𝔸) q' := by
  induction m with
  | refl D q =>
    intro G _ hq
    rwa [Finset.union_empty]
  | move hm _ _ _ _ ih =>
    intro G hG hq
    have := ih (hG.mono Finset.subset_union_left) (hG.made G _ _ _ _ subset_rfl hq hm)
    rwa [Finset.union_assoc] at this

theorem proof_part_apart [MulAction (FinPerm 𝔸) E.Q] {h₂ : W} {B : Finset 𝔸}
    (m : E.Moves h D q N q')
    (hroom : ∀ g, Disjoint B (supp g) → (∃ w, Join h g w) → ∃ w, Join h₂ g w) :
    ∀ {G : Finset 𝔸}, E.Named G → Supports (↑G : Set 𝔸) q → Disjoint B (G ∪ N) →
      Disjoint N (supp h₂) → E.Moves h₂ D q N q' := by
  induction m with
  | refl D q => exact fun _ _ _ _ => Moves.refl _ _
  | @move D w q q' q'' N N' acc hm hj hd _ _ ih =>
    intro G hG hq hB hN
    rw [Finset.disjoint_union_left] at hN
    have hG' : E.Named (G ∪ N) := hG.mono Finset.subset_union_left
    have hq' := hG.made G _ _ _ _ subset_rfl hq hm
    have hfr := hG'.supp_frame hq'
    obtain ⟨w₂, hj₂⟩ := hroom _ (hB.mono_right (hfr.trans
      (Finset.union_subset_union_right Finset.subset_union_left))) ⟨_, hj⟩
    refine Moves.move hm hj₂ hd hN.1 (ih hG' hq' ?_ hN.2)
    rwa [Finset.union_assoc]

end Env.Moves

namespace Env.Inf

theorem proof_unfold (hi : E.Inf h D q) :
    ∃ N q₁ N₀ q₂ w, E.Moves h D q N q₁ ∧ E.move q₁ N₀ true q₂ ∧ Join h (E.frame q₂) w ∧
      Disjoint N₀ (D ∪ N) ∧ Disjoint N₀ (supp h) ∧ E.Inf h (D ∪ N ∪ N₀) q₂ := by
  obtain ⟨I, hI, hstep⟩ := hi
  obtain ⟨N, q₁, N₀, q₂, w, h1, h2, h3, h4, h5, h6⟩ := hstep D q hI
  exact ⟨N, q₁, N₀, q₂, w, h1, h2, h3, h4, h5, I, h6, hstep⟩

theorem proof_anti {D' : Finset 𝔸} (hD : D' ⊆ D) (hi : E.Inf h D q) : E.Inf h D' q := by
  refine ⟨fun D' q => ∃ D, D' ⊆ D ∧ E.Inf h D q, ⟨D, hD, hi⟩, ?_⟩
  rintro D' q ⟨D, hD, hi⟩
  obtain ⟨N, q₁, N₀, q₂, w, m, hm, hj, hd, hdh, hi'⟩ := hi.proof_unfold
  exact ⟨N, q₁, N₀, q₂, w, m.proof_anti hD, hm, hj,
    hd.mono_right (Finset.union_subset_union_left hD), hdh, D ∪ N ∪ N₀,
    Finset.union_subset_union_left (Finset.union_subset_union_left hD), hi'⟩

theorem proof_part {h₂ : W} (hroom : ∀ g, (∃ w, Join h g w) → ∃ w, Join h₂ g w)
    (hs : supp h₂ ⊆ D ∪ supp h) (hi : E.Inf h D q) : E.Inf h₂ D q := by
  refine ⟨fun D q => supp h₂ ⊆ D ∪ supp h ∧ E.Inf h D q, ⟨hs, hi⟩, ?_⟩
  rintro D q ⟨hs, hi⟩
  obtain ⟨N, q₁, N₀, q₂, w, m, hm, hj, hd, hdh, hi'⟩ := hi.proof_unfold
  have hN : Disjoint N (supp h₂) :=
    (Finset.disjoint_union_right.2 ⟨m.proof_disjoint, m.proof_disjoint_part⟩).mono_right hs
  obtain ⟨w₂, hj₂⟩ := hroom _ ⟨w, hj⟩
  refine ⟨N, q₁, N₀, q₂, w₂, m.proof_part hroom hN, hm, hj₂, hd, ?_, hs.trans ?_, hi'⟩
  · exact (Finset.disjoint_union_right.2
      ⟨hd.mono_right Finset.subset_union_left, hdh⟩).mono_right hs
  · exact Finset.union_subset_union_left
      (Finset.subset_union_left.trans Finset.subset_union_left)

theorem proof_part_apart [MulAction (FinPerm 𝔸) E.Q] {h₂ : W} {B G : Finset 𝔸}
    (hroom : ∀ g, Disjoint B (supp g) → (∃ w, Join h g w) → ∃ w, Join h₂ g w)
    (hs : supp h₂ ⊆ D ∪ supp h) (hG : E.Named G) (hq : Supports (↑G : Set 𝔸) q)
    (hBG : Disjoint B G) (hBD : B ⊆ D) (hi : E.Inf h D q) : E.Inf h₂ D q := by
  refine ⟨fun D q => ∃ G, E.Named G ∧ Supports (↑G : Set 𝔸) q ∧ Disjoint B G ∧ B ⊆ D ∧
    supp h₂ ⊆ D ∪ supp h ∧ E.Inf h D q, ⟨G, hG, hq, hBG, hBD, hs, hi⟩, ?_⟩
  rintro D q ⟨G, hG, hq, hBG, hBD, hs, hi⟩
  obtain ⟨N, q₁, N₀, q₂, w, m, hm, hj, hd, hdh, hi'⟩ := hi.proof_unfold
  have hmd := m.proof_disjoint
  have hN : Disjoint N (supp h₂) :=
    (Finset.disjoint_union_right.2 ⟨hmd, m.proof_disjoint_part⟩).mono_right hs
  have hBN : Disjoint B (G ∪ N) :=
    Finset.disjoint_union_right.2 ⟨hBG, (hmd.mono_right hBD).symm⟩
  have hG₁ : E.Named (G ∪ N) := hG.mono Finset.subset_union_left
  have hq₁ := m.proof_state_supports hG hq
  have hq₂ := hG₁.made (G ∪ N) _ _ _ _ subset_rfl hq₁ hm
  have hG₂ : E.Named (G ∪ N ∪ N₀) := hG₁.mono Finset.subset_union_left
  have hBG₂ : Disjoint B (G ∪ N ∪ N₀) := Finset.disjoint_union_right.2
    ⟨hBN, ((hd.mono_right Finset.subset_union_left).mono_right hBD).symm⟩
  obtain ⟨w₂, hj₂⟩ := hroom _ (hBG₂.mono_right (hG₂.supp_frame hq₂)) ⟨w, hj⟩
  refine ⟨N, q₁, N₀, q₂, w₂, m.proof_part_apart hroom hG hq hBN hN, hm, hj₂, hd, ?_, G ∪ N ∪ N₀, hG₂,
    hq₂, hBG₂, hBD.trans (Finset.subset_union_left.trans Finset.subset_union_left),
    hs.trans ?_, hi'⟩
  · exact (Finset.disjoint_union_right.2
      ⟨hd.mono_right Finset.subset_union_left, hdh⟩).mono_right hs
  · exact Finset.union_subset_union_left
      (Finset.subset_union_left.trans Finset.subset_union_left)

end Env.Inf

theorem Env.Moves.proof_inf {N₀ : Finset 𝔸} {q₀ : E.Q} (m : E.Moves h D q N₀ q₀)
    (hi : E.Inf h (D ∪ N₀) q₀) : E.Inf h D q := by
  obtain ⟨N, q₁, N₁, q₂, w, m', hm, hj, hd, hdh, hi'⟩ := hi.proof_unfold
  refine ⟨fun D' q' => (D' = D ∧ q' = q) ∨ E.Inf h D' q', Or.inl ⟨rfl, rfl⟩, ?_⟩
  rintro D' q' (⟨hD, hq⟩ | hi₁)
  · rw [hD, hq]
    refine ⟨N₀ ∪ N, q₁, N₁, q₂, w, m.proof_trans m', hm, hj, ?_, hdh, Or.inr ?_⟩
    · rwa [← Finset.union_assoc]
    · rwa [← Finset.union_assoc]
  · obtain ⟨N, q₁, N₁, q₂, w, m', hm, hj, hd, hdh, hi'⟩ := hi₁.proof_unfold
    exact ⟨N, q₁, N₁, q₂, w, m', hm, hj, hd, hdh, Or.inr hi'⟩

namespace Env.Idle

variable {X : Type*} {ob : AOb 𝔸 W E.Q X}

theorem proof_pre (hid : E.Idle h D q ob) (B₀ N₀ : Finset 𝔸) : ob.pre B₀ N₀ = ob := by
  cases ob with
  | exit B N x h' q'' => exact False.elim hid
  | cover q' => rfl
  | div q' => rfl
  | inf => rfl

theorem proof_anti {D' : Finset 𝔸} (hD : D' ⊆ D) (hid : E.Idle h D q ob) : E.Idle h D' q ob := by
  cases ob with
  | exit B N x h' q'' => exact False.elim hid
  | cover q' =>
    obtain ⟨N, m⟩ := hid
    exact ⟨N, m.proof_anti hD⟩
  | div q' => exact False.elim hid
  | inf => exact Env.Inf.proof_anti hD hid

theorem proof_part {h₂ : W} (hroom : ∀ g, (∃ w, Join h g w) → ∃ w, Join h₂ g w)
    (hs : supp h₂ ⊆ D ∪ supp h) (hid : E.Idle h D q ob) : E.Idle h₂ D q ob := by
  cases ob with
  | exit B N x h' q'' => exact False.elim hid
  | cover q' =>
    obtain ⟨N, m⟩ := hid
    exact ⟨N, m.proof_part hroom
      ((Finset.disjoint_union_right.2 ⟨m.proof_disjoint, m.proof_disjoint_part⟩).mono_right hs)⟩
  | div q' => exact False.elim hid
  | inf => exact Env.Inf.proof_part hroom hs hid

theorem proof_part_apart [MulAction (FinPerm 𝔸) E.Q] {h₂ : W} {B G : Finset 𝔸}
    (hroom : ∀ g, Disjoint B (supp g) → (∃ w, Join h g w) → ∃ w, Join h₂ g w)
    (hs : supp h₂ ⊆ D ∪ supp h) (hG : E.Named G) (hq : Supports (↑G : Set 𝔸) q)
    (hBG : Disjoint B G) (hBD : B ⊆ D) (hid : E.Idle h D q ob) : E.Idle h₂ D q ob := by
  cases ob with
  | exit B N x h' q'' => exact False.elim hid
  | cover q' =>
    obtain ⟨N, m⟩ := hid
    have hmd := m.proof_disjoint
    exact ⟨N, m.proof_part_apart hroom hG hq
      (Finset.disjoint_union_right.2 ⟨hBG, (hmd.mono_right hBD).symm⟩)
      ((Finset.disjoint_union_right.2 ⟨hmd, m.proof_disjoint_part⟩).mono_right hs)⟩
  | div q' => exact False.elim hid
  | inf => exact Env.Inf.proof_part_apart hroom hs hG hq hBG hBD hid

end Env.Idle

theorem Env.Moves.proof_idle {X : Type*} {ob : AOb 𝔸 W E.Q X} {N₀ : Finset 𝔸} {q₀ : E.Q}
    (m : E.Moves h D q N₀ q₀) (hid : E.Idle h (D ∪ N₀) q₀ ob) : E.Idle h D q ob := by
  cases ob with
  | exit B N x h' q'' => exact False.elim hid
  | cover q' =>
    obtain ⟨N, m'⟩ := hid
    exact ⟨_, m.proof_trans m'⟩
  | div q' => exact False.elim hid
  | inf => exact m.proof_inf hid

end Env

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}

theorem _root_.SSA.Env.Moves.proof_pre_runs {h : W} {D : Finset 𝔸} {q q' : E.Q} {N : Finset 𝔸}
    (m : E.Moves h D q N q') {c c' : Tree S.R X} :
    ∀ {B N' : Finset 𝔸} {h' : W} {q'' : E.Q}, M.ARuns E (D ∪ N) c h q' B N' c' h' q'' →
      M.ARuns E D c h q B (N ∪ N') c' h' q'' := by
  induction m with
  | refl D q =>
    intro B N' h' q'' r
    rw [Finset.union_empty] at r
    rwa [Finset.empty_union]
  | move hm hj hd hdh _ ih =>
    intro B N' h' q'' r
    rw [Finset.union_assoc]
    refine ARuns.move hm hj hd hdh (ih ?_)
    rwa [← Finset.union_assoc] at r

theorem _root_.SSA.Env.Moves.proof_runs {h : W} {D : Finset 𝔸} {q q' : E.Q} {N : Finset 𝔸}
    (m : E.Moves h D q N q') (c : Tree S.R X) : M.ARuns E D c h q ∅ N c h q' := by
  have := m.proof_pre_runs (M := M) (ARuns.refl (D ∪ N) c h q')
  rwa [Finset.union_empty] at this

theorem _root_.SSA.Env.Moves.proof_known [MulAction (FinPerm 𝔸) E.Q] {h : W} {D : Finset 𝔸}
    {q q' : E.Q} {N : Finset 𝔸} (m : E.Moves h D q N q') {c : Tree S.R X} :
    ∀ {G : Finset 𝔸}, AKnown E G c h q → AKnown E (G ∪ N) c h q' := by
  induction m with
  | refl D q =>
    intro G k
    rwa [Finset.union_empty]
  | move hm _ _ _ _ ih =>
    intro G k
    have := ih (k.move hm)
    rwa [Finset.union_assoc] at this

theorem ARuns.proof_moves_of_ret {D : Finset 𝔸} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} {z : X}
    {c' : Tree S.R X} (r : M.ARuns E D (Tree.ret z : Tree S.R X) h q B N c' h' q') :
    B = ∅ ∧ c' = Tree.ret z ∧ h' = h ∧ E.Moves h D q N q' := by
  generalize ht : (Tree.ret z : Tree S.R X) = t at r
  induction r with
  | refl D c h q => exact ⟨rfl, rfl, rfl, Env.Moves.refl _ _⟩
  | step _ hs _ _ _ _ =>
    subst ht
    exact (M.not_step_ret hs).elim
  | move hm hj hd hdh _ ih =>
    obtain ⟨hB, hc, hh, m⟩ := ih ht
    exact ⟨hB, hc, hh, Env.Moves.move hm hj hd hdh m⟩

theorem AExits.proof_moves_of_ret {D : Finset 𝔸} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {z x : X}
    (e : M.AExits E D (Tree.ret z : Tree S.R X) h q B N x h' q'') : E.Moves h D q N q'' :=
  e.runs.proof_moves_of_ret.2.2.2

theorem _root_.SSA.Env.Inf.proof_ainfs {h : W} {D : Finset 𝔸} {q : E.Q} (c : Tree S.R X)
    (hi : E.Inf h D q) : M.AInfs E D c h q := by
  refine AInfs.coind (fun D c' h' q => c' = c ∧ h' = h ∧ E.Inf h D q) ⟨rfl, rfl, hi⟩ ?_
  rintro D c' h' q ⟨hc, hh, hi⟩
  rw [hc, hh]
  obtain ⟨N, q₁, N₀, q₂, w, m, hm, hj, hd, hdh, hi'⟩ := hi.proof_unfold
  refine ⟨∅, N, c, h, q₁, N₀, q₂, w, m.proof_runs c, hm, hj, ?_, hdh, rfl, rfl, ?_⟩
  · rwa [Finset.union_empty]
  · rwa [Finset.union_empty]

theorem AInfs.proof_ret_inf {D : Finset 𝔸} {h : W} {q : E.Q} {z : X}
    (hi : M.AInfs E D (Tree.ret z : Tree S.R X) h q) : E.Inf h D q := by
  refine ⟨fun D q => M.AInfs E D (Tree.ret z : Tree S.R X) h q, hi, ?_⟩
  intro D q hi
  obtain ⟨B, N, c₁, h₁, q₁, N₀, q₂, w, r, hm, hj, hd, hdh, hi'⟩ := hi.unfold
  obtain ⟨hB, hc, hh, m⟩ := r.proof_moves_of_ret
  rw [hB, Finset.union_empty] at hd hi'
  rw [hh] at hj hdh hi'
  rw [hc] at hi'
  exact ⟨N, q₁, N₀, q₂, w, m, hm, hj, hd, hdh, hi'⟩

theorem _root_.SSA.Env.Inf.proof_change (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] {h : W} {G D D' : Finset 𝔸} {q : E.Q}
    (hG : E.Named G) (hh : supp h ⊆ G) (hq : Supports (↑G : Set 𝔸) q) (h1 : G ⊆ D)
    (h2 : G ⊆ D') (hi : E.Inf h D q) : E.Inf h D' q := by
  let _ : Nominal 𝔸 PUnit.{u + 1} := Nominal.discrete 𝔸 PUnit
  exact (AInfs.change hE hI hW (c := (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}))
    ⟨hG, supports_ret_of_supp (supp_subset fun _ _ => rfl), hh, hq⟩ h1 h2
    (hi.proof_ainfs _)).proof_ret_inf

theorem _root_.SSA.Env.Idle.proof_fresh {X : Type*} (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] {h : W} {D : Finset 𝔸} {q : E.Q}
    {ob : AOb 𝔸 W E.Q X} (hD : E.Named D) (hh : supp h ⊆ D) (hq : Supports (↑D : Set 𝔸) q)
    (hid : E.Idle h D q ob) :
    ∃ A : Finset 𝔸, ∀ (B : Finset 𝔸) (h₂ : W), Disjoint B D → Disjoint B A →
      (∀ g, Disjoint B (supp g) → (∃ w, Join h g w) → ∃ w, Join h₂ g w) → supp h₂ ⊆ D ∪ B →
      E.Idle h₂ (D ∪ B) q ob := by
  cases ob with
  | exit B N x h' q'' => exact False.elim hid
  | cover q' =>
    obtain ⟨N, m⟩ := hid
    refine ⟨N, fun B h₂ hBD hBN hroom hs => ⟨N, ?_⟩⟩
    have hmd := m.proof_disjoint
    refine (m.proof_part_apart hroom hD hq (Finset.disjoint_union_right.2 ⟨hBD, hBN⟩)
      ((Finset.disjoint_union_right.2 ⟨hmd, hBN.symm⟩).mono_right hs)).proof_change ?_
    exact Finset.disjoint_union_right.2 ⟨hmd, hBN.symm⟩
  | div q' => exact False.elim hid
  | inf =>
    refine ⟨∅, fun B h₂ hBD _ hroom hs => ?_⟩
    have hi : E.Inf h (D ∪ B) q :=
      Env.Inf.proof_change (M := M) hE hI hW hD hh hq subset_rfl Finset.subset_union_left hid
    exact Env.Inf.proof_part_apart hroom (hs.trans Finset.subset_union_left) hD hq hBD
      Finset.subset_union_right hi

theorem proof_refNom_of_show {s : Finset 𝔸} {c c' : Tree S.R X} {h : W}
    (H : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q → ∀ ob, M.AShow E D c h q ob →
        ∃ ob', M.AShow E D c' h q ob' ∧ ob'.out = ob.out) :
    M.RefNom s c c' h := by
  refine ⟨fun E _ D q hsD hN hq hf N q'' o ho => ?_, fun E _ D q hsD hN hq hf q' hc => ?_,
    fun E _ D q hsD hN hq hf q' hd => ?_, fun E _ D q hsD hN hq hf hi => ?_⟩
  · obtain ⟨B, x, h', e, rfl⟩ := ho
    obtain ⟨ob', hs', he⟩ := H E D q hsD hN hq hf (.exit B N x h' q'') e
    cases ob' with
    | exit B' N' x' h'' q₁ =>
      simp only [AOb.out, AOut.exit.injEq] at he
      obtain ⟨rfl, rfl, he⟩ := he
      exact ⟨B', x', h'', hs', he.symm⟩
    | cover q₁ => simp [AOb.out] at he
    | div q₁ => simp [AOb.out] at he
    | inf => simp [AOb.out] at he
  · obtain ⟨ob', hs', he⟩ := H E D q hsD hN hq hf (.cover q') hc
    cases ob' with
    | exit B' N' x' h'' q₁ => simp [AOb.out] at he
    | cover q₁ =>
      simp only [AOb.out, AOut.cover.injEq] at he
      rw [← he]
      exact hs'
    | div q₁ => simp [AOb.out] at he
    | inf => simp [AOb.out] at he
  · obtain ⟨ob', hs', he⟩ := H E D q hsD hN hq hf (.div q') hd
    cases ob' with
    | exit B' N' x' h'' q₁ => simp [AOb.out] at he
    | cover q₁ => simp [AOb.out] at he
    | div q₁ =>
      simp only [AOb.out, AOut.div.injEq] at he
      rw [← he]
      exact hs'
    | inf => simp [AOb.out] at he
  · obtain ⟨ob', hs', he⟩ := H E D q hsD hN hq hf .inf hi
    cases ob' with
    | exit B' N' x' h'' q₁ => simp [AOb.out] at he
    | cover q₁ => simp [AOb.out] at he
    | div q₁ => simp [AOb.out] at he
    | inf => exact hs'

theorem RefNom.proof_show {s : Finset 𝔸} {c c' : Tree S.R X} {h : W} (href : M.RefNom s c c' h)
    {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {q : E.Q} (hsD : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) {ob : AOb 𝔸 W E.Q X}
    (hs : M.AShow E D c h q ob) : ∃ ob', M.AShow E D c' h q ob' ∧ ob'.out = ob.out := by
  cases ob with
  | exit B N x h' q'' =>
    obtain ⟨B', x', h'', e, he⟩ := href.exits E D q hsD hN hq hf N q'' _ ⟨B, x, h', hs, rfl⟩
    exact ⟨.exit B' N x' h'' q'', e, congrArg (AOut.exit N q'') he.symm⟩
  | cover q' => exact ⟨.cover q', href.covers E D q hsD hN hq hf q' hs, rfl⟩
  | div q' => exact ⟨.div q', href.divAt E D q hsD hN hq hf q' hs, rfl⟩
  | inf => exact ⟨.inf, href.infs E D q hsD hN hq hf hs, rfl⟩

theorem ARuns.proof_show {D : Finset 𝔸} {c c₁ : Tree S.R X} {h h₁ : W} {q q₁ : E.Q}
    {B₀ N₀ : Finset 𝔸} (r : M.ARuns E D c h q B₀ N₀ c₁ h₁ q₁) {ob : AOb 𝔸 W E.Q X}
    (hs : M.AShow E (D ∪ B₀ ∪ N₀) c₁ h₁ q₁ ob) : M.AShow E D c h q (ob.pre B₀ N₀) := by
  cases ob with
  | exit B N x h' q'' => exact (r.trans (AExits.runs hs)).exits rfl
  | cover q' => exact r.covers_of hs
  | div q' => exact r.divAt_of hs
  | inf => exact r.infs hs

theorem _root_.SSA.Env.Idle.proof_show {h : W} {D : Finset 𝔸} {q : E.Q} (c : Tree S.R X)
    {ob : AOb 𝔸 W E.Q X} (hid : E.Idle h D q ob) : M.AShow E D c h q ob := by
  cases ob with
  | exit B N x h' q'' => exact False.elim hid
  | cover q' =>
    obtain ⟨N, m⟩ := hid
    exact (m.proof_runs (M := M) c).covers
  | div q' => exact False.elim hid
  | inf => exact Env.Inf.proof_ainfs c hid

theorem AShow.proof_of_ret {D : Finset 𝔸} {h : W} {q : E.Q} {z : X} {ob : AOb 𝔸 W E.Q X}
    (hs : M.AShow E D (Tree.ret z : Tree S.R X) h q ob) :
    (∃ N q'', ob = .exit ∅ N z h q'' ∧ E.Moves h D q N q'') ∨ E.Idle h D q ob := by
  cases ob with
  | exit B N x h' q'' =>
    obtain ⟨hB, hx, hh⟩ := AExits.of_ret hs
    rw [hB, hx, hh]
    exact Or.inl ⟨N, q'', rfl, AExits.proof_moves_of_ret hs⟩
  | cover q' =>
    obtain ⟨B, N, c', h', r⟩ := aCovers_iff.1 hs
    exact Or.inr ⟨N, r.proof_moves_of_ret.2.2.2⟩
  | div q' =>
    obtain ⟨B, N, c', h', r, hd⟩ := aDivAt_iff.1 hs
    rw [r.proof_moves_of_ret.2.1] at hd
    exact (ADiv.not_ret hd).elim
  | inf => exact Or.inr (AInfs.proof_ret_inf hs)

theorem Step.proof_of_op_bind {a : S.Act} {k : S.R a → Tree S.R X} {w w' : W} {B : Finset 𝔸}
    {c' : Tree S.R X} (hs : M.Step (Tree.bind (Tree.op a) k) w B c' w') :
    ∃ x, c' = k x ∧ M.Step (Tree.op a) w B (Tree.ret x) w' := by
  rw [← Tree.node_eq_bind] at hs
  obtain ⟨a', κ, O, b, hc, hstep, hmem, hsub, hav, hdw, rfl⟩ := hs
  have ha : a = a' := Tree.node_act_inj hc
  subst ha
  have hκ : k = κ := Tree.node_inj hc
  subst hκ
  obtain ⟨s, hs, hds⟩ := hav
  exact ⟨b, rfl, step_op_iff.2 ⟨O, b, hstep, hmem, hsub,
    hds.mono_right (supp_subset (Tree.supports_node_act hs)), hdw, rfl⟩⟩

theorem ARuns.proof_of_op_bind {a : S.Act} {k : S.R a → Tree S.R X} {D : Finset 𝔸}
    {c c' : Tree S.R X} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸}
    (r : M.ARuns E D c h q B N c' h' q') : c = Tree.bind (Tree.op a) k →
    (c' = Tree.bind (Tree.op a) k ∧ h' = h ∧ B = ∅ ∧ E.Moves h D q N q') ∨
    ∃ N₀ q₀ w w' B₁ x h₁ B₂ N₂, E.Moves h D q N₀ q₀ ∧ Join h (E.frame q₀) w ∧
      M.Step (Tree.op a) w B₁ (Tree.ret x) w' ∧ Join h₁ (E.frame q₀) w' ∧ Disjoint B₁ (D ∪ N₀) ∧
      M.ARuns E (D ∪ N₀ ∪ B₁) (k x) h₁ q₀ B₂ N₂ c' h' q' ∧ B = B₁ ∪ B₂ ∧ N = N₀ ∪ N₂ := by
  induction r with
  | refl D c h q => exact fun hc => Or.inl ⟨hc, rfl, rfl, Env.Moves.refl _ _⟩
  | @step D c c₁ c'' h h₁ w w' h'' q q'' B B' N hj hs hj' hd r _ =>
    intro hc
    subst hc
    obtain ⟨b, rfl, hs'⟩ := hs.proof_of_op_bind
    refine Or.inr ⟨∅, q, w, w', B, b, h₁, B', N, Env.Moves.refl _ _, hj, hs', hj', ?_, ?_, rfl,
      (Finset.empty_union _).symm⟩
    · rwa [Finset.union_empty]
    · rwa [Finset.union_empty]
  | @move D c c'' h w h'' q q' q'' B N N' acc hm hj hd hdh _ ih =>
    intro hc
    rcases ih hc with ⟨hc', hh, hB, m⟩ |
      ⟨N₀, q₀, w₀, w₀', B₁, b, h₁, B₂, N₂, m, hj₀, hs, hj₀', hB, r', rfl, rfl⟩
    · exact Or.inl ⟨hc', hh, hB, Env.Moves.move hm hj hd hdh m⟩
    · refine Or.inr ⟨N ∪ N₀, q₀, w₀, w₀', B₁, b, h₁, B₂, N₂, Env.Moves.move hm hj hd hdh m, hj₀,
        hs, hj₀', ?_, ?_, rfl, (Finset.union_assoc _ _ _).symm⟩
      · rwa [← Finset.union_assoc]
      · rwa [← Finset.union_assoc D]

theorem AExits.proof_of_op_bind {a : S.Act} {k : S.R a → Tree S.R X} {D : Finset 𝔸} {c : Tree S.R X}
    {h h₂ : W} {q q₂ : E.Q} {B N : Finset 𝔸} {z : X} (e : M.AExits E D c h q B N z h₂ q₂) :
    c = Tree.bind (Tree.op a) k →
    ∃ N₀ q₀ w w' B₁ x h₁ B₂ N₂, E.Moves h D q N₀ q₀ ∧ Join h (E.frame q₀) w ∧
      M.Step (Tree.op a) w B₁ (Tree.ret x) w' ∧ Join h₁ (E.frame q₀) w' ∧ Disjoint B₁ (D ∪ N₀) ∧
      M.AExits E (D ∪ N₀ ∪ B₁) (k x) h₁ q₀ B₂ N₂ z h₂ q₂ ∧ B = B₁ ∪ B₂ ∧ N = N₀ ∪ N₂ := by
  intro hc
  rcases e.runs.proof_of_op_bind hc with ⟨hc', -⟩ |
    ⟨N₀, q₀, w, w', B₁, x, h₁, B₂, N₂, m, hj, hs, hj', hB, r, hBe, hNe⟩
  · rw [← Tree.node_eq_bind] at hc'
    exact (Tree.ret_ne_node _ _ _ hc').elim
  · exact ⟨N₀, q₀, w, w', B₁, x, h₁, B₂, N₂, m, hj, hs, hj', hB, r.exits rfl, hBe, hNe⟩

theorem AShow.proof_of_op_bind {a : S.Act} {k : S.R a → Tree S.R X} {D : Finset 𝔸} {h : W} {q : E.Q}
    {ob : AOb 𝔸 W E.Q X} (hs : M.AShow E D (Tree.bind (Tree.op a) k) h q ob) :
    E.Idle h D q ob ∨ ∃ N₀ q₀ w w' B₁ x h₁ ob', E.Moves h D q N₀ q₀ ∧ Join h (E.frame q₀) w ∧
      M.Step (Tree.op a) w B₁ (Tree.ret x) w' ∧ Join h₁ (E.frame q₀) w' ∧ Disjoint B₁ (D ∪ N₀) ∧
      M.AShow E (D ∪ N₀ ∪ B₁) (k x) h₁ q₀ ob' ∧ ob = ob'.pre B₁ N₀ := by
  cases ob with
  | exit B N z h₂ q₂ =>
    obtain ⟨N₀, q₀, w, w', B₁, x, h₁, B₂, N₂, m, hj, hst, hj', hB, e', rfl, rfl⟩ :=
      AExits.proof_of_op_bind hs rfl
    exact Or.inr ⟨N₀, q₀, w, w', B₁, x, h₁, .exit B₂ N₂ z h₂ q₂, m, hj, hst, hj', hB, e', rfl⟩
  | cover q' =>
    obtain ⟨B, N, c', h', r⟩ := aCovers_iff.1 hs
    rcases r.proof_of_op_bind rfl with ⟨-, -, -, m⟩ |
      ⟨N₀, q₀, w, w', B₁, x, h₁, B₂, N₂, m, hj, hst, hj', hB, r', -, -⟩
    · exact Or.inl ⟨N, m⟩
    · exact Or.inr ⟨N₀, q₀, w, w', B₁, x, h₁, .cover q', m, hj, hst, hj', hB, r'.covers, rfl⟩
  | div q' =>
    obtain ⟨B, N, c', h', r, hd⟩ := aDivAt_iff.1 hs
    rcases r.proof_of_op_bind rfl with ⟨hc, hh, hBe, m⟩ |
      ⟨N₀, q₀, w, w', B₁, x, h₁, B₂, N₂, m, hj, hst, hj', hB, r', rfl, rfl⟩
    · rw [hc, hh, hBe, Finset.union_empty] at hd
      rcases hd.unfold with h0 | ⟨w, B₁, c₁, w', h₁, hj, hst, hj', hB, hd'⟩
      · rw [← Tree.node_eq_bind] at h0
        exact (Tree.bot_ne_node _ _ h0.symm).elim
      · obtain ⟨x, rfl, hst'⟩ := hst.proof_of_op_bind
        exact Or.inr ⟨N, q', w, w', B₁, x, h₁, .div q', m, hj, hst', hj', hB, hd'.divAt, rfl⟩
    · refine Or.inr ⟨N₀, q₀, w, w', B₁, x, h₁, .div q', m, hj, hst, hj', hB, r'.divAt ?_, rfl⟩
      have e : D ∪ N₀ ∪ B₁ ∪ B₂ ∪ N₂ = D ∪ (B₁ ∪ B₂) ∪ (N₀ ∪ N₂) := by grind
      rwa [e]
  | inf =>
    classical
    let P : Finset 𝔸 → E.Q → Prop := fun D q => ∃ N₀ q₀ w w' B₁ x h₁, E.Moves h D q N₀ q₀ ∧
      Join h (E.frame q₀) w ∧ M.Step (Tree.op a) w B₁ (Tree.ret x) w' ∧
      Join h₁ (E.frame q₀) w' ∧ Disjoint B₁ (D ∪ N₀) ∧ M.AInfs E (D ∪ N₀ ∪ B₁) (k x) h₁ q₀
    by_cases hP : P D q
    · obtain ⟨N₀, q₀, w, w', B₁, x, h₁, m, hj, hst, hj', hB, hi⟩ := hP
      exact Or.inr ⟨N₀, q₀, w, w', B₁, x, h₁, .inf, m, hj, hst, hj', hB, hi, rfl⟩
    · refine Or.inl ⟨fun D q => M.AInfs E D (Tree.bind (Tree.op a) k) h q ∧ ¬ P D q,
        ⟨hs, hP⟩, ?_⟩
      rintro D q ⟨hi, hP⟩
      obtain ⟨B, N, c₁, h₁, q₁, N₁, q₂, w, r, hm, hj, hd, hdh, hi'⟩ := hi.unfold
      rcases r.proof_of_op_bind rfl with ⟨hc, hh, hBe, m⟩ |
        ⟨N₀, q₀, w₀, w₀', B₁, x, h₀, B₂, N₂, m, hj₀, hst, hj₀', hB, r', rfl, rfl⟩
      · rw [hBe, Finset.union_empty] at hd hi'
        rw [hh] at hj hdh hi'
        rw [hc] at hi'
        refine ⟨N, q₁, N₁, q₂, w, m, hm, hj, hd, hdh, hi', ?_⟩
        rintro ⟨N₀, q₀, w₀, w₀', B₁, x, h₀, m', hj₀, hst, hj₀', hB, hi₀⟩
        refine hP ⟨N ∪ (N₁ ∪ N₀), q₀, w₀, w₀', B₁, x, h₀,
          m.proof_trans (Env.Moves.move hm hj hd hdh m'), hj₀, hst, hj₀', ?_, ?_⟩
        · have e : D ∪ (N ∪ (N₁ ∪ N₀)) = D ∪ N ∪ N₁ ∪ N₀ := by grind
          rwa [e]
        · have e : D ∪ (N ∪ (N₁ ∪ N₀)) ∪ B₁ = D ∪ N ∪ N₁ ∪ N₀ ∪ B₁ := by grind
          rwa [e]
      · refine (hP ⟨N₀, q₀, w₀, w₀', B₁, x, h₀, m, hj₀, hst, hj₀', hB,
          r'.infs (AInfs.move hm hj ?_ hdh ?_)⟩).elim
        · have e : D ∪ N₀ ∪ B₁ ∪ B₂ ∪ N₂ = D ∪ (B₁ ∪ B₂) ∪ (N₀ ∪ N₂) := by grind
          rwa [e]
        · have e : D ∪ N₀ ∪ B₁ ∪ B₂ ∪ N₂ ∪ N₁ = D ∪ (B₁ ∪ B₂) ∪ (N₀ ∪ N₂) ∪ N₁ := by grind
          rwa [e]

end Machine

end SSA
