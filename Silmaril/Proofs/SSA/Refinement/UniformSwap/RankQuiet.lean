module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankEnd

/-!
# Coherent replay beside a first segment equivalent to bottom

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {sd : Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

namespace Proofs

open Sys.MarkRank.Proofs

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {p g : Part 𝔸 W Fml}
  {a b : Tree (thrSigF 𝔸 Fml S).R Z} {d e : Z → Tree (thrSigF 𝔸 Fml S).R Y}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent) (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

section Base

variable {F : SSA.Env 𝔸 W} {x : F.Q} {a : Tree S.R Z} {h : W}
  {w : Finset 𝔸 × Tree S.R Z × W × F.Q}

theorem stationary_cut (stationary : ∀ v B c' w', ¬ M.Step a v B c' w')
    (fit : F.Fits h x) (r : (M.asys F).Reach (D, a, h, x) w) :
    w.2.1 = a ∧ w.2.2.1 = h ∧ F.Fits h w.2.2.2 := by
  induction r with
  | refl => exact ⟨rfl, rfl, fit⟩
  | tail _ edge ih =>
    rcases edge with ⟨_, _, _, _, step, _⟩ | ⟨_, _, v, _, join, _, _, _, tree, heap⟩
    · exact (stationary _ _ _ _ (ih.1 ▸ step)).elim
    · exact ⟨tree.trans ih.1, heap.trans ih.2.1, v, ih.2.1 ▸ join⟩

theorem ret_no_div (z : Z) (fit : F.Fits h x) (y : F.Q) :
    ¬ M.ADivAt F D (Tree.ret z) h x y := by
  rintro ⟨_, c, _, run, div⟩
  have eq : c = Tree.ret z := (stationary_cut (fun _ _ _ _ => M.not_step_ret) fit run).1
  exact Machine.ADiv.not_ret (eq ▸ div)

/-- If every frame reached is compatible with the original heap,
the observer can take all its moves while the replacement idles. -/
theorem idle_below (hp : supp h ⊆ D) (b : Tree S.R Z)
    (covers : ∀ y, M.ACovers F D a h x y → F.Fits h y) :
    Sys.MarkRank.Below (M.asys F) (D, a, h, x) (M.asys F) (D, b, h, x) := by
  let U := M.asys (X := Z) F
  let R := fun s t : Finset 𝔸 × Tree S.R Z × W × F.Q =>
    U.Reach (D, a, h, x) s ∧ D ⊆ t.1 ∧ t.1 ⊆ s.1 ∧ t.2 = (b, h, s.2.2.2)
  have take {s t v bit} (pair : R s t) (mv : U.move s bit v) : ∃ w, U.move t bit w ∧ R v w := by
    obtain ⟨path, base, sub, eq⟩ := pair
    have next := path.trans (.move mv)
    obtain ⟨N, _, offer, _, fresh, _, inc, _⟩ := mv
    obtain ⟨u, join⟩ := covers _ ⟨v.1, v.2.1, v.2.2.1, next⟩
    refine ⟨(t.1 ∪ N, b, h, v.2.2.2), ?_, next, base.trans Finset.subset_union_left, ?_, rfl⟩
    · unfold U Machine.asys
      dsimp only
      rw [eq]
      exact ⟨N, u, offer, join, fresh.mono_right sub, fresh.mono_right ((hp.trans base).trans sub),
        rfl, rfl, rfl⟩
    · rw [inc]
      exact Finset.union_subset_union sub (Finset.Subset.refl _)
  refine of_paths (R := R) ?_ (fun r m => take r m) ⟨.refl _, subset_rfl, subset_rfl, rfl⟩
  intro s t v
  apply Sys.reach_of
  rintro _ _ _ pair (edge | ⟨_, mv⟩)
  · have p := pair.1.trans (.step edge)
    obtain ⟨_, _, _, _, _, _, _, inc, state⟩ := edge
    exact ⟨_, .refl _, p, pair.2.1, inc.symm ▸ pair.2.2.1.trans Finset.subset_union_left,
      state.symm ▸ pair.2.2.2⟩
  · obtain ⟨_, edge, next⟩ := take pair mv
    exact ⟨_, .move edge, next⟩

end Base

include hW hE hI hsem in
/-- A covered observer state of the bottom segment still fits the
original heap. There is no possible thread end at which to resume. -/
theorem demands_bot {c c' : Tree (thrSigF 𝔸 Fml S).R Y}
    (s : Supports (↑D : Set 𝔸) c) (s' : Supports (↑D : Set 𝔸) c')
    (eq : M.AgreeNom D (Tree.cut c) ⊥ p.1) : Demands M sem Sp D c c' p := by
  intro U sub k E act T t o q st stop fit yes
  obtain ⟨z, kn, kn', ht, ht', hole, wf, hf, named, state⟩ := one_start hsem
    (s.mono (Finset.coe_subset.mpr sub)) (s'.mono (Finset.coe_subset.mpr sub)) st fit
  let src := (U, Cfg.one T t c p o, q)
  let seg := segSys M sem E t
  let full := sys M sem E
  have stay {v} (r : full.Reach src v) : seg.Reach src v ∧ v.2.1.pool.dom = {t} := by
    rcases reach_seg (t := t) r rfl with h | ⟨⟨_, _, _⟩, path, ⟨c₁, p₁, e, hit, endEq⟩, _⟩
    · exact h
    obtain ⟨_, _, _, ex, _⟩ := seg_exits hW kn ht wf path hit endEq
    obtain ⟨_, _, _, out, _⟩ := (eq.exits _ U _ sub named state hf _ _ _).mp ⟨_, _, _, ex, rfl⟩
    exact (Machine.AExits.not_bot out).elim
  have noEnd {v} (h : full.Reach src v) : ¬ v.2.1.AtEnd t := by
    rcases v with ⟨G, σ, x⟩
    rintro ⟨_, _, _, hit, endEq⟩
    obtain ⟨_, _, _, ex, _⟩ := seg_exits hW kn ht wf (stay h).1 hit endEq
    obtain ⟨_, _, _, out, _⟩ := (eq.exits _ U _ sub named state hf _ _ _).mp ⟨_, _, _, ex, rfl⟩
    exact Machine.AExits.not_bot out
  have inside : Sys.MarkRank.Below full src seg src := by
    refine of_paths (R := fun v w => full.Reach src v ∧ v = w) ?_ ?_ ⟨.refl _, rfl⟩
    · intro v w y
      apply Sys.reach_of (R := fun v w => full.Reach src v ∧ v = w)
      rintro _ _ _ ⟨r, rfl⟩ (e | ⟨_, m⟩)
      · exact ⟨_, .step (step_seg e (stay r).2 (noEnd r)).1, r.trans (.step e), rfl⟩
      · exact ⟨_, .move m, r.trans (.move m), rfl⟩
    · rintro _ _ _ ⟨r, rfl⟩ m
      exact ⟨_, m, r.trans (.move m), rfl⟩
  have base := of_sim (seg_along (M := M) hW)
    (y := (U, Tree.cut c, p.1, ((Cfg.one T t c p o).hole t p.2, q, z)))
    ⟨subset_rfl, kn, _, _, _, ht, rfl, rfl, wf⟩ k (inside k yes)
  have other := idle_below (Machine.supp_fst_sub st.part) (Tree.cut c') (fun y h => by
    obtain ⟨_, _, _, r⟩ := (eq.covers _ U _ sub named state hf y).mp h
    exact (stationary_cut (F := E.seg S sem) (x := ((Cfg.one T t c p o).hole t p.2, q, z)) (fun _ _ _ _ => M.not_step_bot) hf r).2.2) k base
  rw [← hole] at wf other
  exact of_sim (along_seg (t := t) hW hE hI hsem st.env) (alongRel_start kn' ht' wf hf) k other

end Proofs

end SSA.Pool.UniformSwap
