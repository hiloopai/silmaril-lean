module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankAdvance

/-!
# Keeping the whole demand until the first segment ends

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

variable (branch : LocalDivergence.FiniteBranching M sem Y)
  (localAct : ∀ a, M.LocalAct a) (nb : ∀ a w, M.step a w ≠ some ∅)
  {T : Tbl 𝔸 W Fml} {o : Option Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R Y}

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 Y] [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem base_seg {x y : LiveState S E} (h : SStep M sem E t x y) :
    (segSys M sem E t).step x y := by
  cases h with
  | mk fit ht side split act after fresh =>
    exact ⟨_, _, _, _, _, _, _, ht, fit, Step.base ht side split act after, fresh, rfl, rfl⟩

include hW hM hE hI hsem branch localAct nb in
theorem reach_end_test (kn : Known E D (Cfg.one T t c p o) q)
    (good : GoodRev M sem D (Cfg.one T t c p o) (E.part q))
    (nd : ¬ (segSys M sem E t).Div (D, Cfg.one T t c p o, q))
    (k : Test.{u}) (yes : Pass (sys M sem E) k (D, Cfg.one T t c p o, q)) :
    ∃ y, (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) y ∧
      y.2.1.AtEnd t ∧ Pass (sys M sem E) k y := by
  by_contra bad
  let P := fun y : LiveState S E => (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) y ∧
    Known E y.1 y.2.1 y.2.2 ∧ GoodRev M sem y.1 y.2.1 (E.part y.2.2) ∧
    Pass (sys M sem E) k y ∧ ∃ v r, y.2.1 = Cfg.one T t v r o
  refine nd ⟨P, ⟨.refl _, kn, good, yes, c, p, rfl⟩, ?_⟩
  rintro ⟨G, σ, e⟩ ⟨path, names, ok, pass, v, r, rfl⟩
  rcases Tree.cases v with rfl | ⟨z, rfl⟩ | ⟨⟨j | j, a⟩, f, rfl⟩
  · exact .inl ⟨_, FMap.val_single_self ..⟩
  · exact (bad ⟨_, path, ⟨_, _, _, FMap.val_single_self .., Tree.cut_ret _⟩, pass⟩).elim
  · obtain ⟨w, edge, next⟩ := advance_one_test hW hM hE hI hsem (localAct _) names ok branch
      (fun _ _ _ => nb _ _) k pass
    refine .inr ⟨w, base_seg edge, path.trans (.step (base_seg edge)), names.step hW edge.step,
      edge.step.goodRev ok, next, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := edge.inv (FMap.val_single_self ..)
    exact ⟨_, _, Cfg.one_setThr' ..⟩
  · exact (bad ⟨_, path, ⟨_, _, _, FMap.val_single_self .., Tree.cut_thr j a f⟩, pass⟩).elim

include hW hM hE hI hsem branch localAct nb in
theorem demands_of_end (s : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (s' : M.SafeDRev sem (fun _ => Set.univ) Sp D c' p)
    (eq : M.AgreeNom D (Tree.cut c) (Tree.cut c') p.1)
    (nd : ∀ (F : SSA.Env 𝔸 W) [MulAction (FinPerm 𝔸) F.Q] U q, D ⊆ U →
      F.Named U → Supports (↑U : Set 𝔸) q → F.Fits p.1 q → ∀ x, ¬ M.ADivAt F U (Tree.cut c) p.1 q x) :
    Demands M sem Sp D c c' p := by
  intro U sub k E act T t o q st stop fit yes
  obtain ⟨_, kn, kn', ht, ht', hole, wf, hf, named, state⟩ := one_start hsem
    (s.supports.mono (Finset.coe_subset.mpr sub)) (s'.supports.mono (Finset.coe_subset.mpr sub)) st fit
  have fin : ¬ (segSys M sem E t).Div (U, Cfg.one T t c p o, q) := by
    intro h
    obtain ⟨_, _, div⟩ := seg_divAt hW kn ht wf (.refl _) h
    exact nd _ U _ sub named state hf _ div
  obtain ⟨v, path, done, pass⟩ := reach_end_test hW hM hE hI hsem branch localAct nb kn
    (good_one_of_safeDRev s sub stop fit) fin k yes
  obtain ⟨π, G, fix, inc, known, r⟩ := end_catch hW hE hI hsem kn ht kn' ht' hole wf hf
    (fun N x a => (eq.exits _ U _ sub named state hf N x a).mp) path done
  apply pre k r
  exact of_sim (fewer_sim (M := M) (sem := sem) (E := E))
    (y := (G, π • v.2.1, π • v.2.2)) (x := (v.1.map π.toEmbedding ∪ G, π • v.2.1, π • v.2.2)) ⟨Finset.subset_union_right, rfl⟩ k
    (of_sim (more_sim hW hE hsem kn.env G) ⟨inc, known, π, fix, rfl⟩ k pass)

end Proofs

end SSA.Pool.UniformSwap
