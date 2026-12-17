module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankMaximum

/-!
# Commuting a marked observer move with a private instruction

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

variable {T : Tbl 𝔸 W Fml} {o : Option Fml} {i : S.Kind} {a₀ : S.Arg i}
  {f : (thrSigF 𝔸 Fml S).R ⟨.inl i, a₀⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
  {bit : Bool} {x y : LiveState S E}
  (loc : M.LocalAct ⟨i, a₀⟩)
  (kn : Known E D (Cfg.one T t (Tree.node ⟨.inl i, a₀⟩ f) p o) q)
  (gd : GoodRev M sem D (Cfg.one T t (Tree.node ⟨.inl i, a₀⟩ f) p o) (E.part q))

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem local_out {B z e b w h} (safe : M.SafeDRev sem (fun _ => Set.univ) Sp D
    (Tree.node ⟨.inl i, a₀⟩ f) p) (split : Join p e z) (act : M.ActStep ⟨i, a₀⟩ z.1 B b w)
    (after : Join h e.1 w) (dis : Disjoint B D) : M.LOut i a₀ p.1 B b h := by
  have sub : supp a₀ ⊆ D := supp_subset (Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := .inl i) safe.supports)
  exact ⟨(safe.unfold.base i a₀ f rfl _ _ (join_emp _)).1, dis.mono_right sub,
    _, _, _, split.1, act, after⟩

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem move_one_tree {c : Tree (thrSigF 𝔸 Fml S).R Y} {l σ' g'}
    (mv : Move sem (Cfg.one T t c p o) g l σ' g') :
    ∃ T', σ' = Cfg.one T' t c p o ∧
      ∀ (c' : Tree (thrSigF 𝔸 Fml S).R Y) p', Move sem (Cfg.one T t c' p' o) g l (Cfg.one T' t c' p' o) g' := by
  cases mv with
  | quiet eq => exact ⟨_, rfl, fun _ _ => .quiet eq⟩
  | node h dis => exact ⟨_, rfl, fun _ _ => .node h dis⟩
  | cont hit _ _ => cases hit

include hW hE hI hsem loc kn gd in
/-- Use the very same outcome that was available after the move.
Its new names avoid the earlier observer allocation too. -/
theorem commute_base
    (mv : (sys M sem E).move (D, Cfg.one T t (Tree.node ⟨.inl i, a₀⟩ f) p o, q) bit x)
    (late : SStep M sem E t x y) :
    ∃ v w, SStep M sem E t (D, Cfg.one T t (Tree.node ⟨.inl i, a₀⟩ f) p o, q) v ∧
      (sys M sem E).move v bit w ∧ Sys.MarkRank.Below (sys M sem E) y (sys M sem E) w := by
  have kY := (kn.move mv).step hW late.step
  have gY := late.step.goodRev (mv.goodRev gd)
  cases mv with
  | @mk _ _ σ' _ q' B N l z fit offer action post fresh =>
    obtain ⟨T', rfl, move⟩ := move_one_tree action
    obtain ⟨z', e, A, b, r, h, _, _, split, act, after, apart, rfl⟩ :=
      late.inv (FMap.val_single_self ..)
    have dis : Disjoint A (D ∪ N) :=
      apart.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
    have ht := gd.safe t _ _ (FMap.val_single_self ..)
    have out := local_out ht split act after (dis.mono_right Finset.subset_union_left)
    obtain ⟨G, step, _, bound, _⟩ := SStep.front hW hI hsem loc kn fit (FMap.val_single_self ..)
      out (dis.mono_right Finset.subset_union_left)
    rw [Cfg.one_setThr'] at step kY gY ⊢
    have kG := kn.step hW step.step
    obtain ⟨u, wf⟩ := (step.step.goodRev gd).fits
    have off : Disjoint B (G ∪ supp u.1) := by
      rw [Finset.union_eq_left.mpr (kG.whole_sub hsem wf)]
      apply Disjoint.mono_right bound
      exact Finset.disjoint_union_right.mpr ⟨fresh.mono_right Finset.subset_union_left,
        (dis.mono_right ((kn.env.known _ _ _ _ _ _ offer).trans Finset.subset_union_right)).symm⟩
    exact ⟨_, _, step, .mk wf offer (move _ _) gY.fits off, known_below hW hE hsem kY _⟩

end Proofs

end SSA.Pool.UniformSwap
