module

public import Silmaril.SSA.StageBatch.Defs
import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms
import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong4.Defs
import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms
import Silmaril.Proofs.SSA.StageBatch.Lifted

/-! Independent batching proofs for Neel Krishnaswami's *ssa-v2*, §4.15(f).
See `docs/ssa/ssa-v2/comparisons/stage-batch.md`. -/

public section

universe u

namespace SSA.Pool.StageBatch.Proofs

open Nom SepAlg
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}

variable {E : Env 𝔸 W Fml Y} {q : E.Q} {u₁ u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

private theorem start (ht : t ∈ D) (hs : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q))
    {z : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (hz : Tree.bind z (Tree.go c) = Tree.dagger c a) :
    FRelOf sem E (Sound M sem E) (Tree.go c) (D, Cfg.one T t (Tree.dagger c a) p o, q)
      (D, Cfg.one T t z p o, (cfg0 S Y, E.part q, q)) := by
  let σ := Cfg.one T t (Tree.dagger c a) p o
  have sp : Split σ σ (cfg0 S Y) := by
    refine ⟨rfl, rfl, Mix.empty_right _, Mix.empty_right _, ?_, fun _ _ => rfl,
      Mix.empty_right _, join_emp _⟩
    intro s h
    change s ∈ (∅ : Finset 𝔸) ∪ ∅ at h
    simp at h
  refine ⟨σ, prel_singleD16 T t p o hz.symm, ?_, Finset.Subset.refl _,
    fun _ _ => Finset.subset_union_left, hs, Cfg.one_idsD16 T ht _ _ _⟩
  exact .mk sp (bigJoin_cfg0 _) hs.here.fits (Finset.Subset.refl _) (Finset.empty_subset _)

-- Specialize Krishnaswami's loop_prefix_runs to one thread. The lifted
-- output invariant replaces validity against leftPost.
private theorem prefixes (hW : NomSepAlg.W1 𝔸 W) (ht : t ∈ D)
    (hs : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ D₁ σ₁ x₁ b₁,
      (sys M sem (E.loop M sem c fun _ => False)).Reach
        (D, Cfg.one T t (Tree.rounds c m a) p o, ((cfg0 S Y, E.part q, q), false))
        (D₁, σ₁, (x₁, b₁)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, σ₁, x₁) := by
  have src := start ht hs (Tree.dagger_lift_cont c a)
  obtain ⟨⟨D₁, σ, x⟩, path, dst⟩ := (resume_split_sound hW).reach src hr
  let R := sys M sem (E.resume M sem (Tree.go c) fun _ => False)
  let v := (D, Cfg.one T t (Tree.dagger (Tree.lift c) a) p o,
    ((cfg0 S Y : Cfg 𝔸 S W Fml Y), E.part q, q))
  have reach : R.Reach v (D₁, σ, x) := reach_resume_iff.mpr path
  obtain ⟨_, gated, _, b, rfl⟩ := (gate_of_inv (M := M) (sem := sem)
    (E₀ := E.resume M sem (Tree.go c) fun _ => False) (fun _ => False)
    (I := R.Reach v) (fun _ _ h s => h.trans (.step s))
    (fun _ _ _ h k => h.trans (.move k)) (fun _ h => lifted_out h)).reach
      ⟨.refl _, false, rfl⟩ reach
  let stop := fun y : A => (Tree.ret (Sum.inr y) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
  let w : Tree (thrSigF 𝔸 Fml S).R ((Y ⊕ A) ⊕ A) := Tree.ret (Sum.inr a)
  have full : Bnd (Tree.dagger (Tree.lift c)) w (Tree.dagger (Tree.lift c) a) :=
    (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.dagger (Tree.lift c)))).symm
  obtain ⟨n, hn⟩ := cut_reach (c := Tree.lift c) (E := E.loop M sem c fun _ => False)
    stop gated _ (prel_singleD16 T t p o full)
  refine ⟨n, fun m hm => ?_⟩
  have cut : CutGE (Tree.lift c) stop n w (Tree.rounds c m a) :=
    ⟨m, hm, ((Tree.ret_bind (Sum.inr a) _).trans (Tree.cutOff_lift c m a)).symm⟩
  obtain ⟨τ, _, path', hB, hC⟩ := hn _ (prel_singleD16 T t p o cut)
  refine ⟨D₁, τ, x, b, path', dst.setPool (fun _ h => PRel.cont_of_shadow hB hC h) ?_⟩
  rw [hC.pool.dom_eq.trans hB.pool.dom_eq.symm, hC.out.dom_eq.trans hB.out.dom_eq.symm]
  exact dst.ids

-- Krishnaswami transports a marked move after prefix_runs in
-- bdry_inf_stage_runs. Only W1 and the endpoint relation enter this part.
private theorem project (hW : NomSepAlg.W1 𝔸 W) {D₁ : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)} {x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (rel : FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, σ₁, x₁)) (b : Bool)
    (hm : (sys M sem E).move u₁ true u₂) (hi : (sys M sem E).Inf u₂) :
    let G := sys M sem (E.loop M sem c fun _ => False)
    ∃ D₂ σ₂ x₂, G.move (D₁, σ₁, (x₁, b)) true (D₂, σ₂, (x₂, true)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₂ (D₂, σ₂, x₂) ∧
      G.Inf (D₂, σ₂, (x₂, true)) := by
  obtain ⟨acc, ⟨D₂, σ₂, x₂⟩, move, flag, dst⟩ := (resume_split_sound hW).move _ _ _ _ rel hm
  obtain rfl : acc = true := flag rfl
  have tick := gate_m (M := M) (sem := sem) (d := Tree.go c) (F := fun _ : E.Q => False)
    (ok := fun _ => False) b move
  rw [Bool.or_true] at tick
  have rest : (sys M sem (E.resume M sem (Tree.go c) fun _ => False)).Inf (D₂, σ₂, x₂) :=
    inf_resume_iff.mpr (Sys3.inf_apart_false_iff.mpr ((resume_split_sound hW).inf dst hi))
  exact ⟨D₂, σ₂, x₂, tick, dst, (gate_open _).inf rfl rest⟩

theorem immediate (hW : NomSepAlg.W1 𝔸 W) (ht : t ∈ D)
    (hs : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q))
    (hm : (sys M sem E).move (D, Cfg.one T t (Tree.dagger c a) p o, q) true u₂)
    (hi : (sys M sem E).Inf u₂) (m : ℕ) :
    let G := sys M sem (E.loop M sem c fun _ => False)
    ∃ D₂ σ₂ x₂,
      G.move (D, Cfg.one T t (Tree.rounds c m a) p o, ((cfg0 S Y, E.part q, q), false))
        true (D₂, σ₂, (x₂, true)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₂ (D₂, σ₂, x₂) ∧
      G.Inf (D₂, σ₂, (x₂, true)) := by
  exact project hW (start ht hs (Tree.rounds_go c m a)) false hm hi

theorem marked_prefix (hW : NomSepAlg.W1 𝔸 W) (ht : t ∈ D)
    (hs : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) u₁)
    (hm : (sys M sem E).move u₁ true u₂) (hi : (sys M sem E).Inf u₂) :
    let G := sys M sem (E.loop M sem c fun _ => False)
    ∃ n : ℕ, 0 < n ∧ ∀ m, n ≤ m → ∃ D₁ σ₁ x₁ b D₂ σ₂ x₂,
      G.Reach (D, Cfg.one T t (Tree.rounds c m a) p o, ((cfg0 S Y, E.part q, q), false))
        (D₁, σ₁, (x₁, b)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, σ₁, x₁) ∧
      G.move (D₁, σ₁, (x₁, b)) true (D₂, σ₂, (x₂, true)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₂ (D₂, σ₂, x₂) ∧
      G.Inf (D₂, σ₂, (x₂, true)) := by
  obtain ⟨n, hn⟩ := prefixes hW ht hs hr
  refine ⟨max 1 n, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), fun m h => ?_⟩
  obtain ⟨D₁, σ₁, x₁, b, path, rel⟩ := hn m ((le_max_right _ _).trans h)
  obtain ⟨D₂, σ₂, x₂, tick, dst, rest⟩ := project hW rel b hm hi
  exact ⟨D₁, σ₁, x₁, b, D₂, σ₂, x₂, path, rel, tick, dst, rest⟩

theorem eventually_inf (hW : NomSepAlg.W1 𝔸 W) (ht : t ∈ D)
    (hs : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q))
    (hi : (sys M sem E).Inf (D, Cfg.one T t (Tree.dagger c a) p o, q)) :
    ∃ n : ℕ, 0 < n ∧ ∀ m, n ≤ m →
      (sys M sem (E.loop M sem c fun _ => False)).Inf
        (D, Cfg.one T t (Tree.rounds c m a) p o, ((cfg0 S Y, E.part q, q), false)) := by
  obtain ⟨_, _, path, tick, rest⟩ := hi.unfold
  obtain ⟨n, hpos, hn⟩ := marked_prefix hW ht hs path tick rest
  refine ⟨n, hpos, fun m h => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, pre, _, mark, _, tail⟩ := hn m h
  exact .of_reach pre (.of_move mark tail)

end SSA.Pool.StageBatch.Proofs
