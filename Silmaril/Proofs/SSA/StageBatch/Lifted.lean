module

public import Silmaril.SSA.StageBatch.Defs
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong4.Thms

/-! Independent batching proofs for Neel Krishnaswami's *ssa-v2*, §4.15(f).
See `docs/ssa/ssa-v2/comparisons/stage-batch.md`. -/

public section

universe u

namespace SSA.Pool.StageBatch.Proofs

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}

private abbrev Mapped (l : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (r : Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  l = Tree.bind r (fun y => Tree.ret (Sum.inl y))

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem mapped_head {l : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {r : Tree (thrSigF 𝔸 Fml S).R Y} (h : Mapped l r) (hn : l ≠ ⊥) :
    Head Mapped InlRel l r := by
  unfold Mapped at h
  subst l
  rcases Tree.cases r with rfl | ⟨y, rfl⟩ | ⟨k, f, rfl⟩
  · exact (hn (Tree.bot_bind _)).elim
  · rw [Tree.ret_bind]
    exact .ret rfl
  · rw [Tree.bind_node]
    exact .node fun _ => rfl

variable {H : Env 𝔸 W Fml (Y ⊕ A)} {x : H.Q}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
theorem lifted_out {v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × H.Q}
    (hr : (sys M sem H).Reach (D, Cfg.one T t (Tree.dagger (Tree.lift c) a) p o, x) v)
    (s : 𝔸) (b : A) (r : Part 𝔸 W Fml) : v.2.1.out.val s ≠ some (Sum.inr b, r) := by
  have h : ∃ ρ : Cfg 𝔸 S W Fml Y, PRel Mapped InlRel v.2.1 ρ := by
    induction hr with
    | refl => exact ⟨_, prel_singleD16 T t p o (Tree.dagger_lift c a)⟩
    | tail _ tr ih =>
      obtain ⟨ρ, hρ⟩ := ih
      rcases tr with hs | ⟨_, hm⟩
      · cases hs with
        | mk _ step _ =>
          obtain ⟨ρ', _, hρ'⟩ := Step.rel hρ step (by
            intro w w' g hw hw' hn
            obtain ⟨u, hu, e⟩ := hρ.thr hw
            cases hu.symm.trans hw'
            exact mapped_head e hn)
          exact ⟨ρ', hρ'⟩
      · cases hm with
        | mk _ _ mv _ _ =>
          obtain ⟨_, ρ', _, hρ', _⟩ := Move.rel hρ mv
          exact ⟨ρ', hρ'⟩
  intro ho
  obtain ⟨_, hρ⟩ := h
  obtain ⟨_, _, e, _⟩ := hρ.out.left ho
  cases e

end SSA.Pool.StageBatch.Proofs
