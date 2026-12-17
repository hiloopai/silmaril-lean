module

public import Silmaril.SSA.PoolTraces.History.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Thms

/-!
Krishnaswami's finite-cut theorem allows arbitrary environments, including
one tagged with a finite word. This yields its literal-history version
without any action of permutations on the tags.
-/

public section

namespace SSA.RunEffects.DetLoop.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F W X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {E : Pool.Env A W F Y}
  {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {c : X → Tree (thrSigF A F S).R (Y ⊕ X)} {x : X}

open Pool.PoolTraces.History

private def tagged (E : Pool.Env A W F Y) : Pool.Env A W F Y where
  Q := E.Q × List (Event E)
  part r := E.part r.1
  move r B N l m s := E.move r.1 B N l m s.1 ∧ s.2 = r.2 ++ [⟨r.1, B, l, m, s.1⟩]

private theorem tag {u v : Finset A × Cfg A S W F Y × E.Q} {w : List (Event E)}
    (path : Along M sem E w u v) :
    (sys M sem (tagged E)).Reach (u.1, u.2.1, u.2.2, []) (v.1, v.2.1, v.2.2, w) := by
  induction path with
  | refl => exact .refl _
  | step _ st ih =>
    cases st with
    | mk fit act fresh => exact ih.trans (.step (.mk fit act fresh))
  | move e _ mv ih =>
    cases mv with
    | mk fit ev act fit' fresh =>
      exact ih.trans (.move (b := e.mark) (.mk fit ⟨ev.1, congrArg (fun f => _ ++ [f]) ev.2⟩ act fit' fresh))

private theorem untag {u v : Finset A × Cfg A S W F Y × (tagged E).Q}
    (path : (sys M sem (tagged E)).Reach u v) (init : u.2.2.2 = []) :
    Along M sem E v.2.2.2 (u.1, u.2.1, u.2.2.1) (v.1, v.2.1, v.2.2.1) := by
  induction path with
  | refl => rw [init]; exact .refl _
  | tail _ tr ih =>
    rcases tr with st | ⟨m, mv⟩
    · cases st with
      | mk fit act fresh => exact ih.step (.mk fit act fresh)
    · cases mv with
      | mk fit ev act fit' fresh =>
        dsimp only
        rw [ev.2]
        exact ih.move _ (.mk fit ⟨ev.1, rfl⟩ act fit' fresh)

theorem cut_word (d : X → Tree (thrSigF A F S).R Y) {w : List (Event E)}
    {K : Finset A} {σ : Cfg A S W F Y} {r : E.Q}
    (path : Along M sem E w (D, Cfg.one T t (Tree.dagger c x) p o, q) (K, σ, r)) :
    ∃ n τ, Along M sem E w (D, Cfg.one T t (Tree.cutOff c d n x) p o, q) (K, τ, r) ∧
      (σ.pool.dom = ∅ → τ = σ) := by
  obtain ⟨n, τ, hr, eq⟩ := cut_reach_one d (tag path)
  exact ⟨n, τ, untag hr rfl, eq⟩

end SSA.RunEffects.DetLoop.Proofs
