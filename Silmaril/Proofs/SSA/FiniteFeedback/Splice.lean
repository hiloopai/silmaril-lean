module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms

/-!
# Splicing a finite exit beside an open environment

New proofs using Neel Krishnaswami's pool semantics (*ssa-v2*,
`lean/SSA/Thread/{PoolUnframe,PoolSync,PoolLoopCong}.lean`).
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.FiniteFeedback.Proofs

open Nom Pool SepAlg
open scoped ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {E : Env 𝔸 W Fml Y}

private theorem stays {t : 𝔸} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (run : (sys M sem E).Reach v v') (id : t ∈ v.1)
    {a : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (here : v.2.1.pool.val t = some (a, p))
    (safe : M.SafeD sem (fun _ => ∅) (fun _ => ∅) v.1 a p) : t ∈ v'.2.1.pool.dom := by
  induction run using Relation.ReflTransGen.head_induction_on generalizing a p with
  | refl => exact FMap.mem_dom_of_eq_some here
  | head tr _ ih =>
    rcases tr with step | ⟨_, move⟩
    · cases step with
      | @mk D σ τ q s B N z fit step fresh =>
        have grow : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
        have disj := fresh.mono_right (Finset.subset_union_left (s₁ := D))
        by_cases self : t = s
        · subst s
          have step' : Step M sem (σ.setThr t a p) (E.part q) t B N τ := by
            rw [Cfg.setThr_self here]
            exact step
          obtain ⟨ρ, b, p', pf, _, atB, eqPart, eqPool, safe'⟩ :=
            step'.unframe here (join_emp p) (join_emp _) fit safe disj
              safe.unfold.ret safe.unfold.stop
          rw [join_func eqPart (join_emp p'), Cfg.setThr_self atB] at eqPool
          subst ρ
          exact ih (grow id) atB (safe'.weaken Finset.subset_union_left
            (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
        · have notFresh : t ∉ B := fun ht => Finset.disjoint_left.mp disj ht id
          exact ih (grow id) ((step.pool_val_other self notFresh).trans here)
            (safe.weaken grow (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
    · cases move with
      | @mk D σ τ q q' B N l z _ _ mv _ _ =>
        have grow : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
        exact ih (grow id) ((congrArg (fun m => m.val t) mv.ids.1).trans here)
          (safe.weaken grow (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))

variable {D : Finset 𝔸} {tbl : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
  {q q' : E.Q} {p : Part 𝔸 W Fml} {σf : Cfg 𝔸 S W Fml Y}

theorem ends_replace [MulAction (FinPerm 𝔸) E.Q]
    {b : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    (d' : X → Tree (thrSigF 𝔸 Fml S).R Y)
    {Q : Finset 𝔸 → Set ((Y ⊕ X) × Part 𝔸 W Fml)}
    (w1 : NomSepAlg.W1 𝔸 W) (mq : Monotone Q) (start : Start E D tbl t p o q)
    (fit : Fits sem (Cfg.one tbl t (Tree.bind b (Sum.elim Tree.ret d)) p o) (E.part q))
    (hb : M.SafeD sem Q (fun _ => ∅) D b p)
    (hd : M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind b (Sum.elim Tree.ret d)) p)
    (never : ∀ D' x r, D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (Sum.inr x, r) ∈ Q D' → M.SafeD sem (fun _ => ∅) (fun _ => ∅) D' (d x) r)
    (ends : Ends M sem E D (Cfg.one tbl t (Tree.bind b (Sum.elim Tree.ret d)) p o) q σf q') :
    Ends M sem E D (Cfg.one tbl t (Tree.bind b (Sum.elim Tree.ret d')) p o) q σf q' := by
  obtain ⟨empty, Df, run⟩ := ends
  let J := fun D' => {e : X × Part 𝔸 W Fml | D ⊆ D' ∧
    Supports (↑D' : Set 𝔸) (Tree.ret e.1 : Tree (thrSigF 𝔸 Fml S).R X) ∧ (Sum.inr e.1, e.2) ∈ Q D'}
  have mono : Monotone J := fun _ _ h _ hx =>
    ⟨hx.1.trans h, hx.2.1.mono (Finset.coe_subset.mpr h), mq h hx.2.2⟩
  have avoid : ∀ u v, SyncSt M sem E d d' t J (fun _ => ∅) True u v →
      (sys M sem E).Reach u (Df, σf, q') → False := by
    rintro _ _ ⟨sync, _, id, _, hit⟩ more
    obtain ⟨x, r, e⟩ := hit.mp trivial
    obtain ⟨_, dom, sup, mem⟩ := sync.no_inr e
    obtain ⟨a, here, eq⟩ := sync.left.thr e
    rw [Bnd, Tree.ret_bind] at eq
    rw [eq] at here
    have live := stays more id here (never _ _ _ dom sup mem)
    change t ∈ σf.pool.dom at live
    exact Finset.notMem_empty t (empty ▸ live)
  have sync := Sync.one (d' := d') hb hd (stopOk_empty o) fit
  have known := start.known hd.supports
  have off : ¬ ∃ x r, (Cfg.one tbl t b p o).pool.val t = some (Tree.ret (Sum.inr x), r) :=
    fun hit => avoid _ _ (.mk sync known start.id (fun _ => stopOk_empty _) (iff_true_intro hit).symm) run
  rcases (sync_until (E := E) (Sp := fun _ => ∅) w1 (fun _ _ h => mono h)).reach
      (.mk sync known start.id (fun _ => stopOk_empty _) (iff_of_false id off)) run with
    ⟨_, hr, h⟩ | ⟨_, _, _, hit, more⟩
  · cases h with
    | mk sync _ _ _ _ =>
      rw [sync.eq_of_empty empty] at hr
      exact ⟨empty, Df, hr⟩
  · exact (avoid _ _ hit more).elim

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem cut_after_prefix (c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X))
    (d : X → Tree (thrSigF 𝔸 Fml S).R Y) (a : Tree (thrSigF 𝔸 Fml S).R X) {Df : Finset 𝔸}
    (run : (sys M sem E).Reach (D, Cfg.one tbl t (Tree.bind a (Tree.dagger c)) p o, q) (Df, σf, q'))
    (empty : σf.pool.dom = ∅) :
    ∃ n : ℕ, ∀ m ≥ n, (sys M sem E).Reach
      (D, Cfg.one tbl t (Tree.bind a (Tree.cutOff c d m)) p o, q) (Df, σf, q') := by
  let b := Tree.bind a fun x => Tree.ret (Sum.inr x : Y ⊕ X)
  have tag (k : X → Tree (thrSigF 𝔸 Fml S).R Y) : Tree.bind a k = Tree.bind b (Sum.elim Tree.ret k) := by
    simp only [b, Tree.bind_assoc, Tree.ret_bind, Sum.elim_inr]
  let σ₀ := Cfg.one tbl t b p o
  obtain ⟨n, repl⟩ := cut_reach (c := c) d run σ₀
    ⟨rfl, rfl, MRel.single t ⟨tag _, rfl⟩, MRel.empty, rfl⟩
  refine ⟨n, fun m ge => ?_⟩
  obtain ⟨τ, _, path, left, right⟩ := repl (Cfg.one tbl t (Tree.bind a (Tree.cutOff c d m)) p o)
    ⟨rfl, rfl, MRel.single t ⟨⟨m, ge, tag _⟩, rfl⟩, MRel.empty, rfl⟩
  rw [left.eq_of_empty right empty] at path
  exact path

end SSA.FiniteFeedback.Proofs
