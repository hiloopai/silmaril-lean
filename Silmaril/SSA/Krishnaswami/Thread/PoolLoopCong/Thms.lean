module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLoopCong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- Rounds that do nothing are rounds. -/
theorem rounds_silent {c : X → Tree R (Y ⊕ X)} {x x' : X} (h : Silent c x x') :
    ∃ ℓ : ℕ, ∀ m, rounds c (ℓ + m) x = rounds c m x' :=
  proof_rounds_silent h

/-- The loop cut off after `n + 1` rounds is a round, and then the loop cut off after `n`. -/
theorem cutOff_succ (c : X → Tree R (Y ⊕ X)) (d : X → Tree R Y) (n : ℕ) (x : X) :
    cutOff c d (n + 1) x = bind (c x) (Sum.elim ret (cutOff c d n)) :=
  proof_cutOff_succ c d n x

/-- The loop cut off, and then the loop, is the loop. -/
theorem dagger_cutOff (c : X → Tree R (Y ⊕ X)) (n : ℕ) (x : X) :
    cutOff c (dagger c) n x = dagger c x :=
  (dagger_rounds c n x).symm

/-- **The rounds that do nothing.**  A tree `a` that goes on with the loop, and is not `⊥`, is a tree
`a'` that goes on with the loop, and is not `⊥` and not at a result on the right: `a'` is `a` after `j`
rounds that do nothing.  So `a` that goes on with the loop cut off after `j + m` rounds is `a'` that goes
on with the loop cut off after `m`. -/
theorem dagger_norm {c : X → Tree R (Y ⊕ X)} (a : Tree R (Y ⊕ X))
    (h : bind a (Sum.elim ret (dagger c)) ≠ ⊥) :
    ∃ (j : ℕ) (a' : Tree R (Y ⊕ X)), a' ≠ ⊥ ∧ (∀ z, a' ≠ ret (Sum.inr z)) ∧
      bind a' (Sum.elim ret (dagger c)) = bind a (Sum.elim ret (dagger c)) ∧
      ∀ (d : X → Tree R Y) (m : ℕ),
        bind a (Sum.elim ret (cutOff c d (j + m))) = bind a' (Sum.elim ret (cutOff c d m)) :=
  proof_dagger_norm a h

end Tree

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
/-- A tree that is not `⊥` and not a result on the right has the root of the tree that goes on
with the loop cut off. -/
theorem head_cutGE {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {d : A → Tree (thrSigF 𝔸 Fml S).R Y} {n m : ℕ} {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (ha : a ≠ ⊥) (hr : ∀ z, a ≠ Tree.ret (Sum.inr z)) (hm : n ≤ m) :
    Head (CutGE c d n) InlRel a (Tree.bind a (Sum.elim Tree.ret (Tree.cutOff c d m))) :=
  proof_head_cutGE ha hr hm

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- Two pools that go on after the same pool, and have no thread, are the same. -/
theorem PRel.eq_of_empty
    {Rt Rt' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A) → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A)} {σ τ : Cfg 𝔸 S W Fml Y} (h : PRel Rt InlRel σ₀ σ)
    (h' : PRel Rt' InlRel σ₀ τ) (he : σ.pool.dom = ∅) : τ = σ :=
  PRel.proof_eq_of_empty h h' he

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- A thread that takes a step is not at `⊥`. -/
theorem Step.ne_bot {σ σ' : Cfg 𝔸 S W Fml Y} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') {x : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hx : σ.pool.val s = some (x, p)) : x ≠ ⊥ :=
  Step.proof_ne_bot h hx

variable {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- **A finite run of a pool whose threads go on with the loop is a run of the pool whose
threads go on with the loop cut off.**  The pool `σ₀` is the pool before the loop: its threads return
on the left, and go on with the loop of `c` on the right.  There is `n` such that every pool `τ` whose
threads go on with the loop cut off after `n` rounds or more, and then with any `d`, has the run:
to the same names and the same state of the environment, and to a pool that again is one pool
before the loop, followed by the loop cut off. -/
theorem cut_reach {E : Env 𝔸 W Fml Y} (d : A → Tree (thrSigF 𝔸 Fml S).R Y)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') :
    ∀ σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A), PRel (Bnd (Tree.dagger c)) InlRel σ₀ u.2.1 →
      ∃ n : ℕ, ∀ τ : Cfg 𝔸 S W Fml Y, PRel (CutGE c d n) InlRel σ₀ τ →
        ∃ (τ' : Cfg 𝔸 S W Fml Y) (σ₀' : Cfg 𝔸 S W Fml (Y ⊕ A)),
          (sys M sem E).Reach (u.1, τ, u.2.2) (u'.1, τ', u'.2.2) ∧
          PRel (Bnd (Tree.dagger c)) InlRel σ₀' u'.2.1 ∧ PRel (CutGE c d 0) InlRel σ₀' τ' :=
  proof_cut_reach d hr

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A finite run of the pool of the one thread `c† a` is a run of the pool of the loop cut off
after some rounds, and then `d`: to the same state of the environment; and to the same pool,
if that has no thread. -/
theorem cut_reach_one {E : Env 𝔸 W Fml Y} (d : A → Tree (thrSigF 𝔸 Fml S).R Y) {D D' : Finset 𝔸}
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A} {p : Part 𝔸 W Fml} {o : Option Fml} {q q' : E.Q}
    {σ' : Cfg 𝔸 S W Fml Y}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) (D', σ', q')) :
    ∃ (n : ℕ) (τ' : Cfg 𝔸 S W Fml Y),
      (sys M sem E).Reach (D, Cfg.one T t (Tree.cutOff c d n a) p o, q) (D', τ', q') ∧
        (σ'.pool.dom = ∅ → τ' = σ') :=
  proof_cut_reach_one d hr

omit [Nominal 𝔸 A] [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- The finite half of the order. -/
theorem ShowsLeS.fin {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸}
    {b b' : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml} (h : ShowsLeS M sem Sp s b b' p) :
    ShowsFinS M sem Sp s b b' p :=
  ⟨h.ends, h.covers⟩

variable {sd : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

/-- **`n` rounds of `c`, and then the loop of `c'`, are below the loop of `c'`.**  With the hypotheses of
`Le.rounds`. -/
theorem Le.dagger_cutOff (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c a) (c' a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.cutOff c (Tree.dagger c') n a) (Tree.dagger c' a) p :=
  Le.proof_dagger_cutOff hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm

/-- **(P4), the loop: the finite runs.**  Let the bodies `c` and `c'` be safe from each part of the
invariant `J`, for `J` again where they do not exit, and let `c a ≤ c' a` at each part of `J`.  Then what the
pool of `c† a` shows by a finite run, the pool of `c'† a` shows, at each part of `J`: the clauses `ends` and
`covers` of `c† a ≤ c'† a`. -/
theorem showsFin_dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p :=
  proof_showsFin_dagger hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm

/-- **(P4), the loop: the finite runs, for `≃`.**  If `c a ≃ c' a` at each part of `J`, the pools of `c† a` and of
`c'† a` show the same by finite runs. -/
theorem showsFin_dagger_equiv (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Equiv M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p ∧
      ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c' a) (Tree.dagger c a) p :=
  proof_showsFin_dagger_equiv hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm

end Pool

end SSA
