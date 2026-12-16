module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLoopCong3

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong3.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- The loop of `lift c` is the loop of `c`, which returns on the left. -/
theorem dagger_lift (c : X → Tree R (Y ⊕ X)) (x : X) :
    dagger (lift c) x = bind (dagger c x) fun y => ret (Sum.inl y) :=
  proof_dagger_lift c x

/-- The loop of `lift c` cut off after `n` rounds, and then a result on the right, is `n` rounds of
`c`. -/
theorem cutOff_lift (c : X → Tree R (Y ⊕ X)) (n : ℕ) (x : X) :
    cutOff (lift c) (fun x' => ret (Sum.inr x')) n x = rounds c n x :=
  proof_cutOff_lift c n x

/-- The loop of `lift c`, and then the loop of `c`, is the loop of `c`. -/
theorem dagger_lift_cont (c : X → Tree R (Y ⊕ X)) (x : X) :
    bind (dagger (lift c) x) (Sum.elim ret (dagger c)) = dagger c x :=
  proof_dagger_lift_cont c x

/-- A tree that goes on with the loop of `lift c`, or with that loop cut off, and then with the loop
of `c`: the same tree. -/
theorem lift_same (c : X → Tree R (Y ⊕ X)) (a : Tree R ((Y ⊕ X) ⊕ X)) (m : ℕ) :
    bind (bind a (Sum.elim ret (cutOff (lift c) (fun x' => ret (Sum.inr x')) m)))
        (Sum.elim ret (dagger c)) =
      bind (bind a (Sum.elim ret (dagger (lift c)))) (Sum.elim ret (dagger c)) :=
  proof_lift_same c a m

end Tree

namespace FMap

variable {𝔸 β γ : Type*}

@[simp] theorem val_mapVal (f : β → γ) (m : FMap 𝔸 β) (a : 𝔸) :
    (m.mapVal f).val a = (m.val a).map f :=
  proof_val_mapVal f m a

end FMap

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

/-- The map with `f` at each value, and the map: entry by entry. -/
theorem MRel.mapVal_left {𝔸 β γ : Type*} {r : γ → β → Prop} (f : β → γ) (m : FMap 𝔸 β)
    (hr : ∀ x, r (f x) x) : MRel r (m.mapVal f) m :=
  MRel.proof_mapVal_left f m hr

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y Z : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The pool whose threads return on the left goes on to the pool, with any `d`. -/
theorem prel_inl (d : A → Tree (thrSigF 𝔸 Fml S).R Y) (σ : Cfg 𝔸 S W Fml Y) :
    PRel (Bnd d) InlRel (Cfg.inl (A := A) σ) σ :=
  proof_prel_inl d σ

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A pool that goes on with no result has an empty outbox. -/
theorem PRel.out_empty {Rt : Tree (thrSigF 𝔸 Fml S).R Z → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {σ : Cfg 𝔸 S W Fml Z} {ρ : Cfg 𝔸 S W Fml Y} (h : PRel Rt NoRes σ ρ) : σ.out.dom = ∅ :=
  PRel.proof_out_empty h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- **The loop that returns on the left, and the loop cut off, followed by the loop.**  The pool
`σ` goes on with the loop of `Tree.lift c`, and `τ` with that loop cut off; then the pool that `σ` is
followed by the loop of `c` is the pool that `τ` is followed by it. -/
theorem PRel.cont_of_shadow {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {σ₀ : Cfg 𝔸 S W Fml ((Y ⊕ A) ⊕ A)} {σ τ : Cfg 𝔸 S W Fml (Y ⊕ A)} {ρ : Cfg 𝔸 S W Fml Y}
    (h : PRel (Bnd (Tree.dagger (Tree.lift c))) InlRel σ₀ σ)
    (h' : PRel (CutGE (Tree.lift c) (fun x : A => Tree.ret (Sum.inr x)) 0) InlRel σ₀ τ)
    (hρ : PRel (Cont (Z := Y ⊕ A) (Sum.elim Tree.ret (Tree.dagger c))) NoRes σ ρ) :
    PRel (Cont (Z := Y ⊕ A) (Sum.elim Tree.ret (Tree.dagger c))) NoRes τ ρ :=
  PRel.proof_cont_of_shadow h h' hρ

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A pool with its results not yet returned is one pool. -/
theorem Unret.func {P : Finset 𝔸} {σ τ τ' : Cfg 𝔸 S W Fml X} (h : Unret P σ τ)
    (h' : Unret P σ τ') : τ' = τ :=
  Unret.proof_func h h'

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A pool whose outbox has the one result of `t`, before `t` returned. -/
theorem Unret.single {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {z : X} {r : Part 𝔸 W Fml}
    (ho : σ.out.val t = some (z, r)) (hp : σ.pool.val t = none)
    (hdom : ∀ s, s ∈ σ.out.dom → s = t) :
    Unret σ.out.dom σ ((σ.dropOut t).setThr t (Tree.ret z) r) :=
  Unret.proof_single ho hp hdom

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

/-! ## Runs -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A run knows more names. -/
theorem reach_names {E : Env 𝔸 W Fml X} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach u u') : u.1 ⊆ u'.1 :=
  proof_reach_names h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- **A move of the environment beside one of two pools that go on is the move beside the
other.**  The pools `σ` and `τ` are the pool `σ₀`, whose threads go on in two ways. -/
theorem move_shadow {E : Env 𝔸 W Fml Y}
    {Rt Rt' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A) → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {acc : Bool} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {τ : Cfg 𝔸 S W Fml Y} (hm : (sys M sem E).move u acc u') (hP : PRel Rt InlRel σ₀ u.2.1)
    (hτ : PRel Rt' InlRel σ₀ τ) :
    ∃ (τ' : Cfg 𝔸 S W Fml Y) (σ₀' : Cfg 𝔸 S W Fml (Y ⊕ A)),
      (sys M sem E).move (u.1, τ, u.2.2) acc (u'.1, τ', u'.2.2) ∧
        PRel Rt InlRel σ₀' u'.2.1 ∧ PRel Rt' InlRel σ₀' τ' :=
  proof_move_shadow hm hP hτ

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem only_mono {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (s : 𝔸) (D₁ D₂ : Finset 𝔸) (hD : D₁ ⊆ D₂) :
    only t Q s D₁ ⊆ only t Q s D₂ :=
  proof_only_mono hQ s D₁ D₂ hD

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The outbox after a move is in the outbox before. -/
theorem Move.out_sub {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') {s : 𝔸} {e : X × Part 𝔸 W Fml} (ho : σ'.out.val s = some e) :
    σ.out.val s = some e :=
  Move.proof_out_sub h ho

namespace Kept

variable {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}

theorem mono (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (h : Kept M sem t Q D σ g) (hD : D ⊆ D') :
    Kept M sem t Q D' σ g :=
  proof_mono hQ h hD

/-- A step of a thread. -/
theorem step (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (h : Kept M sem t Q D σ g) {s : 𝔸}
    {B N : Finset 𝔸} (hs : Step M sem σ g s B N σ') (hd : Disjoint B D) :
    Kept M sem t Q (D ∪ N) σ' g :=
  proof_step hQ h hs hd

/-- A move of the environment. -/
theorem move (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (h : Kept M sem t Q D σ g)
    {l : MvLbl 𝔸 W Fml X} (hm : Move sem σ g l σ' g') (hfit : Fits sem σ' g') :
    Kept M sem t Q D σ' g' :=
  proof_move hQ h hm hfit

/-- A step beside an environment. -/
theorem sys_step (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) {E : Env 𝔸 W Fml X}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : Kept M sem t Q u.1 u.2.1 (E.part u.2.2))
    (hs : (sys M sem E).step u u') : Kept M sem t Q u'.1 u'.2.1 (E.part u'.2.2) :=
  proof_sys_step hQ h hs

/-- A move beside an environment. -/
theorem sys_move (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) {E : Env 𝔸 W Fml X} {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : Kept M sem t Q u.1 u.2.1 (E.part u.2.2))
    (hm : (sys M sem E).move u acc u') : Kept M sem t Q u'.1 u'.2.1 (E.part u'.2.2) :=
  proof_sys_move hQ h hm

/-- A run beside an environment. -/
theorem reach (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) {E : Env 𝔸 W Fml X}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (h : Kept M sem t Q u.1 u.2.1 (E.part u.2.2)) :
    Kept M sem t Q u'.1 u'.2.1 (E.part u'.2.2) :=
  proof_reach hQ hr h

/-- **The pool before `t` returned.**  The result of `t` in the outbox is a thread at `ret` again. -/
theorem unret (h : Kept M sem t Q D σ g) {z : X} {r : Part 𝔸 W Fml}
    (ho : σ.out.val t = some (z, r))
    (hz : Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R X)) :
    Unret σ.out.dom σ ((σ.dropOut t).setThr t (Tree.ret z) r) ∧
      GoodQ M sem (only t Q) D ((σ.dropOut t).setThr t (Tree.ret z) r) g :=
  proof_unret h ho hz

end Kept

/-- **Another tree for the thread `t`**, safe with the same part for the results in `Q'`, and which does not
stop: the pool is good for `t` that only returns in `Q'`. -/
theorem GoodQ.only_setThr {t : 𝔸} {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hG : GoodQ M sem (only t Q) D σ g) (ht : σ.pool.val t = some (c, p))
    (hc' : M.SafeD sem Q' (fun _ => ∅) D c' p) :
    GoodQ M sem (only t Q') D (σ.setThr t c' p) g :=
  GoodQ.proof_only_setThr hG ht hc'

/-! ## The two readings, for another first pool -/

section Readings

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [Nominal 𝔸 Z] in
/-- The reading of a pool that goes on, for another first pool that goes on to the same pool. -/
theorem FRel.setPool {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ σ₁' : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRel M sem E d u (D₁, σ₁, x))
    (hP : ∀ ρ, PRel (Cont d) NoRes σ₁ ρ → PRel (Cont d) NoRes σ₁' ρ)
    (hids : σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ D₁) : FRel M sem E d u (D₁, σ₁', x) := by
  obtain ⟨ρ₁, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨ρ₁, hP ρ₁ h1, h2, h3, h4, h5, hids⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- A first pool with no result, the pool that it goes on to, and the pool beside `E`. -/
theorem BRel.of_cont {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ : Cfg 𝔸 S W Fml Y}
    {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hJ : JRel sem E u (D₁, ρ₁, x))
    (hids : σ₁.pool.dom ∪ σ₁.out.dom ⊆ D₁) : BRel sem E d (D₁, σ₁, x) u :=
  BRel.proof_of_cont hP hJ hids

omit [Nominal 𝔸 Z] in
/-- **Another tree for a thread of the first pool.**  The pool that goes on has the tree followed
by `d`, for that thread. -/
theorem FRel.hybrid {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {t : 𝔸}
    {w₀ : Tree (thrSigF 𝔸 Fml S).R Z} {r : Part 𝔸 W Fml}
    (h : FRel M sem E d u (D₁, σ₁, x)) (ht : σ₁.pool.val t = some (w₀, r))
    (w : Tree (thrSigF 𝔸 Fml S).R Z) :
    BRel sem E d (D₁, σ₁.setThr t w r, x) (u.1, u.2.1.setThr t (Tree.bind w d) r, u.2.2) :=
  FRel.proof_hybrid h ht w

end Readings

end Pool

end SSA
