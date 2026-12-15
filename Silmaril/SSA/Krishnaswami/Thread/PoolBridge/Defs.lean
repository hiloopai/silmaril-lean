module

public import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolUnframe.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Cut.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridge.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The first segment of a thread of a pool, as a run beside an environment
(notes/concurrent/proofs-pools.md (P7), "A segment"; (P9) (a), "The names")

A thread `t` of a pool beside an environment `E` of pools does steps of the model until it comes to
a thread node or to a result.  These steps are a run of the first segment of its tree
(`Tree.cut`), a tree of the model, beside an environment of `Par/Along.lean`: the pool without the
state of the part of `t`, with `E`.

* `Cfg.hole σ t k`: the pool `σ` with a hole at `t`: the tree of `t` is `⊥` and its part has the tokens
  `k` and no state.  `FitsAt.hole`, `FitsAt.fill`: the pool fits with the whole `z` exactly if the pool
  with the hole fits with a whole `z₀` and `z` is the state of `t` with that of `z₀`.
* `Env.seg S sem E`: a pool beside `E`, as an environment of a tree of the model.  A state has a
  pool, a state of `E`, and the whole; the frame is the state of the whole; a move is a move of `E`
  beside the pool.  `Env.Named.seg`: it has names if `E` has.
* `segSys M sem E t`: the system of a pool beside `E` in which the only steps are the steps of `t` at
  nodes of the model.
* `seg_along`: **a run of the pool in which `t` stays in its first segment is a run of the first
  segment beside `E.seg`**, with the same steps and moves.  The run beside `E.seg` knows fewer names.
* `along_seg`: **a run of the first segment beside `E.seg` is, renamed, a run of the pool.**  The pool
  knows more names than the run beside `E.seg` asks: the names that a step or a move makes are
  moved off them by a permutation that fixes the names known at the start (`exists_more`).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## A pool with a hole -/

/-- The pool with a hole at `t`: the tree of `t` is `⊥`, and its part has the tokens `k` and no
state. -/
def Cfg.hole (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (k : Tok 𝔸 Fml) : Cfg 𝔸 S W Fml X :=
  σ.setThr t ⊥ ((emp : W), k)

section Hole

variable {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {k : Tok 𝔸 Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
  {h : W} {g z z₀ : Part 𝔸 W Fml}

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem Cfg.hole_setThr (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (k : Tok 𝔸 Fml)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    (σ.setThr t c p).hole t k = σ.hole t k :=
  Cfg.setThr_setThr σ t c ⊥ p _

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem Cfg.hole_val (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (k : Tok 𝔸 Fml) :
    (σ.hole t k).pool.val t = some (⊥, ((emp : W), k)) :=
  FMap.val_insert_self _ _ _

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
/-- The hole, filled with what was there. -/
theorem Cfg.fill_hole (ht : σ.pool.val t = some (c, (h, k))) :
    (σ.hole t k).setThr t c (h, k) = σ := by
  rw [Cfg.hole, Cfg.setThr_setThr, Cfg.setThr_self ht]

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem Cfg.hole_dom (ht : t ∈ σ.pool.dom) : (σ.hole t k).pool.dom = σ.pool.dom := by
  show (σ.pool.insert t _).dom = σ.pool.dom
  rw [FMap.dom_insert, Finset.insert_eq_of_mem ht]

end Hole

/-! ## A pool beside `E`, as an environment of a tree of the model -/

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable (S sem) in
/-- A pool beside the environment `E` of pools, as an environment of a tree of the model.  A state
has a pool, a state of `E`, and the whole.  The frame is the state of the whole.  A move is a move
of `E` beside the pool, to a part that the pool fits. -/
def Env.seg (E : Env 𝔸 W Fml X) : SSA.Env 𝔸 W where
  Q := Cfg 𝔸 S W Fml X × E.Q × Part 𝔸 W Fml
  frame s := s.2.2.1
  move s B acc s' := ∃ N l, E.move s.2.1 B N l acc s'.2.1 ∧
    Move sem s.1 (E.part s.2.1) l s'.1 (E.part s'.2.1) ∧ FitsAt sem s'.1 (E.part s'.2.1) s'.2.2

instance Env.segAction (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] :
    MulAction (FinPerm 𝔸) (E.seg S sem).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Cfg 𝔸 S W Fml X × E.Q × Part 𝔸 W Fml))

/-! ## The steps of the first segment -/

section Seg

variable {M : Machine 𝔸 S W}

/-- The system of a pool beside `E` in which the thread `t` is in its first segment: the steps are
those of `t` at a node of the model.  A state is at `⊥` if `t` is. -/
def segSys (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t : 𝔸) : Sys (Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) where
  step u u' := ∃ (k : S.Kind) (v : S.Arg k)
    (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X) (p z : Part 𝔸 W Fml) (B N : Finset 𝔸),
      u.2.1.pool.val t = some (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ, p) ∧
      FitsAt sem u.2.1 (E.part u.2.2) z ∧ Step M sem u.2.1 (E.part u.2.2) t B N u'.2.1 ∧
      Disjoint B (u.1 ∪ supp z.1) ∧ u'.1 = u.1 ∪ N ∪ supp z.1 ∧ u'.2.2 = u.2.2
  move := (sys M sem E).move
  bot u := ∃ p, u.2.1.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p)

variable (sem) in
/-- The thread `t` of the pool `σ` beside `E` at `q`, as its first segment beside `E.seg`: the tree is
the first segment of the tree of `t`, the part is the state of the part of `t`, and the state of
`E.seg` is the pool with a hole at `t`, with `q` and the whole. -/
def SegAt (E : Env 𝔸 W Fml X) (t : 𝔸) (σ : Cfg 𝔸 S W Fml X) (q : E.Q)
    (c' : Tree S.R (Tree.End 𝔸 Fml S X)) (h : W) (s : (E.seg S sem).Q) : Prop :=
  ∃ (c : Tree (thrSigF 𝔸 Fml S).R X) (k : Tok 𝔸 Fml) (z₀ : Part 𝔸 W Fml),
    σ.pool.val t = some (c, (h, k)) ∧ c' = Tree.cut c ∧ s = (σ.hole t k, q, z₀) ∧
      FitsAt sem (σ.hole t k) (E.part q) z₀

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}

variable (sem) in
/-- A state of the first segment of `t` beside `E.seg`, and the state of the pool renamed.  The
names that the run beside `E.seg` knows support the pool and the state of `E`.  The renaming fixes
`D₀`, the names known at the start.  The pool may know any names. -/
def AlongRel (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (D₀ : Finset 𝔸)
    (v : Finset 𝔸 × Tree S.R (Tree.End 𝔸 Fml S X) × W × (E.seg S sem).Q)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  ∃ (σ : Cfg 𝔸 S W Fml X) (q : E.Q) (π : FinPerm 𝔸), D₀ ⊆ v.1 ∧ Known E v.1 σ q ∧
    SegAt sem E t σ q v.2.1 v.2.2.1 v.2.2.2 ∧ (E.seg S sem).Fits v.2.2.1 v.2.2.2 ∧
    (∀ a ∈ D₀, π a = a) ∧ u.2 = (π • σ, π • q)

end Seg

end Pool

end SSA
