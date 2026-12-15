module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolBridge

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridge.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

section Hole

variable {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {k : Tok 𝔸 Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
  {h : W} {g z z₀ : Part 𝔸 W Fml}

/-- The whole of a pool with a hole at `t`: its state is that of the product of the parts beside
`t`. -/
theorem FitsAt.hole_frame (hF : FitsAt sem (σ.hole t k) g z₀) (ht : t ∈ σ.pool.dom) :
    ∃ e, BigJoin (σ.part g) (σ.slots.erase (.thr t)) e ∧ z₀.1 = e.1 ∧ Join k e.2 z₀.2 :=
  FitsAt.proof_hole_frame hF ht

/-- A pool with a hole at `t` that fits, filled with a state that the state of the whole fits. -/
theorem FitsAt.fill {w : W} (hF : FitsAt sem (σ.hole t k) g z₀)
    (ht : σ.pool.val t = some (c, (h, k))) (hj : Join h z₀.1 w) :
    FitsAt sem σ g ((w, z₀.2) : Part 𝔸 W Fml) :=
  FitsAt.proof_fill hF ht hj

/-- A pool that fits, with a hole at `t`: the state of `t` and that of the whole with the hole make
the state of the whole. -/
theorem FitsAt.hole (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, (h, k))) :
    ∃ z₀, FitsAt sem (σ.hole t k) g z₀ ∧ Join h z₀.1 z.1 ∧ z₀.2 = z.2 :=
  FitsAt.proof_hole hF ht

/-- The whole is determined. -/
theorem FitsAt.unique {z' : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) (hF' : FitsAt sem σ g z') :
    z = z' :=
  hF.prod.func hF'.prod

end Hole

section Moves

variable {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} {t : 𝔸}

/-- A move of the environment leaves the threads. -/
theorem Move.pool_eq (hm : Move sem σ g l σ' g') : σ'.pool = σ.pool :=
  Move.proof_pool_eq hm

/-- A move of the environment does not read the tree or the part of a thread. -/
theorem Move.setThr (hm : Move sem σ g l σ' g') (ht : t ∈ σ.pool.dom)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Move sem (σ.setThr t c p) g l (σ'.setThr t c p) g' :=
  Move.proof_setThr hm ht c p

end Moves

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- After a move of an environment with names, the names known before and the names that the
move makes support the pool and the state: the move invents no name. -/
theorem Known.made {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D B N : Finset 𝔸}
    {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (hK : Known E D σ q) (hm : E.move q B N l acc q')
    (hmv : Move sem σ (E.part q) l σ' (E.part q')) : Known E (D ∪ B) σ' q' :=
  Known.proof_made hK hm hmv

/-- The names of the whole of a pool that fits are known. -/
theorem Known.supp_whole {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml} (hK : Known E D σ q)
    (hF : FitsAt sem σ (E.part q) z) : supp z.1 ⊆ D :=
  Known.proof_supp_whole hK hF

/-- A pool beside an environment with names is an environment with names. -/
theorem Env.Named.seg
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    (E.seg S sem).Named G :=
  Env.Named.proof_seg hsem hN

section Seg

variable {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The step of a thread at a node of the model is the step of the model, from its part and the
product of the other parts. -/
theorem Step.base_inv {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Step M sem σ g t B N σ') (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p)) :
    ∃ (e z : Part 𝔸 W Fml) (b : S.Ret k) (w' h' : W),
      BigJoin (σ.part g) (σ.slots.erase (.thr t)) e ∧ Join p e z ∧
        M.ActStep ⟨k, v⟩ z.1 B b w' ∧ Join h' e.1 w' ∧ N = supp z.1 ∪ supp (b, w') ∧
        σ' = σ.setThr t (κ b) (h', p.2) :=
  Step.proof_base_inv h ht

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A thread at `⊥` has no step. -/
theorem Step.not_bot {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g t B N σ')
    (ht : σ.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p)) : False :=
  Step.proof_not_bot h ht

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The whole of a pool that fits is the part of a thread with the product of the other parts. -/
theorem FitsAt.thr_join {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {g z p e : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p))
    (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) : Join p e z :=
  FitsAt.proof_thr_join hF ht he

omit [Infinite 𝔸] in
/-- Only `⊥` has the first segment `⊥`. -/
theorem _root_.SSA.Tree.cut_eq_bot {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : Tree.cut c = (⊥ : Tree S.R (Tree.End 𝔸 Fml S X))) : c = ⊥ :=
  _root_.SSA.Tree.proof_cut_eq_bot h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A run of the first segment of `t` is a run of the pool. -/
theorem segSys_le (E : Env 𝔸 W Fml X) (t : 𝔸) : Sys.Sim (segSys M sem E t) (sys M sem E) Eq :=
  proof_segSys_le E t

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}

/-- **A run of the pool in which `t` stays in its first segment is a run of the first segment beside
`E.seg`.**  A step of `t` is a step of the segment, and a move of `E` is a move of `E.seg`, marked if
it is.  The run beside `E.seg` knows fewer names. -/
theorem seg_along (hW : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (segSys M sem E t) (M.asys (X := Tree.End 𝔸 Fml S X) (E.seg S sem))
      (fun u v => v.1 ⊆ u.1 ∧ Known E u.1 u.2.1 u.2.2 ∧
        SegAt sem E t u.2.1 u.2.2 v.2.1 v.2.2.1 v.2.2.2) :=
  proof_seg_along hW

/-- **A run of the first segment of `t` beside `E.seg` is, renamed, a run of the pool.**  The pool
knows more names than the run beside `E.seg` asks: the names that a step or a move makes are moved
off them by a permutation that fixes the names known at the start. -/
theorem along_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) :
    Sys.Sim (M.asys (X := Tree.End 𝔸 Fml S X) (E.seg S sem)) (sys M sem E)
      (AlongRel sem E t D₀) :=
  proof_along_seg hW hE hI hsem hN

end Seg

end Pool

end SSA
