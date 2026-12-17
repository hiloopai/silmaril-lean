module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPre

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyPre.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

/-- **A step of the pool before the result is taken** keeps the state of the lazy environment, and is a
step of the pool beside the environment that goes on, with no thread beside it. -/
theorem lazy_pre_step (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).step (D, σ, Sum.inl (LzSt.start S Y g o sn)) v) :
    v.2.2 = Sum.inl (LzSt.start S Y g o sn) ∧
      (sys M sem ((SSA.SC.Pool.Env.liberal M sem E F).resume M sem d fun x => F x.env)).step
        (D, σ, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
        (v.1, v.2.1, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o)) :=
  proof_lazy_pre_step d h

/-- **A move of the lazy environment before the result is taken.**  Either it goes to a state with no
thread of the rest, which has seen more names, and it is the same move, with the same mark, of the
environment that goes on, with no thread beside it: a move of the liberal environment.  Or it is the
move in which the rest goes on from a result; it is marked only where the state of `E` is in `F`. -/
theorem lazy_pre_move (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    {acc : Bool} {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc v) :
    (∃ (g' : Part 𝔸 W Fml) (o' : LibSt 𝔸 S W Fml Y E.Q) (sn' : Finset 𝔸),
        v.2.2 = Sum.inl (LzSt.start S Y g' o' sn') ∧ sn ⊆ sn' ∧
        (sys M sem ((SSA.SC.Pool.Env.liberal M sem E F).resume M sem d fun x => F x.env)).move
          (D, σ, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o)) acc
          (v.1, v.2.1,
            ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g', o'))) ∨
      ∃ (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (B : Finset 𝔸) (s : 𝔸) (z : Z)
        (r : Part 𝔸 W Fml) (tk : Option Fml),
        (acc = true → F o.env) ∧ v.2.2 = Sum.inl x₁ ∧
        LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G Rs (LzSt.start S Y g o sn) B B
          (.cont s z r tk) x₁ :=
  proof_lazy_pre_move d h

/-- **The state after the rest has gone on from a result**, from a state with no thread of the rest:
the pool of the rest is the one thread, with a tree that may be chosen, the part of the result and the
run token; the stand-ins are the names that the move makes; the rest has no entry, no binding and
nothing parked; it has seen the names seen before, the stand-ins and the names of the label.  The tree
has the names of the state before, those that the label gives, and the stand-ins. -/
theorem LzThr.cont_start {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {g : Part 𝔸 W Fml}
    {o : E₁.Q} {sn B N : Finset 𝔸} {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml} {tk : Option Fml}
    {x₁ : LzSt 𝔸 S W Fml Y E₁.Q}
    (h : LzThr M sem E₁ G Rs (LzSt.start S Y g o sn) B N (.cont s z r tk) x₁) :
    N = B ∧ ∃ u : Tree (thrSigF 𝔸 Fml S).R Y, Rs z r u ∧
      x₁.pool = ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
        Cfg 𝔸 S W Fml Y).setThr s u r).putTok s tk ∧
      x₁.env = o ∧ x₁.wait = B ∧ x₁.priv = ∅ ∧ x₁.bound = [] ∧ x₁.park = emp ∧
      x₁.seen = sn ∪ B ∪ (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml Z).names ∧
      BigJoin (x₁.pool.part (E₁.part o)) x₁.pool.slots x₁.prod ∧
      ∀ s₁ : Finset 𝔸, G ⊆ s₁ →
        Supports (↑s₁ : Set 𝔸) (LzSt.start S Y g o sn : LzSt 𝔸 S W Fml Y E₁.Q) →
        Supports (↑(s₁ ∪ B ∪ (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml Z).given) : Set 𝔸) u :=
  LzThr.proof_cont_start h

end

end SSA.Ve2a996fe.SC.Pool
