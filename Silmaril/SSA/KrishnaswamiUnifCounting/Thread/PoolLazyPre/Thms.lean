module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBack.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyPre

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyPre.lean
   Revision 710257e12e8dac0ef061768bb347ce4983dafd56. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V710257e1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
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

end

end SSA.V710257e1.SC.Pool
