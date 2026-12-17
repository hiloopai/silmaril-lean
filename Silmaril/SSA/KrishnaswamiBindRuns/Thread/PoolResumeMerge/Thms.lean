module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolResumeStep.Thms
import Silmaril.Proofs.SSA.KrishnaswamiBindRuns.Thread.PoolResumeMerge

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolResumeMerge.lean
   Revision 952b94c28e596adacb74fd2256af33d816556940. See docs/ssa/ssa-v2/comparisons/run-cong-bind.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The pool `σ₁` followed by `d` has no result. -/
theorem cont_out_none {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ₁ : Cfg 𝔸 S W Fml Y} (hP : PRel (Cont d) NoRes σ₁ ρ₁) (a : 𝔸) : ρ₁.out.val a = none :=
  proof_cont_out_none hP a

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The pool `σ₁` that is followed by `d` has no result. -/
theorem cont_out_none_left {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ₁ : Cfg 𝔸 S W Fml Y} (hP : PRel (Cont d) NoRes σ₁ ρ₁) (a : 𝔸) : σ₁.out.val a = none :=
  proof_cont_out_none_left hP a

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread of `σ₁` followed by `d`, at `⊥`, is at `⊥` when followed by `d'`: no thread of `σ₁` is at `ret`. -/
theorem cont_atBot {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ₁ ρ₁' : Cfg 𝔸 S W Fml Y} (hP : PRel (Cont d) NoRes σ₁ ρ₁)
    (hP' : PRel (Cont d') NoRes σ₁ ρ₁')
    (hnr : ∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p)) (hb : ρ₁.AtBot) : ρ₁'.AtBot :=
  proof_cont_atBot hP hP' hnr hb

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml Y} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **A step of the reading is one step of the pool that goes on with `d'`.**  The pool `ρ₁` is the first
pool of `v` followed by `d'`, and `u` is `ρ₁` beside `E` with the pool of the environment of `v`.  No thread of the
first pool of `v` is at `ret`.  The system of the reading may have another continuation `d`. -/
theorem rmerge_step (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {ρ₁ : Cfg 𝔸 S W Fml Y}
    (hP : PRel (Cont d') NoRes v.2.1 ρ₁) (hJ : JRel sem E u (v.1, ρ₁, v.2.2))
    (hnr : ∀ s y p, v.2.1.pool.val s ≠ some (Tree.ret y, p))
    (h : (W3r M sem E d).joined.step v v') :
    ∃ u' ρ₁', (sys M sem E).step u u' ∧ PRel (Cont d') NoRes v'.2.1 ρ₁' ∧
      JRel sem E u' (v'.1, ρ₁', v'.2.2) :=
  proof_rmerge_step hW hM hP hJ hnr h

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **A move of the reading is one move of the pool that goes on with `d'`**, marked if the first is. -/
theorem rmerge_move (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {ρ₁ : Cfg 𝔸 S W Fml Y} {acc : Bool}
    (hP : PRel (Cont d') NoRes v.2.1 ρ₁) (hJ : JRel sem E u (v.1, ρ₁, v.2.2))
    (h : (W3r M sem E d).joined.move v acc v') :
    ∃ acc' u' ρ₁', (sys M sem E).move u acc' u' ∧ (acc = true → acc' = true) ∧
      PRel (Cont d') NoRes v'.2.1 ρ₁' ∧ JRel sem E u' (v'.1, ρ₁', v'.2.2) :=
  proof_rmerge_move hW hM hP hJ h

end Pool

end SSA

namespace SSA.SC.Pool

export _root_.SSA.Pool (cont_out_none cont_out_none_left cont_atBot rmerge_step rmerge_move)

end SSA.SC.Pool
