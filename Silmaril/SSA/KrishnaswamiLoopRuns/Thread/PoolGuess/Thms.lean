module

public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolGuess.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLoopRuns.Thread.PoolGuess

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolGuess.lean
   Revision 5681a2c5c2862dfde90b9e54086289850220bc8f.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-loop-runs.md. -/

/-! Agreement through a common prefix and simulation when feedback is impossible. -/

@[expose] public section

universe u

namespace SSA

namespace Sys

variable {St : Type*}

namespace AgreeM

variable {U V : Sys St} {Tk : St → Bool → St → Prop}

theorem reach_both (h : AgreeM U V Tk) {u u' : St} (hr : U.Reach u u') :
    V.Reach u u' ∨ ∃ w₁ b w₂, V.Reach u w₁ ∧ U.Reach u w₁ ∧ U.move w₁ b w₂ ∧ Tk w₁ b w₂ ∧
      U.Reach w₂ u' :=
  proof_lr_reach_both h hr

theorem inf_both (h : AgreeM U V Tk) {u : St} (hi : U.Inf u) :
    V.Inf u ∨ ∃ w₁ b w₂, V.Reach u w₁ ∧ U.Reach u w₁ ∧ U.move w₁ b w₂ ∧ Tk w₁ b w₂ ∧ U.Inf w₂ :=
  proof_lr_inf_both h hi

end AgreeM

end Sys

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' X X' Y Z Z' : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Z'] {M : Machine 𝔸 S W}

section Take

variable {E : Env 𝔸 W Fml Y}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem guess_sim_gone_runs {Rs : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (hd : ∀ y r u, Rs (Sum.inl y) r u → u = d (Sum.inl y)) (F : E.Q → Prop)
    (ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop) :
    Sys.Sim
      (sys M sem ((E.guess M sem Rs F).gate ok) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (sys M sem ((E.resume M sem d F).gate ok))
      (fun u v => v = u ∧ NoOut M sem ((E.guess M sem Rs F).gate ok) u) :=
  proof_lr_guess_sim_gone_runs hd F ok

end Take

end Pool

end SSA

namespace SSA.SC.Pool
export _root_.SSA.Pool (NoOut guess_sim_gone_runs)
end SSA.SC.Pool
