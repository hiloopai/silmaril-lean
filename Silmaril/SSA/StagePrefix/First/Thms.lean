module

public import Silmaril.SSA.StagePrefix.Defs
import Silmaril.Proofs.SSA.StagePrefix.First

/-! Independent proofs for the loop stage proposed by Neel Krishnaswami
in *ssa-v2*, §4.15. See `docs/ssa/ssa-v2/comparisons/stage-prefix.md`. -/

public section

universe u

namespace SSA.Pool.StagePrefix

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable {H : SSA.Pool.Env 𝔸 W Fml Y} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × H.Q}

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- Exactly continuation moves remove an outbox key. Pool steps may add keys. -/
theorem out_changed {σ σ' : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml Y} (h : Move sem σ g l σ' g') :
    σ'.out.dom ≠ σ.out.dom ↔ ∃ t z p tk, l = .cont t z p tk :=
  Proofs.out_changed h

/-- Split a finite run just before the first observer collection, if there is one. -/
theorem first_reach (h : (sys M sem H).Reach u v) :
    (before M sem H).Reach u v ∨
    ∃ w acc w', (before M sem H).Reach u w ∧ (sys M sem H).move w acc w' ∧
      w'.2.1.out.dom ≠ w.2.1.out.dom ∧ (sys M sem H).Reach w' v :=
  Proofs.first_reach h

/-- Either infinitely many marked moves are possible without collection, or
a first collection leaves a suffix with infinitely many marked moves. -/
theorem first_inf (h : (sys M sem H).Inf u) :
    (before M sem H).Inf u ∨
    ∃ w acc w', (before M sem H).Reach u w ∧ (sys M sem H).move w acc w' ∧
      w'.2.1.out.dom ≠ w.2.1.out.dom ∧ (sys M sem H).Inf w' :=
  Proofs.first_inf h

/-- Forget the restriction on observer moves. -/
theorem before_sim : Sys.Sim (before M sem H) (sys M sem H) Eq :=
  Proofs.before_sim

end SSA.Pool.StagePrefix
