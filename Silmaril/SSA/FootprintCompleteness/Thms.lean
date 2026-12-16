module

public import Silmaril.SSA.FootprintCompleteness.Routed.Thms
public import Silmaril.SSA.FootprintCompleteness.Flatten.Thms
import Silmaril.Proofs.SSA.FootprintCompleteness.Complete

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
open Silmaril.SSA.AssertionCompleteness

variable {l : sig.LTy} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
  {r s : RTm (model N) Γ (.arr l.erase) .reg} {d n e m : ℕ}

/-- Arbitrary owned heaps and arbitrary posts. The right side is a
family of finite derivations, one per size bound. -/
theorem all_sizes_iff (hr : Block l.erase d n r) (hs : Block l.erase e m s) :
    EqReg L (route l r) (route l s) P ↔
      ∀ k, Der (vectorSpecs N) (effects N) (.eqReg L (route l r) (route l s) (small k P)) :=
  Proofs.all_sizes_iff hr hs

/-- Every pair of real loop-free heap programs has a *fixed* pair
of real representatives for all interfaces and size bounds. The
equations on the right are about those representatives. -/
theorem represented_sizes {t u : Reg sig Γ l} (ht : heapStraight t) (hu : heapStraight u) :
    ∃ t' u' : Reg sig Γ l, heapStraight t' ∧ heapStraight u' ∧
      (∀ γ, (realize (model N) t').den γ = (realize (model N) t).den γ) ∧
      (∀ γ, (realize (model N) u').den γ = (realize (model N) u).den γ) ∧
      ∀ (L : LTyR (model N) Γ l) (P : Assn (model N) Γ),
        EqReg L (realize (model N) t) (realize (model N) u) P ↔
          ∀ k, Der (vectorSpecs N) (effects N)
            (.eqReg L (realize (model N) t') (realize (model N) u') (small k P)) :=
  Proofs.represented_sizes ht hu

/-- No bound or upward closure. On arbitrary real C2 syntax it suffices
to check safety and the exit post on the left, and compare nominal
outcomes on the owned inputs alone. This is semantic equality. -/
theorem bare_iff {t u : Reg sig Γ l} (ht : heapStraight t) (hu : heapStraight u) :
    EqReg L (realize (model N) t) (realize (model N) u) P ↔
      ∀ γ w, w ∈ P.sat γ →
        ¬ (model N).M.Faults ((realize (model N) t).den γ) w ∧
        (∀ B a v, (model N).M.Exits ((realize (model N) t).den γ) w B a v →
          Disjoint B (supp γ) → v ∈ L.at γ a) ∧
        (model N).M.out ((realize (model N) t).den γ) w =
          (model N).M.out ((realize (model N) u).den γ) w :=
  Proofs.bare_iff ht hu

end SSA.FootprintCompleteness
