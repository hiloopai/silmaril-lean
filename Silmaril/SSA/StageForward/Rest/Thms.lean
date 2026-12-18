module

public import Silmaril.SSA.StageForward.Defs
import Silmaril.Proofs.SSA.StageForward.Rest

/-! Rest occupancy and the original principal.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-forward.md`. -/

public section

universe u

namespace SSA.Pool.StageForward

open Nom SepAlg
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {t : 𝔸}
  {E : Env 𝔸 W Fml Y}

variable {Z : Type u} [Nominal 𝔸 Z] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {r r' : Real S E Z}

omit [Nominal 𝔸 Y] in
/-- An occupied rest implies the reserved principal is permanently gone from the round. -/
theorem occupied (hr : (sys M sem (E.resume M sem d fun _ => False)).Reach r r')
    (reserved : t ∈ r.1) (idle : r.2.2.1.pool = FMap.empty)
    (valid : Valid M sem (E.resume M sem d fun _ => False) Q (fun _ => ∅) t r) :
    r'.2.2.1.pool ≠ FMap.empty → Gone t r' :=
  Proofs.occupied hr reserved idle valid

omit [Nominal 𝔸 Z] in
/-- On a marked suffix, activity in the merged pool forces an empty rest outbox
and, after collection, a nonempty rest pool. -/
theorem live_rest {u₀ : Full S E} (hw : NomSepAlg.W1 𝔸 W) (hp : ∀ a, M.PersAct a)
    (br : BRel sem E d r u₀)
    (hv : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t u₀)
    (live : ∀ u, (sys M sem E).Reach u₀ u → (sys M sem E).Inf u → t ∈ u.2.1.pool.dom)
    (hr : (sys M sem (E.resume M sem d fun _ => False)).Reach r r')
    (hi : (sys M sem (E.resume M sem d fun _ => False)).Inf r') :
    r'.2.2.1.out = FMap.empty ∧ (Gone t r' → r'.2.2.1.pool ≠ FMap.empty) :=
  Proofs.live_rest hw hp br hv live hr hi

end SSA.Pool.StageForward
