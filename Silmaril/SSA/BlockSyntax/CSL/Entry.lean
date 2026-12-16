module

public import Silmaril.SSA.BlockSyntax.CSL
public import Silmaril.SSA.TypedHoare.Concurrent.Thms

/-! # Which resource annotations admit a scheduled start? -/

public section

namespace Silmaril.SSA.BlockSyntax.Concurrent

open _root_.SSA SSA.Nom SSA.Ref SSA.SepAlg
open scoped ProdAlg
open TypedHoare.Concurrent (entry)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} (T : ThrModel I) (Γ : Ctx S)

/-- The empty thread part does not own the root's obligation token. -/
theorem entry_emp : entry (csl%{} : CAssn T Γ) = ∅ := by
  ext s
  exact ⟨(fun h => by cases congrArg Prod.snd h), False.elim⟩

variable {Γ}

/-- After separating the root's obligation, the remaining part
has all the owned state and no thread, lock or obligation token. -/
theorem mem_entry_obs_star (P : CAssn T Γ) (γ : I.env Γ) (h : W) :
    (γ, h) ∈ entry csl%{obsA T Γ ⊤ ∅, P} ↔ ((h, emp), Obs.none) ∈ P.sat γ := by
  have j := join_obs (T := T) (h, emp) (Obs.obs ⊤ ∅)
  refine ⟨fun ⟨a, b, ha, hb, hab⟩ => ?_, fun hp => ⟨_, _, ⟨rfl, rfl⟩, hp, j⟩⟩
  exact join_cancel (join_comm ((Prod.ext ha.1 ha.2 : a = (emp, Obs.obs ⊤ ∅)) ▸ hab)) (join_comm j) ▸ hb

/-- Encode any state assertion without losing or adding starting states. -/
theorem entry_lift (P : Assn I Γ) :
    entry csl%{obsA T Γ ⊤ ∅, liftA T P} = TypedHoare.pre P.sat := by
  ext ⟨γ, h⟩
  rw [mem_entry_obs_star]
  exact ⟨fun hp => hp.1, fun hp => ⟨hp, rfl, rfl⟩⟩

end Silmaril.SSA.BlockSyntax.Concurrent
