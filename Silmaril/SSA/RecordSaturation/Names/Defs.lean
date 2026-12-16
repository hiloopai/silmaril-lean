module

public import Silmaril.SSA.RecordSaturation.Single.Defs

/-!
# Which arguments remain after hiding a witness?

Work at one arrow. The signature and contracts are Neel Krishnaswami's
standard sequential heap instance.
-/

@[expose] public section

namespace SSA.RecordSaturation

open Ref Nom SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}

/-- Hide the second-newest variable as in `LTyR.ex`. -/
noncomputable abbrev hidden (P : Assn (model N) (A :: Y :: Γ)) : Assn (model N) (A :: Γ) :=
  (P.map (fun (δ : (model N).env (Y :: A :: Γ)) => ((δ.1.1, δ.2), δ.1.2)) fun _ _ => rfl).ex

/-- Keep inputs on which the argument introduces no name beyond those
in the environment and the witness. -/
noncomputable def visible (P : Assn (model N) (A :: Y :: Γ)) : Assn (model N) (A :: Y :: Γ) :=
  P.and (.pure (fun δ => supp (𝔸 := N) δ.2 ⊆ supp δ.1) (by
    intro π δ h a ha
    exact mem_supp_smul.mpr (h (mem_supp_smul.mp ha))))

/-- Keep an environment and argument only if some inhabited input
cannot be framed from *any* footprint with a name-covering witness. -/
noncomputable def residual (P : Assn (model N) (A :: Y :: Γ)) : Assn (model N) (A :: Γ) :=
  (hidden P).and (.pure (fun δ => ¬ (hidden P).sat δ ⊆ ((hidden (visible P)).star .top).sat δ) (by
    intro π δ h k
    exact h fun w hw => (Assn.mem_smul_iff _ π δ w).mp (k ((hidden P).smul_mem π δ w hw))))

end SSA.RecordSaturation
