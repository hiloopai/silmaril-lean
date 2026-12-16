module

public import Silmaril.SSA.BaseS7.Defs
import Silmaril.Proofs.SSA.BaseS7.Projection

/-! One-sided typing in Neel Krishnaswami's *ssa-v2*, base assertion calculus.
New Silmaril proofs for S7. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseS7.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard RuleCorrespondence SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}

local notation "E" => HeapTypicality.effects N
local notation "G" => baseSpecs N
local macro "ok" : term => `(by unfold Regular; decide)

variable {T : Specs (model N)} {A : sig.Ty} {M : LTyR (model N) Γ k}

theorem unused (t : RTm (model N) Γ l (.lab k)) :
    ∃ K, On T E Regular (.lab m L t K) := by
  have d : On T E NoInv (.lab m L ((RTm.top : RTm (model N) Γ k (.lab .top)).ssubst t) .top) :=
    .top (by unfold NoInv; decide)
  obtain ⟨K, h, _⟩ := BasePreservation.Expansion.factor_lab d
  exact ⟨K, h⟩

theorem zero (v : Tm sig .pure Γ .zero) (r : RTm (model N) Γ l .reg) :
    On T E Regular (.reg m L r P ε) := by
  refine .conseq ok (.subEffectReg ok (.bot ok) (Fx.one_le ε)) ?_
  intro γ
  exact PEmpty.elim ((model N).val v γ)

theorem arrow_expand {t : RTm (model N) Γ l (.lab (.arr A))} {Q : Assn (model N) (A :: Γ)}
    (h : On T E Regular (.lab m L t (.arr A Q ε))) :
    On T E Regular (.lab m L (.lam (.app t.wk (.var .z))) (.arr A Q ε)) := by
  obtain ⟨s⟩ := heap_structural N
  refine .lam (𝓔 := E) (ε := ε) ok (.conseq ok
    (.app (𝓔 := E) (ε := ε) ok (regular_wk s h trivial A) (.var .z) (Fx.le_refl ε)) ?_)
  rintro ⟨γ, x⟩ w hw
  change w ∈ Q.sat (γ, (model N).val (.var .z) (γ, x))
  rwa [Ref.val_var_z]

end SSA.BaseS7.Proofs
