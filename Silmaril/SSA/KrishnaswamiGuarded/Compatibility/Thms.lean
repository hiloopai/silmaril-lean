module

public import Silmaril.SSA.KrishnaswamiGuarded.Ref.Model.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Model.Thms

/-!
# Choosing the observable families

Silmaril adapters for Neel Krishnaswami's *ssa-v2*, `lean/SSA/Generic/Calculus/Ref/Model.lean`
at `899e2461a94d6d3108c5cbcc73d59fafacb5d69e`. See `docs/ssa/ssa-v2/krishnaswami-guarded.md`.
-/

@[expose] public section

namespace SSA

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- Equip the earlier interpretation with a policy, which by default permits every family. -/
abbrev Interpreted.Ref.Interpretation.withObservable (I : Interpreted.Ref.Interpretation 𝔸 S W)
    (allow : (A : S.Ty) → Fam 𝔸 (Ref.TyDen I.base A) W → Prop := fun _ _ => True) :
    Guarded.Ref.Interpretation 𝔸 S W where
  base := I.base
  nom := I.nom
  pop := I.pop
  pop_smul := I.pop_smul
  loc := I.loc
  ofName := I.ofName
  ofName_smul := I.ofName_smul
  flip := I.flip
  Observable := allow

/-- Forget just the policy. -/
abbrev Guarded.Ref.Interpretation.forgetObservable (I : Guarded.Ref.Interpretation 𝔸 S W) :
    Interpreted.Ref.Interpretation 𝔸 S W where
  base := I.base
  nom := I.nom
  pop := I.pop
  pop_smul := I.pop_smul
  loc := I.loc
  ofName := I.ofName
  ofName_smul := I.ofName_smul
  flip := I.flip

theorem Interpreted.Ref.Interpretation.forgetObservable_withObservable
    (I : Interpreted.Ref.Interpretation 𝔸 S W)
    (allow : (A : S.Ty) → Fam 𝔸 (Ref.TyDen I.base A) W → Prop) :
    (I.withObservable allow).forgetObservable = I := rfl

theorem Guarded.Ref.Interpretation.withObservable_forgetObservable
    (I : Guarded.Ref.Interpretation 𝔸 S W) :
    I.forgetObservable.withObservable I.Observable = I := rfl

end SSA
