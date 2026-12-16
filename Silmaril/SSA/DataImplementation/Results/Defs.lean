module

public import Silmaril.SSA.DataImplementation.Values.Thms
public import Silmaril.SSA.ImplementationMaps.Expansion.Thms

/-! # Changing the result carrier in Neel Krishnaswami's nominal outcomes -/

@[expose] public section

namespace SSA.Ref.DataImplementation

open Nom

variable {𝔸 X Y W : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] [NomSepAlg 𝔸 W]

/-- Recode a return without inserting any machine steps. -/
noncomputable def recode {S : ActSig} (e : X ≃ Y) (c : Tree S.R X) : Tree S.R Y :=
  Tree.bind c fun x => Tree.ret (e x)

variable (e : X ≃ Y) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = π • e x)

/-- Change only the value of a nominal exit. Keep the world and private names. -/
noncomputable def onExit : Res 𝔸 (X × W) → Res 𝔸 (Y × W) :=
  Quotient.lift (fun p => Res.mk p.1 (e p.2.1, p.2.2)) fun p q ⟨π, h, k⟩ =>
    Res.mk_eq_mk.mpr ⟨π, Prod.ext ((he π _).symm.trans (congrArg (fun v => e v.1) h))
      (congrArg (fun v : X × W => v.2) h), by rw [supp_prod, Values.support e he, ← supp_prod]; exact k⟩

/-- Map the successful exits. Both the outer fault and the inner divergence
marker are preserved, as is an empty outcome set. -/
noncomputable def onOut (o : Option (Set (Option (Res 𝔸 (X × W))))) :
    Option (Set (Option (Res 𝔸 (Y × W)))) :=
  o.map fun O => Option.map (onExit e he) '' O

end SSA.Ref.DataImplementation
