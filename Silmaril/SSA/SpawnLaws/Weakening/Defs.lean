module

public import Silmaril.SSA.SpawnLaws.Loops.Thms

@[expose] public section

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg

attribute [local instance] Machine.instNominalPUnit

/-- Rename free variables through the second layer, lifting under every binder. -/
def renS : {Γ Δ : Ctx S} → {l : S.LTy} → STm I Γ l → Ren Γ Δ → STm I Δ l
  | _, _, _, .lift r, ρ => .lift (r.ren ρ)
  | _, _, _, .spawn a b, ρ => .spawn (renS a ρ) (renS b ρ)
  | _, _, _, .seq a b, ρ => .seq (renS a ρ) (renS b ρ.lift)
  | _, _, _, .par a b k, ρ => .par (renS a ρ) (renS b ρ) (renS k ρ.lift.lift)
  | _, _, _, .case v a b, ρ => .case (v.ren ρ) (renS a ρ.lift) (renS b ρ.lift)
  | _, _, _, .iter v a, ρ => .iter (v.ren ρ) (renS a ρ.lift)

/-- Weaken an open region by one unused value. -/
def wkS {A : S.Ty} (s : STm I Γ l) : STm I (A :: Γ) l := renS s Ren.wk

end Silmaril.SSA.SpawnLaws
