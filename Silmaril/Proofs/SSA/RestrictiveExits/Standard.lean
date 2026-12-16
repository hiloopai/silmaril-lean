module

public import Silmaril.Proofs.SSA.RestrictiveExits.Lift
public import Silmaril.SSA.Krishnaswami.Std.Eff.Thms

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool}

open _root_.SSA.Std

theorem read_unchanged : Unchanged (specs 𝔸) .read := by
  intro a g x w w' hp hq
  exact hq.2.trans hp.symm

theorem choice_unchanged : Unchanged (specs 𝔸) .ch := by
  intro a g x w w' hp hq
  exact hq.trans hp.symm

theorem std_ro (f : SEOp) : RespectsRO (specs 𝔸) (eff 𝔸) f := by
  intro Γ v hr
  cases f with
  | read => exact read_unchanged
  | write | alloc | free | ch => exact hr.elim

end Silmaril.SSA.RestrictiveExits.Proofs
