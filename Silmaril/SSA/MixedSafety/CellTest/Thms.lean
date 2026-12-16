module

public import Silmaril.SSA.MixedSafety.CellTest.Defs
public import Silmaril.SSA.MixedSafety.Typed.Thms

import Silmaril.Proofs.SSA.MixedSafety.CellTest

public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Ref SSA.Nom SSA.RAV SSA.SepAlg
open scoped ProdAlg

variable {𝔸 H F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 H] [Nominal 𝔸 F]
  {S : Sig} (I : ModelD16 𝔸 S (H × Cells 𝔸 F))

theorem cell_reads (h : H) (c : Cells 𝔸 F) :
    Reads ((needsCell I).fam ()) (h, c) () ↔ c.dom.Nonempty :=
  Proofs.SSA.MixedSafety.cell_reads I h c

theorem cell_reply (h : H) (c : Cells 𝔸 F) :
    read ((needsCell I).fam ()) (h, c) = if c.dom.Nonempty then some () else none :=
  Proofs.SSA.MixedSafety.cell_reply I h c

variable {I} (T : ThrModelD16 I)
  {M : Type} [NomSepAlg 𝔸 M] {N : Machine 𝔸 (I.sig.withView 𝔸) M}
  {sem : RSem 𝔸 M T.Fml} {E : XFam 𝔸 I.sig M T.Fml}
  {erase : M → H × Cells 𝔸 F} {cur : RA.View 𝔸 → M → Prop}

/-- Failure of the actual unrestricted calculus field. The precondition
is inhabited and the continuation simply returns unit. -/
theorem cell_failure {V : RA.View 𝔸} {m : M} (hK : cur V m) (hc : (erase m).2.dom.Nonempty)
    (he : E (.inr (.observe .unit)) = none)
    (hf : N.step ⟨.inr (.observe .unit), ((needsCell I).fam (), V)⟩ m = none) :
    ¬ (partRel T N sem E erase cur).Observe :=
  Proofs.SSA.MixedSafety.cell_failure T hK hc he hf

end Silmaril.SSA.MixedSafety
