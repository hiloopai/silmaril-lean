module

public import Silmaril.SSA.DataImplementation.Reduct.Defs

import Silmaril.Proofs.SSA.DataImplementation.Reduct

/-! Safety in the pulled-back machine implies equality of nominal outcomes. -/

public section

namespace SSA.Ref.DataImplementation.Values

open Nom Machine ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}
  (V : Values F I J) (C : Calls F J)

theorem natural : Natural (𝔸 := 𝔸) (V.code C) :=
  Proofs.natural V C

theorem full_natural : Natural (𝔸 := 𝔸) (V.fullCode C) :=
  Proofs.full_natural V C

theorem nonempty {a w O} (h : (V.machine C).step a w = some O) : O.Nonempty :=
  Proofs.nonempty V C h

theorem equivariant_machine (hm : J.mach.Equivariant) : (V.machine C).Equivariant :=
  Proofs.equivariant_machine V C hm

theorem noInvent (hi : J.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W) :
    (V.machine C).NoInvent :=
  Proofs.noInvent V C hi hw

variable (red : I.mach = V.machine C) (hm : J.mach.Equivariant)

include red hm in
theorem primitive (a : I.sig.Act) : Preserves J.M I.M (Tree.op a) (V.fullCode C a) :=
  Proofs.primitive V C red hm a

include red hm in
theorem tree_out (hi : J.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    {X : Type} [Nominal 𝔸 X] {c : I.T X} {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    {w : W} (safe : ¬ I.M.Faults c w) :
    I.M.out c w = J.M.out (expand (V.fullCode C) c) w :=
  Proofs.tree_out V C red hm hi hw hs safe

end SSA.Ref.DataImplementation.Values
