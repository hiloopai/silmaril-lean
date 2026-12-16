module

public import Silmaril.SSA.Krishnaswami9BA.Conc.TermNode.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Conc.Model.Thms
import Silmaril.Proofs.SSA.KrishnaswamiBridge.Conc.TermNode

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/TermNode.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

namespace SSA.Ref.Interpretation

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- The names of the element of a name are that name. -/
theorem NameTy.supp_of {J : Interpretation 𝔸 S W} {b : S.Base} (N : NameTy J b) (a : 𝔸) :
    supp (𝔸 := 𝔸) (N.of a) ⊆ {a} :=
  NameTy.proof_supp_of N a

end SSA.Ref.Interpretation
