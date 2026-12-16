module

public import Silmaril.SSA.IndexedConcurrent.Defs
public import Silmaril.SSA.IndexedKrishnaswami.Retract
public import Silmaril.SSA.IndexedProducts.Split
import Silmaril.Proofs.SSA.IndexedConcurrent.Retract

/-!
# Native normal forms for both indexed control grammars
-/

@[expose] public section

namespace SSA.Indexed

open Ref
open Silmaril.SSA.IndexedProducts (Split)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

namespace RControl

variable {Γ : Ctx S} {l : S.LTy} {p : S.CTy}

@[simp] theorem expand_quote (d : Dialect) (t : RTm I Γ l p) : (quote d t).expand = t :=
  Silmaril.Proofs.SSA.IndexedConcurrent.expand_quote_r d t

def split (d : Dialect) : Split (RControl d I Γ l p) (RTm I Γ l p) :=
  ⟨expand, quote d, expand_quote d⟩

end RControl

namespace CControl

variable {Γ : Ctx S} {l : S.LTy} {p : S.CTy}

@[simp] theorem expand_quote (d : Dialect) (t : CTm T Γ l p) : (quote d t).expand = t :=
  Silmaril.Proofs.SSA.IndexedConcurrent.expand_quote_c d t

def split (d : Dialect) : Split (CControl d T Γ l p) (CTm T Γ l p) :=
  ⟨expand, quote d, expand_quote d⟩

end CControl

end SSA.Indexed
