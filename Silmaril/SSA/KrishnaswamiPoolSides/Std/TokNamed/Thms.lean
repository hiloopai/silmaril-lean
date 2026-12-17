module

public import Silmaril.SSA.KrishnaswamiTokNamed.Std.TokNamed.Thms
public import Silmaril.SSA.KrishnaswamiPoolSides.Thread.PoolSides.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolSides.Std.TokNamed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/TokNamed.lean
   Revision efc4d371f26243b144b542219110dfae3b6fc4c4. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.SC.Std

open _root_.SSA.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
/-- A heap alone owns no token keys. -/
theorem tk_statePart (h : Heap 𝔸) : Pool.tk (statePart h) = ∅ :=
  Proofs.tk_statePart h

/-- Any two parts of the same body have equal key sets, even with unspecified heap values. -/
theorem Body.tk_eq : (φ : Body 𝔸) → ∀ p p' : Part 𝔸 (Heap 𝔸) (Fml 𝔸), p ∈ φ.sem → p' ∈ φ.sem →
    Pool.tk p = Pool.tk p' :=
  Proofs.Body.tk_eq

variable (𝔸) in
/-- (F⁺) Standard SC formula satisfaction determines the token keys. -/
theorem tokSame : Pool.TokSame (Designated.SC.Std.thr 𝔸).sem := fun φ p p' hp hp' =>
  Body.tk_eq φ.body p p' hp hp'

end SSA.SC.Std

namespace SSA.Std.Body
export _root_.SSA.SC.Std.Body (tk_eq)
end SSA.Std.Body
