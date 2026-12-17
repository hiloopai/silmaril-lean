module

public import Silmaril.SSA.RoundNames.Nested.Defs
import Silmaril.Proofs.SSA.RoundNames.Nested.Order

public section
namespace SSA.Pool.RoundNames.Nested
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Designated.SC.Std

variable {x w a : 𝔸} {D : Finset 𝔸}

theorem precise (R : Formula 𝔸) : Precise meaning R :=
  Proofs.precise R

theorem equivariant (π : FinPerm 𝔸) (R : Formula 𝔸) (p : Resource 𝔸) (ok : p ∈ meaning R) :
    π • p ∈ meaning (π • R) :=
  Proofs.equivariant π R p ok

theorem point_names (x : 𝔸) (v : Val 𝔸) : supp (point x v) = insert x v.names :=
  Proofs.point_names x v

/-- The intervening hidden states do not even change the five-clause
pool order. This is equality beside every admissible named observer. -/
theorem equivalent (hx : x ∈ D) (hw : w ∈ D) :
    EquivRet (machine 𝔸) meaning D (hide x w) (clear x) (point x (.num 0)) :=
  Proofs.equivalent hx hw

theorem target_apart {t : 𝔸} (addr : w ≠ x) (id : w ≠ t) :
    Apart w (Cfg.one Tbl.nil t (clear x) (point x (.num 0)) none) :=
  Proofs.target_apart addr id

end SSA.Pool.RoundNames.Nested
