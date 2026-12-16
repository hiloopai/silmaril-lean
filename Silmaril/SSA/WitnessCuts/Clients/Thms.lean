module

public import Silmaril.SSA.WitnessCuts.Clients.Defs
import Silmaril.Proofs.SSA.WitnessCuts.Clients

/-! # Exact partial exit obligations in Neel Krishnaswami's standard SSA calculus -/

public section
namespace SSA.WitnessCuts
open Ref SSA.Std BasePreservation.Escape
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}
    {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}

/-- No syntax or mode restriction on the semantic typing. -/
theorem Fits.of_typ (d : TypLab L t M) : Fits L t M := Proofs.fits d

/-- The middle label can have private names, ghost instructions and parallel code. -/
theorem Fits.transfer (d : Fits L t M) (e : AgreeLab t u M) : Fits L u M := Proofs.move d e

/-- No assumptions on termination, choice, the exit effects or prior typings. -/
theorem Fits.typing (d : Fits L t M) (h : Nonallocating t) :
    Proven (.lab .part L t (M.set .none)) := Proofs.typing h d

/-- Forget only the entry grade. Framed partial correctness is derivable from
the bare outcome test, even for unguarded recursive code. -/
theorem typing_iff (h : Nonallocating t) : Proven (.lab .part L t (M.set .none)) ↔ Fits L t M :=
  ⟨fun d => .of_typ (validLab_none_iff.mp
    (Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ a => a.elim) d)),
    fun d => d.typing h⟩

theorem Nonallocating.ren {s : RTm (model N) Γ l p} (h : Nonallocating s) (ρ : Ren Γ Δ) :
    Nonallocating (s.ren ρ) := Proofs.rename h ρ

end SSA.WitnessCuts
