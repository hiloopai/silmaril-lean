module

public import Silmaril.SSA.EntryExchange.Example.Defs
public import Silmaril.SSA.RecordBasis.Example.Thms
import Silmaril.Proofs.SSA.EntryExchange.Example

/-! # The original equations on disjoint minimal heaps with an ambiguous argument

New clients and limits for Neel Krishnaswami's base §4.11. See the [guide](../README.md).
-/

public section

namespace SSA.EntryExchange.Example

open Ref SSA.Std HeapTypicality RecordBasis RecordSaturation

variable {m n : ℕ} {l : sig.LTy} {L : LTyR (model ℕ) [Loc] l}
  {t u : RTm (model ℕ) [Loc] l (.lab (.arr Loc))}

theorem binary_room (m n : ℕ) : Capacity [.z] ((side m).or (side n)) :=
  Proofs.binary_room m n

theorem hidden_room : Capacity [.z] (hidden family) :=
  Proofs.hidden_room

/-- Two unrelated proofs at any two of the countably many side predicates. -/
theorem combine (p : EqAt L t u (side m)) (q : EqAt L t u (side n)) :
    EqAt L t u ((side m).or (side n)) :=
  meet_of_capacity (binary_room m n) p q

/-- A single premise can range over all numbers. -/
theorem hide (d : EqAt L.wk t.wk u.wk family) : EqAt L t u (hidden family) :=
  ex_of_capacity hidden_room d

theorem populated (n : ℕ) : two 0 2 7 n ∈ (side n).sat (((), 0), 1) :=
  Proofs.populated n

/-- At distinct numbers the entire union survives the meet reduction. -/
theorem reduced (ne : m ≠ n) : Reduced (side m) (side n) := Proofs.reduced ne

/-- No identity-preserving dispatcher for these two domains, even
with frame-saturated exits and arbitrary grades. -/
theorem no_selector (ne : m ≠ n) {b : RTm (model ℕ) [Loc] (.prod (.arr Loc) (.arr Loc)) (.lab (.arr Loc))}
    {μ : Mode} {φ ψ θ : Fx}
    (typed : Der (specs ℕ) (effects ℕ)
      (.lab μ (.prod (.arr Loc ((side m).star .top) φ) (.arr Loc ((side n).star .top) ψ))
        b (.arr Loc ((side m).or (side n)) θ))) :
    ¬ EqAt (.arr Loc ((side m).or (side n)) .none)
      (.slet (.pair .stoup .stoup) b) .stoup ((side m).or (side n)) :=
  no_derived_dispatch (reduced ne) (δ := (((), 0), 1)) ⟨_, .inl (populated m)⟩ typed

theorem no_recovery : ¬ ∀ γ, ((hidden family).fam γ).Functional :=
  Proofs.no_recovery

/-- Rules out every key sort and every available determinate store. -/
theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [Loc] Loc Z) : ¬q.Covers family :=
  Proofs.no_packet q

/-- In the empty context, the original one-cell test still admits
no exchange sequence. This makes no claim about the equation itself. -/
theorem empty_limit : ¬ Staged (core (RecordBasis.Example.cell 0) (RecordBasis.Example.cell 1)) :=
  Proofs.empty_limit

end SSA.EntryExchange.Example
