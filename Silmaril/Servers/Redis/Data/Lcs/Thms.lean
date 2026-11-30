module

public import Silmaril.Servers.Redis.Data.Lcs.Defs
import Silmaril.Proofs.Servers.Redis.Data.Lcs.Basic

public section

namespace Silmaril.Servers.Redis.Data.Lcs

theorem atomic_preserves_store {config : Config} {store next : Store} {command : Command}
    {response : Response} (h : atomic config store command response next) : next = store :=
  (congrArg Prod.snd h).symm

/-- The executable row calculation follows the deterministic prefix recurrence. -/
theorem align_eq (left right : Bytes) :
    align left right = bestRev left.reverse right.reverse :=
  Proofs.Servers.Redis.Data.Lcs.align_eq left right

/-- The selected bytes occur as a subsequence of both inputs, and no common
subsequence is longer. -/
theorem witness_isLcs (left right : Bytes) : IsLcs left right (witness left right) :=
  Proofs.Servers.Redis.Data.Lcs.witness_isLcs left right

theorem length_eq_witness (left right : Bytes) : length left right = (witness left right).length :=
  Proofs.Servers.Redis.Data.Lcs.length_eq_witness left right

/-- LEN and the base form return the same errors and agree on successful lengths. -/
theorem len_agrees_with_base (config : Config) (store : Store) (left right : Key) :
    reply config store (.len left right) =
      (reply config store (.base left right)).map
        (fun result => match result with
         | .bulk bytes => .integer bytes.length
         | result => result) :=
  Proofs.Servers.Redis.Data.Lcs.len_agrees_with_base config store left right

theorem align_fit (left right : Bytes) :
    RunsFit left.length right.length (align left right) :=
  Proofs.Servers.Redis.Data.Lcs.align_fit left right

theorem index_fit {leftBound rightBound : Nat} {alignment : Alignment}
    (h : RunsFit leftBound rightBound alignment) (minimum : Nat) (withMatchLen : Bool) :
    MatchesFit withMatchLen minimum leftBound rightBound (index alignment minimum withMatchLen) :=
  Proofs.Servers.Redis.Data.Lcs.index_fit h minimum withMatchLen

/-- The sum of reported widths is bounded by the full length and equals it
when the threshold retains every positive-width run. -/
theorem index_widths (alignment : Alignment) (minimum : Nat) (withMatchLen : Bool) :
    let total := ((index alignment minimum withMatchLen).map Match.width).sum
    total ≤ (reversedBytes alignment).length ∧
      (minimum ≤ 1 → total = (reversedBytes alignment).length) :=
  Proofs.Servers.Redis.Data.Lcs.index_widths alignment minimum withMatchLen

/-- Filtering runs leaves the IDX total equal to the full witness length. -/
theorem idx_of_prepare {config : Config} {store : Store} {left right : Key}
    {operand : Option Int} {a b : Bytes} {minimum : Nat} (withMatchLen : Bool)
    (h : prepare config store left right operand = .ok (a, b, minimum)) :
    reply config store (.idx left right operand withMatchLen) =
      .ok (.index (index (align a b) minimum withMatchLen) (witness a b).length) := by
  simp [reply, h, ← length_eq_witness, length]

theorem workspace_index_bound (config : Config) (left right : Nat)
    (ready : checkWorkspace config left right = .ok ()) :
    (left + 1) * (right + 1) ≤ 2 ^ 32 :=
  Proofs.Servers.Redis.Data.Lcs.workspace_index_bound config left right ready

end Silmaril.Servers.Redis.Data.Lcs
