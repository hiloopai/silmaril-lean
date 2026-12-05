module

public import Silmaril.Cerberus.Bmc.WitnessSmt.Defs
import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.Script

public section
namespace Silmaril.Cerberus.Bmc.WitnessSmt

open Silmaril.Logic.Smt

/-- Identifier names are distinct across both fields and all vertices. -/
theorem declarations_nodup (n : Nat) : ((declarations n).map Prod.fst).Nodup :=
  Proofs.nodup_declarations n

theorem encode_wellTyped {n : Nat} (w : Choices n) : WellTyped n (encode w) :=
  Proofs.encode_typed w

theorem encode_represents {n : Nat} (w : Choices n) : Represents (encode w) w :=
  Proofs.encode_represents w

theorem encode_inRange {n : Nat} (w : Choices n) : @InRange n (encode w) :=
  Proofs.represents_range (encode_represents w)

theorem decode_encode {n : Nat} (w : Choices n) : decode (encode w) (encode_inRange w) = w :=
  Proofs.decode_encode w (encode_inRange w)

/-- Decoding preserves the integer values at every declared selector and clock. -/
theorem decode_represents {n : Nat} {ρ : Model} (hs : WellTyped n ρ) (hr : @InRange n ρ) :
    Represents ρ (decode ρ hr) := Proofs.decode_represents hs hr

/-- Semantics of packaging assertions under the common witness declarations. -/
theorem script_holds_terms {n : Nat} {ρ : Model} {ts : List Term} :
    (CatSmt.script (declarations n) ts).Holds ρ ↔
      WellTyped n ρ ∧ ∀ t ∈ ts, t.eval (declarations n) ρ = some (.bool true) :=
  Proofs.holds_terms

/-- The common range assertions are equivalent to bounded selectors. -/
theorem eval_ranges_iff {n : Nat} {ρ : Model} (hs : WellTyped n ρ) :
    (∀ t ∈ ranges n, t.eval (declarations n) ρ = some (.bool true)) ↔ @InRange n ρ :=
  Proofs.ranges_iff hs

/-- All body terms evaluate to Booleans, whether or not their checks pass. -/
theorem body_eval_bool {n : Nat} {ρ : Model} {w : Choices n} (h : Represents ρ w) (x : Fixed n)
    (t : Term) (ht : t ∈ bodyTerms x) : ∃ b, t.eval (declarations n) ρ = some (.bool b) :=
  Proofs.body_eval_bool h x t ht

/-- Every sorted model representing these choices passes the script exactly
when the choices pass BaseWitness and all ordinary pinned RC11 checks. -/
theorem script_holds_iff {n : Nat} {ρ : Model} {w : Choices n} (x : Fixed n)
    (hs : WellTyped n ρ) (hr : Represents ρ w) : (script x).Holds ρ ↔ Passes x w :=
  Proofs.holds_iff x hs hr

/-- The assertions force the RF selector of every event into the finite carrier. -/
theorem decode_of_holds {n : Nat} {ρ : Model} {x : Fixed n} (h : (script x).Holds ρ) :
    ∃ hr : @InRange n ρ, Represents ρ (decode ρ hr) ∧ Passes x (decode ρ hr) :=
  Proofs.decode_of_holds h

/-- A satisfying model exists exactly when some RF/clock choices satisfy the
BaseWitness checker and the pinned ordinary CAT checks on the fixed inputs. -/
theorem script_sat_iff {n : Nat} (x : Fixed n) : (script x).Sat ↔ ∃ w : Choices n, Passes x w :=
  Proofs.sat_iff x

end Silmaril.Cerberus.Bmc.WitnessSmt
