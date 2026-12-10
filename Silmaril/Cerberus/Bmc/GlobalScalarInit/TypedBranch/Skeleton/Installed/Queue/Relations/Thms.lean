module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Certificate

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations
open Silmaril.Logic.Smt Packet

/-- Extending a decoded display by fresh definitions preserves lookup
of every earlier binding, including the implicit SC clock. -/
theorem extension {ds es : Rows} {old new : Table} (small : interpret ds = some old)
    (big : interpret es = some new) (sub : ∀ d ∈ ds, d ∈ es)
    (fresh : new.all (fun p => (numeral (.atom p.1)).isNone) = true) : Extends old new :=
  Proofs.extension small big sub fresh

/-- Successful elaboration retains the identical typed term, including
its resolved function bodies, for any local scope and fuel. -/
theorem weaken {old new : Table} (h : Extends old new) (env : Locals) (k : Nat) (r : SE) :
    ∀ t, reify old env k r = some t → reify new env k r = some t :=
  Proofs.weaken h env k r

/-- The original definitions and SC declaration resolve unchanged.
Every old occurrence has the same elaboration under the larger table. -/
theorem conservative :
    Extends table extended ∧ Preserves extended display ∧
    ∀ r ∈ roots, formula extended r.2 = formula table r.2 :=
  ⟨Proofs.conservative,fun d hd => Queue.preserves Proofs.interpreted d
    (Proofs.mem_bodies.mpr (.inr hd)),Proofs.original⟩

/-- The additional grid positions and the exact ordered union.
The complement consists of the scalar prefix and nine payload roots. -/
theorem coverage :
    (∀ r, r ∈ combined ↔ r ∈ roots ∨ r ∈ bulk) ∧
    bulk.map Prod.fst = List.range' 710 1001 ∧
    combined.map Prod.fst = selected ∧ selected.Pairwise (· < ·) ∧ selected.length = 1526 ∧
    remaining.length = 188 ∧ ∀ i, i ∈ remaining ↔ i < 1714 ∧ i ∉ selected :=
  ⟨fun _ => Proofs.union_rows,Proofs.bulk_slots,Proofs.coverage⟩

/-- Single closed witness on the union. All 46 displayed bodies are
preserved on every argument tuple, including unobserved pairs. -/
theorem certified :
    additional.length = 18 ∧ bodies.length = 46 ∧ (bodies.map Prod.fst).Pairwise (· < ·) ∧
    interpret bodies = some extended ∧ Preserves extended bodies ∧ AllTrue extended chosen combined :=
  ⟨Proofs.display_order.1,Proofs.display_order.2.1,Proofs.display_order.2.2,
    Proofs.interpreted,Queue.preserves Proofs.interpreted,Proofs.all_true⟩

/-- Transport to original installed lookups. Every new position also
agrees with its Generic occurrence and the earlier attachment survives. -/
theorem linked {ins gen defs} {t : Tape} (h : link ins gen defs = some t) :
    Linked ins gen defs t := Proofs.linked h

/-- With the larger display, both null choices still reproduce the
seven rows. The alternative still fails the field equations. -/
theorem observations :
    readout extended chosen = some observed ∧ readout extended counter = some observed ∧
    ¬ AllTrue extended counter fields :=
  ⟨Proofs.sample.1,Proofs.sample.2,Proofs.sample_limit⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations
