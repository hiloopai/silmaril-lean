module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Reduction
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Lookup

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

set_option maxHeartbeats 3000000

theorem rowTerms (s : Bodies) : ∀ i,
    reify s.table [] 24 (un "guard!162" (ev (symbol i))) =
      some ⟨.bool,Term.call₁ s.active (e i)⟩ ∧
    reify s.table [] 24 (un "etype!161" (ev (symbol i))) =
      some ⟨.kind,Term.call₁ s.kind (e i)⟩ ∧
    reify s.table [] 24 (un "rf_inv!155" (ev (symbol i))) =
      some ⟨.event,Term.call₁ s.inv (e i)⟩ ∧
    reify s.table [] 24 (un "co_clk!153" (ev (symbol i))) =
      some ⟨.int,Term.call₁ s.clock (e i)⟩ ∧
    reify s.table [] 24 (un "tid!163" (ev (symbol i))) =
      some ⟨.int,Term.call₁ s.tid (e i)⟩ ∧
    reify s.table [] 24 (un "rval!157" (ev (symbol i))) =
      some ⟨.payload,Term.call₁ s.rval (e i)⟩ ∧
    reify s.table [] 24 (un "wval!156" (ev (symbol i))) =
      some ⟨.payload,Term.call₁ s.wval (e i)⟩ := by
  apply allRanks
  intro a
  cases a <;> repeat' first | apply And.intro | resolve_refl

theorem edgeTerms (s : Bodies) : ∀ i j,
    reify s.table [] 24 (bin "po!152" (ev (symbol i)) (ev (symbol j))) =
      some ⟨.bool,rel s.po i j⟩ ∧
    reify s.table [] 24 (bin "same_loc!154" (ev (symbol i)) (ev (symbol j))) =
      some ⟨.bool,rel s.loc i j⟩ ∧
    reify s.table [] 24 (bin "sb!183" (ev (symbol i)) (ev (symbol j))) =
      some ⟨.bool,rel s.sb i j⟩ ∧
    reify s.table [] 24 (bin "sw!178" (ev (symbol i)) (ev (symbol j))) =
      some ⟨.bool,rel s.sw i j⟩ ∧
    reify s.table [] 24 (bin "hb!177" (ev (symbol i)) (ev (symbol j))) =
      some ⟨.bool,rel s.hb i j⟩ ∧
    reify s.table [] 24 (bin "mo!176" (ev (symbol i)) (ev (symbol j))) =
      some ⟨.bool,rel s.mo i j⟩ ∧
    reify s.table [] 24 (bin "fr!175" (ev (symbol i)) (ev (symbol j))) =
      some ⟨.bool,rel s.fr i j⟩ ∧
    reify s.table [] 24 (bin "eco!174" (ev (symbol i)) (ev (symbol j))) =
      some ⟨.bool,rel s.eco i j⟩ := by
  apply allRanks
  intro a
  apply allRanks
  intro b
  cases a <;> cases b <;> repeat' first | apply And.intro | resolve_refl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
