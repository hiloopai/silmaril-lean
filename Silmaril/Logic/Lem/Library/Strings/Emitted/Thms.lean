module

public import Silmaril.Logic.Lem.Library.Strings.Emitted.Literal
public import Silmaril.Logic.Lem.Library.Strings.Emitted.Batch
public import Silmaril.Logic.Lem.Library.Strings.Emitted.Imports
import Silmaril.Proofs.Logic.Lem.Library.Strings.Emitted.Batch

/-! # From the ordered readback to each selected source sentence -/

public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted
open Elaboration

variable {r I fs base} {d : DevelopmentWith r I fs} {s : Source.Inputs d.world base}
  {rows : List Standard.VerifiedTargets.Emitted.Fields}

theorem obligation (ok : (check d s rows).isOk)
    {q : Obligation d.world} (mem : q ∈ d.obligations) (on : included q.key) :
    ∃ xs ∈ rows, ∃ o : Observation d s q.key xs, o.named.claim.obligation = q ∧ eval o.term = true :=
  Proofs.obligation ok mem on

theorem holds (ok : (check d s rows).isOk)
    {q : Obligation d.world} (mem : q ∈ d.obligations) (on : included q.key) :
    q.sentence.holds (Development.runtime d.world) ∧ q.body.sentence.holds (Development.runtime q.origin) := by
  obtain ⟨_,_,o,e,yes⟩ := obligation ok mem on
  have h := e ▸ o.sentence_iff.mp yes
  exact ⟨h,(Development.obligation_origin q).mp h⟩

/-- Quantify over active declarations in the input files. The obligation
has the original expression, including its source span. -/
theorem selected_sentence (ok : (check d s rows).isOk) {k kind ts n e}
    (src : InSources fs k (.claim kind ts n e)) (active : selected r.target (claimTargets kind ts))
    (on : included (k ++ [n.val])) :
    ∃ q ∈ d.obligations, q.key = k ++ [n.val] ∧ q.kind = kind ∧ q.source = e ∧
      q.sentence.holds (Development.runtime d.world) ∧ q.body.sentence.holds (Development.runtime q.origin) ∧
      ∃ xs ∈ rows, ∃ o : Observation d s q.key xs, o.named.claim.obligation = q ∧ eval o.term = true := by
  obtain ⟨q,h,hk,hc,he⟩ := d.claimed src active
  obtain ⟨last,first⟩ := holds ok h (hk.symm ▸ on)
  exact ⟨q,h,hk,hc,he,last,first,obligation ok h (hk.symm ▸ on)⟩

open HOL4.FromLem in
theorem targets (ok : (check d s rows).isOk)
    {q : Claim d.world} (h : q ∈ d.claims) (on : included q.key) (V : Family.Supply) :
    Family.family.holds ⟨_,d.world.runtime⟩ (Family.claim V q) ∧
      (ToIsabelle.translate q.term.close).holds (ToIsabelle.expand ⟨_,d.world.runtime⟩) := by
  have yes := (Development.concrete_iff q).mp (holds ok (d.obligation_mem h) on).1
  exact ⟨(Adapter.hol4_run_iff q V).mpr yes,(Adapter.isabelle_run_iff q).mpr yes⟩

end Silmaril.Logic.Lem.Library.Strings.Emitted
