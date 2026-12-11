module

public import Silmaril.Logic.Lem.ToIsabelle.Boolean.Example
import Silmaril.Logic.Lem.Shallow.Notation

namespace Silmaril.Logic.Lem.ToIsabelle.Boolean.Example.Proofs

open Core Elaboration

open scoped Silmaril.Logic.Lem.Shallow

private theorem proved {w : World} (c : Claim w) (e : w = extended)
    (h : (e ▸ c : Claim extended).term = assertion) (T : TypeModel) :
    @Claim.value _ T c = true := by
  cases e
  change c.term = assertion at h
  rw [Claim.value, h]
  exact by_eq T true (!false)

private theorem proved_run {w : World} (c : Claim w) (e : w = extended)
    (h : (e ▸ c : Claim extended).term = assertion) : c.run = true := by
  cases e
  exact proved c rfl h extended.types

private theorem link {fs} (parsed : parseSources sources = .ok fs)
    {b : Build .isabelle registry Library.Boolean.world fs}
    (linked : build .isabelle registry Library.Boolean.world fs.length fs = .ok b)
    {c : Claim b.world} (hc : b.claim? ["Transport", "equality_use"] = some c)
    (decl : declaration b = some (["Transport", "by_eq"], ⟨scheme, definition⟩))
    (kind : c.kind = .assertion) (e : b.world = extended)
    (h : (e ▸ c : Claim extended).term = assertion) : Verified registry :=
  ⟨fs, b, parsed, linked, decl, e, c, hc, kind, h, proved_run c e h, fun T =>
    ⟨proved c e h T, (claim_valid_iff T c).mpr (proved c e h T)⟩⟩

public theorem verified : Verified registry := by
  let b := Lem.Shallow.success (build .isabelle registry Library.Boolean.world client.2.val.length client.2.val)
    (by decide +kernel)
  let c := lem_claim% b.val ["Transport", "equality_use"]
  refine link client.2.property b.property c.found ?_ ?_ ?_ ?_
  all_goals lem_rfl

end Silmaril.Logic.Lem.ToIsabelle.Boolean.Example.Proofs
