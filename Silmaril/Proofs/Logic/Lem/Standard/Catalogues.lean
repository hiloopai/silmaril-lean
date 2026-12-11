module

public import Silmaril.Logic.Lem.Standard.Dispatch

/-! # External specifications and sites never justify a plain binding -/

namespace Silmaril.Logic.Lem.Standard.Proofs
open Elaboration
variable {t : Surface.Target} (p : Prepared t)

private theorem noPlain {w s l ts b pub v}
    (h : p.catalogues.declaration w s ⟨l, .value (.plain ts b)⟩ pub v) : False := by
  rcases h with (rep | wait | absent | missing) | ((sites | basic | structural | desc) | word) | coll
  · obtain ⟨_, site, _⟩ := rep; cases site
  · cases wait
  · cases absent.1
  · rcases missing.1 with h | h <;> cases h
  · cases sites.1
  · cases basic.2 <;> cases ‹Library.Basic.Specifies ..›
  · cases structural.1
  · cases desc.2.1
  · cases word with
    | symbol src | inactive _ src => cases src
    | site found => simp [Library.Word.site?] at found
  · cases coll with | op _ _ _ _ _ _ src => cases src

public theorem external_iff (w s d pub v) :
    p.externalRules.declaration w s d pub v ↔ p.catalogues.declaration w s d pub v := by
  cases d with | mk l node =>
    cases node <;> try rfl
    cases ‹Surface.ValueDef› <;> try rfl
    exact ⟨False.elim, noPlain p⟩

public theorem catalogues_included : p.catalogues.Included p.externalRules := by
  refine ⟨rfl, ?_, fun w s d pub v => (external_iff p w s d pub v).mpr, ?_⟩ <;>
    intros <;> rcases ‹_ ∨ _› with (no | no | no | no) | ((no | no | no | no) | no) | no <;> contradiction

public theorem importReference {w ns ps ls Γ e a u}
    (h : p.importRules.expression w ns ps ls Γ e a u) :
    ∃ path k, e = .ident path ∧ ls.finIdxOf? path.root.val = none ∧ ns.Resolves (components path) k := by
  rcases h with (h | h) | h <;> try contradiction
  cases h with
  | @mk w i ns ps ls Γ path c u term law => exact ⟨_, _, rfl, law.1, c.resolves⟩

public theorem importBinding {w s l ts b pub v}
    (h : p.importRules.declaration w s ⟨l, .value (.plain ts b)⟩ pub v) :
    (bindingRhs b).isSome := by
  rcases h with (h | h) | h
  · cases h with | symbol spec => cases spec
  · exact h.elim
  · cases h with | binding _ _ _ shape _ => simp [shape]

end Silmaril.Logic.Lem.Standard.Proofs
