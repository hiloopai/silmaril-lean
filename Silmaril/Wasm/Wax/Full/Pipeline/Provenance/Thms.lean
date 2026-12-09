module

public import Silmaril.Wasm.Wax.Full.Pipeline.Provenance.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Pipeline.Provenance.StableAcrossRuns

public section

/-! # The indexed `stableAcrossRuns` against its list specification

`stableAcrossRuns` (`Pipeline.Provenance`, used by `Pipeline.ownerParity` for generated
type declarations) builds, per reference, a hash map from each top-level name to its first
declaration and its number of declarations, then checks each selected combined declaration
against it. `stableAcrossRuns_iff` states it is exactly the list specification: every
combined top-level declaration `(n, d)` with `n` in `stable` is found by `List.lookup` in
every reference's top-level declarations (`topDecls`), with the same whole `TopDef` (its
entire recursion group, or its alias type), and that reference declares the name `n`
exactly once. `stableAcrossRuns_decl` is the one-name form: such a declaration is the
reference's only declaration of that name.

Scope:
* Names are compared with `String`'s `==` (lawful); definitions with `TopDef`'s derived
  decidable equality, so "the same `TopDef`" is propositional equality of the text
  definition, recursion group included.
* Nothing here concerns the type environment of a run, declaration order or index
  positions, the resolved or compiled module, or whether two equal definitions denote the
  same type in each configuration: only these lists of top-level declarations. -/

namespace Silmaril.Wasm.Wax.Full.Pipeline.Provenance

theorem stableAcrossRuns_iff (stable : Std.HashSet String) (fs : List Target.Text.ModuleField)
    (rfs : List (List Target.Text.ModuleField)) :
    stableAcrossRuns stable fs rfs = true ↔
      ∀ rf ∈ rfs, ∀ p ∈ (topDecls fs).filter (fun q => stable.contains q.1),
        (topDecls rf).lookup p.1 = some p.2 ∧ ((topDecls rf).filter (·.1 == p.1)).length = 1 :=
  Silmaril.Proofs.Wasm.Wax.Full.Pipeline.Provenance.stableAcrossRuns_iff stable fs rfs

theorem stableAcrossRuns_decl {stable : Std.HashSet String} {fs : List Target.Text.ModuleField}
    {rfs : List (List Target.Text.ModuleField)} (h : stableAcrossRuns stable fs rfs = true)
    {n : String} {d : TopDef} (hd : (n, d) ∈ topDecls fs) (hs : stable.contains n = true) :
    ∀ rf ∈ rfs, (topDecls rf).lookup n = some d ∧ ∀ e, (n, e) ∈ topDecls rf → e = d :=
  Silmaril.Proofs.Wasm.Wax.Full.Pipeline.Provenance.stableAcrossRuns_decl h hd hs

end Silmaril.Wasm.Wax.Full.Pipeline.Provenance
