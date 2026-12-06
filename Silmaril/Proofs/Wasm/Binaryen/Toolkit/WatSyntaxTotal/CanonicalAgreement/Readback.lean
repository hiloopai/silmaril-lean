module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalAgreement.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatParseSound
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxSound
public import Silmaril.Wasm.Text.Core.Modules

@[expose] public section

/-! # Agreement and preservation through `ModuleT` determinism

Every reading certified by `Text.Core.ModuleT` (the canonical builder's soundness, the canonical
parser's soundness, the fallback's certificate) is a reading of the same functional relation
(`Text.Core.watSyntax_functional`), so any two successful readings of one tree agree.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem moduleT_eq {x : Text.SExp} {m m' : Wasm.Module} (h : Text.Core.ModuleT x m)
    (h' : Text.Core.ModuleT x m') : m = m' :=
  Text.Core.watSyntax_functional h h'

/-- **Tree-level agreement.** On a canonical tree of `m`, any successful `parseSupported?`
result is `m`. -/
theorem parseSupported?_canonical_eq {m m' : Wasm.Module} {x : Text.SExp}
    (hx : moduleSyntax? m = some x) (h : parseSupported? x = some m') : m' = m :=
  moduleT_eq (parseSupported?_sound h) (moduleSyntax?_sound hx)

theorem parseSupported?_eq_supportedWith :
    parseSupported? = supportedWith (fun x => parseCanonical? x .extended) := by
  funext x
  rfl

theorem canonicalSound_parseCanonical (p : CanonicalPolicy) :
    CanonicalSound (fun x => parseCanonical? x p) :=
  fun _ _ h => parseCanonical?_reifies h

theorem supportedWith_sound {P : Text.SExp → Option Wasm.Module} (hP : CanonicalSound P)
    {x : Text.SExp} {m : Wasm.Module} (h : supportedWith P x = some m) :
    Text.Core.ModuleT x m := by
  unfold supportedWith at h
  split at h
  · rename_i m₀ hm
    cases h
    exact moduleSyntax?_sound (hP hm)
  · obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact s.2

/-- **Preservation for all inputs.** If `Q` is sound and returns every result of `P`, then
`supportedWith Q` returns every result of `supportedWith P`. On trees where `P` fails and `Q`
succeeds, the fallback's earlier result (if any) is `Q`'s, by `ModuleT` determinism. -/
theorem supportedWith_preserves {P Q : Text.SExp → Option Wasm.Module}
    (hQ : CanonicalSound Q) (he : CanonicalExtends P Q) {x : Text.SExp} {m : Wasm.Module}
    (h : supportedWith P x = some m) : supportedWith Q x = some m := by
  unfold supportedWith at h ⊢
  cases hp : P x with
  | some m₀ =>
    rw [hp] at h
    cases h
    rw [he hp]
  | none =>
    rw [hp] at h
    cases hq : Q x with
    | none => exact h
    | some m' =>
      obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg some (moduleT_eq (moduleSyntax?_sound (hQ hq)) s.2)

/-- Two sound candidates never disagree where both readings succeed. -/
theorem supportedWith_agree {P Q : Text.SExp → Option Wasm.Module} (hP : CanonicalSound P)
    (hQ : CanonicalSound Q) {x : Text.SExp} {m m' : Wasm.Module}
    (h : supportedWith P x = some m) (h' : supportedWith Q x = some m') : m = m' :=
  moduleT_eq (supportedWith_sound hP h) (supportedWith_sound hQ h')

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
