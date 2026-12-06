module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalAgreement.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalAgreement.Readback

/-! # Agreement on canonical trees and preservation under canonical-parser extension

* **Tree-level agreement** (`parseSupported?_canonical_eq`): on a canonical tree
  `moduleSyntax? m = some x`, any successful `parseSupported? x` is `m`. A read-back theorem
  therefore only needs to prove *success*, by either the canonical parser or the fallback.
* **Preservation transfer** (`supportedWith_preserves`): a sound candidate canonical parser `Q`
  that returns every result of `P` preserves every successful `supportedWith P` result on **all**
  inputs, through the unchanged fallback and `ModuleT` determinism. The production composition is
  `supportedWith (parseCanonical? · .extended)` (`parseSupported?_eq_supportedWith`), and the
  canonical parser is sound under every policy (`canonicalSound_parseCanonical`).

The concrete extension (legacy policy to `CanonicalPolicy.extended`) is proved in
`CanonicalExtension`.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit

/-- **Tree-level agreement.** -/
theorem parseSupported?_canonical_eq {m m' : Wasm.Module} {x : Text.SExp}
    (hx : Wat.moduleSyntax? m = some x) (h : Wat.parseSupported? x = some m') : m' = m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseSupported?_canonical_eq hx h

theorem parseSupported?_eq_supportedWith :
    Wat.parseSupported? = supportedWith (fun x => Wat.parseCanonical? x .extended) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseSupported?_eq_supportedWith

theorem canonicalSound_parseCanonical (p : Wat.CanonicalPolicy) :
    CanonicalSound (fun x => Wat.parseCanonical? x p) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.canonicalSound_parseCanonical p

theorem supportedWith_sound {P : Text.SExp → Option Wasm.Module} (hP : CanonicalSound P)
    {x : Text.SExp} {m : Wasm.Module} (h : supportedWith P x = some m) :
    Text.Core.ModuleT x m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.supportedWith_sound hP h

/-- **Preservation for all inputs** under a sound extension. -/
theorem supportedWith_preserves {P Q : Text.SExp → Option Wasm.Module}
    (hQ : CanonicalSound Q) (he : CanonicalExtends P Q) {x : Text.SExp} {m : Wasm.Module}
    (h : supportedWith P x = some m) : supportedWith Q x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.supportedWith_preserves hQ he h

theorem supportedWith_agree {P Q : Text.SExp → Option Wasm.Module} (hP : CanonicalSound P)
    (hQ : CanonicalSound Q) {x : Text.SExp} {m m' : Wasm.Module}
    (h : supportedWith P x = some m) (h' : supportedWith Q x = some m') : m = m' :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.supportedWith_agree hP hQ h h'

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
