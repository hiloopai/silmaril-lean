module

public import Silmaril.Logic.Lem.Reconstruction.Language.RetentionDefs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Retention

/-! # Valuation agreement and fresh definitions along the actual link -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration
variable {g u : Store} {w v : World} {D : TypeModel}

/-- Preserve old identities even when the continuation uses an
independently supplied map for the later store. -/
theorem Symbols.retains (a : Symbols g w) (b : Symbols u v) (i : Extension w v) (M : @Model D v.frag) :
    (a.read (M.reduct i.hom)).Retains (b.read M) :=
  Proofs.retains a b i M

/-- The new name in the designated interpretation denotes the
original body at every type assignment in the preceding world. -/
theorem Symbols.definition {k} {sig : Signature} {body : Body w.frag sig.scheme} {group}
    (b : Symbols (g.add [(k, sig.scheme)]) (w.extend k sig.scheme body group)) (hd : w.types = D)
    (x : (g.add [(k, sig.scheme)]).known k sig.scheme) :
    (b.read ((w.extend k sig.scheme body group).runtimeAt hd)).plain sig.scheme ⟨k, x⟩ =
      body.value (w.runtimeAt hd) :=
  Proofs.definition b hd x

end Silmaril.Logic.Lem.Reconstruction.Language
