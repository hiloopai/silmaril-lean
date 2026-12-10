module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Library.Word.Correspondence
import Silmaril.Proofs.Logic.Lem.Library.Word.StandardValues

/-! # Word operations in the two induced models of a standard Lem development -/

public section
namespace Silmaril.Logic.Lem.Library.Word
open Core Elaboration

/-- The source job and catalogue lookup suffice. A single symbol works for
every type substitution in both induced models. The source selection
determines the operation, including the field bounds and the HOL4 index
choice. No interpretation of foreign text is assumed. -/
theorem standard_values {t sources s span name ty} {e : Symbol} (d : Standard.Linked t sources)
    (job : Job.install s ⟨span, .spec name none ty⟩ e.publication ∈ d.development.files.jobs)
    (found : find? t (s.key name.val) = some e) :
    let p := d.prepared
    let P := Standard.wordProfile p.size
    let v := d.development.world.frame
    letI := P.types p.types
    ∃ (hd : v.types = P.types p.types) (c : v.frag.Const e.scheme),
      v.lookup e.key = some ⟨_, c⟩ ∧
      ∀ {n} (args : Fin e.scheme.arity → Ty n) (δ : TyEnv n),
        let r : Ref v.frag n := ⟨e.scheme, c, args⟩
        let value := e.instanceValue p.backend P p.types args δ
        (∀ V, HOL4.FromLem.Family.read V (.global r) e.name (v.runtimeAt hd) δ = value) ∧
        ToIsabelle.value (ToIsabelle.encodeTable (v.runtimeAt hd)) (.global r) δ =
          ToIsabelle.nativeEquiv (P.types p.types) δ _ value :=
  Proofs.standard_values d job found

end Silmaril.Logic.Lem.Library.Word
