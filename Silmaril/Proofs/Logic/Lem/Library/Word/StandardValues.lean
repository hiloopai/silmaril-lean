module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Library.Word.Correspondence

/-! # Word operations in the two induced models of a standard Lem development -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Proofs
open Core Elaboration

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
          ToIsabelle.nativeEquiv (P.types p.types) δ _ value := by
  obtain ⟨hd, c, lookup, law⟩ := (d.word job found).2
  let _ := (Standard.wordProfile d.prepared.size).types d.prepared.types
  refine ⟨hd, c, lookup, fun args δ => ?_⟩
  have h := Symbol.reference_value hd c lookup args δ ⟨hd, c, lookup, law⟩
  exact ⟨fun V => (HOL4.FromLem.Family.read_eq ..).trans h, by
    rw [ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, ← h]; rfl⟩

end Silmaril.Logic.Lem.Library.Word.Proofs
