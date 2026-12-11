module

public import Silmaril.Logic.Lem.Reconstruction.Meaning.Defs
public import Silmaril.Logic.Lem.Reconstruction.Standard
public import Silmaril.Logic.Lem.Scheduling.Standard
import Silmaril.Proofs.Logic.Lem.Reconstruction.Meaning

/-! # Character grammar, dependency order and meaning of whole Lem sources -/

public section
namespace Silmaril.Logic.Lem.Reconstruction
open Core Elaboration

/-- With the prepared policy fixed, equality of candidates characterizes equality
of the entire linked object, including its imports, interpretations and goals. -/
theorem Batch.standard_eq {t ss fs} {p : Standard.Prepared t} (b : Batch [] (World.start p.rules p.types))
    (hf : List.Forall₂ FileGrammar ss fs) (hb : b.Typed p.rules.target fs)
    (d : SourceDevelopmentWith p.rules p.types ss) :
    b.standard p hf hb = ⟨p, d⟩ ↔ eraseBuild d.development = b :=
  Proofs.standard_eq b hf hb d

/-- The successful checker supplies the grammar in input order, the actual plan
and priority schedule, and a typed candidate recovering the very same result. -/
theorem linkSources_meaning {t ss full rr profile} {d : Standard.Linked t ss}
    (ok : Standard.linkSources t ss full rr profile = .ok d) :
    let b := eraseBuild d.development
    Standard.prepare t d.source.inputs full rr profile = .ok d.prepared ∧
    Scheduling.Schedule [] d.source.inputs b.order ∧
    ∃ (hf : List.Forall₂ FileGrammar ss d.source.inputs) (hb : b.Typed d.prepared.rules.target d.source.inputs),
      b.standard d.prepared hf hb = d ∧
      b.link hb = ⟨d.development.files.extension.hom, d.development.obligations.map goal⟩ := by
  exact ⟨Standard.linkSources_prepared ok, Standard.linkSources_schedule ok,
    parseSources_iff.mp d.source.parsed, build_typed d.development,
    (Batch.standard_eq _ _ _ d.source).mpr rfl, (parsed_link d).2⟩

/-- Continue with the same policy. The suffix is scheduled against the prefix
exports. The prefix goals are renamed before the new goals are appended.
The adapted model reduct is bijective and preserves earlier named assertions. -/
theorem linkAfter_meaning {t ss more} {d : Standard.Linked t ss} {next : Standard.Linked t (ss ++ more)}
    (ok : Standard.linkAfter d more = .ok next) :
    let a := eraseBuild d.development
    let ha := build_typed d.development
    Development.Continues d.development next.development ∧
    ∃ fs, List.Forall₂ FileGrammar more fs ∧
      ∃ (b : Batch d.development.exports d.development.world) (hb : b.Typed d.prepared.rules.target fs)
        (hf : List.Forall₂ FileGrammar (ss ++ more) (d.source.inputs ++ fs)),
        Scheduling.Schedule (a.exports.map Prod.fst) fs b.order ∧
        next = (a.append b).standard d.prepared hf (a.typed_append b ha hb) ∧
        (a.append b).link (a.typed_append b ha hb) = (a.link ha).comp (b.link hb) :=
  Proofs.resumed ok

/-- An ordinary equation at an exported key has a retrievable native value.
Its lowered body in the final world computes this value at every instance.
Use `Build.defines` on a definition job to establish the first premise. -/
theorem ordinary_value {t reg w fs key ns spec rhs path} (a : Build t reg w fs)
    (defined : Defines a.world key ns spec rhs) (pub : (publicNames a.exports).Resolves path key) :
    ∃ (sig : Elaboration.Signature) (v : Shallow.Value a path sig.scheme) (body : Body a.world.frag sig.scheme),
      Shallow.value? a path sig.scheme = some v ∧ v.key = key ∧
      Lowers a.world ns sig.params [] Fin.elim0 rhs.val sig.result body.erase ∧
      ∀ δ, v.apply δ = @Term.value _ w.types _ _ (a.world.runtimeAt a.files.extension.types_eq) body δ :=
  Proofs.ordinary_value a defined pub

/-- A word installation in the erased chain determines both its source
signature and its value at every instance. No successful linker run or
native equation is required. -/
theorem Batch.source_word {t ss fs} {p : Standard.Prepared t} (b : Batch [] (World.start p.rules p.types))
    (hf : List.Forall₂ FileGrammar ss fs) (hb : b.Typed p.rules.target fs)
    {s l x ty} {e : Library.Word.Symbol} (job : Job.install s ⟨l, .spec x none ty⟩ e.publication ∈ b.chain.jobs)
    (found : Library.Word.find? t (s.key x.val) = some e) :
    Library.Word.Origin t s e (.spec x none ty) ∧
      e.Realized p.backend (Standard.wordProfile p.size) p.types b.world.frame := by
  rw [← b.chain.jobs_recover hb.2] at job
  exact (b.standard p hf hb).word job found

/-- A selected plain binding in the located files either has the ordinary
equation at this public spelling or must have gone through an adapter. -/
theorem Batch.source_value {t ss fs} {p : Standard.Prepared t} (b : Batch [] (World.start p.rules p.types))
    (hf : List.Forall₂ FileGrammar ss fs) (hb : b.Typed p.rules.target fs) {k ts binding n rhs path}
    (src : InSources fs k (.value (.plain ts binding))) (on : selected p.rules.target ts = true)
    (name : bindingRhs binding = some (n, rhs)) (pub : (publicNames b.exports).Resolves path (k ++ [n.val])) :
    let a := (b.standard p hf hb).development
    (∃ (ns : Namespace) (sig : Elaboration.Signature) (v : Shallow.Value a path sig.scheme)
        (body : Body a.world.frag sig.scheme),
      Shallow.value? a path sig.scheme = some v ∧ v.key = k ++ [n.val] ∧
      Lowers a.world ns sig.params [] Fin.elim0 rhs.val sig.result body.erase ∧
      ∀ δ, v.apply δ = @Term.value _ p.types _ _ (a.world.runtimeAt a.files.extension.types_eq) body δ) ∨
    Adapted a.world k (.value (.plain ts binding)) :=
  Proofs.source_value b hf hb src on name pub

/-- A selected source claim contributes an actual closed goal. Its validity
in both induced target institutions is equivalent to truth in the runtime
at its declaration. Selection alone does not imply validity. -/
theorem Batch.source_claim {t ss fs} {p : Standard.Prepared t} (b : Batch [] (World.start p.rules p.types))
    (hf : List.Forall₂ FileGrammar ss fs) (hb : b.Typed p.rules.target fs) {k kind ts n e}
    (src : InSources fs k (.claim kind ts n e)) (on : selected p.rules.target (claimTargets kind ts) = true) :
    let d := b.standard p hf hb
    ∃ q ∈ d.development.obligations, q.key = k ++ [n.val] ∧ q.kind = kind ∧ q.source = e ∧
      goal q ∈ (b.link hb).goals ∧ (goal q).2.sentence? = some q.sentence ∧
      (∀ V, ((Development.hol4 V).I.obj d.signature).Entails ∅ (HOL4.FromLem.Family.sentence V q.sentence) ↔
        q.body.sentence.holds (Development.runtime q.origin)) ∧
      ((Development.isabelle.I.obj d.signature).Entails ∅ (ToIsabelle.translate q.sentence) ↔
        q.body.sentence.holds (Development.runtime q.origin)) := by
  obtain ⟨q, mem, key, label, expr⟩ := (b.recover hb).claimed src on
  rw [b.link_recover hb]
  exact ⟨q, mem, key, label, expr, List.mem_map_of_mem mem, goal_sentence q, obligation_targets (b.recover hb) q⟩

end Silmaril.Logic.Lem.Reconstruction
