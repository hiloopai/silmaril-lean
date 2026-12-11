module

public import Silmaril.Logic.Lem.Reconstruction.Meaning.Defs
public import Silmaril.Logic.Lem.Reconstruction.Standard
public import Silmaril.Logic.Lem.Scheduling.Defs
import Silmaril.Logic.Lem.Resolution.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Standard

public section
namespace Silmaril.Logic.Lem.Reconstruction.Proofs
open Core Elaboration

theorem standard_eq {t ss fs} {p : Standard.Prepared t} (b : Batch [] (World.start p.rules p.types))
    (hf : List.Forall₂ FileGrammar ss fs) (hb : b.Typed p.rules.target fs)
    (d : SourceDevelopmentWith p.rules p.types ss) :
    b.standard p hf hb = ⟨p, d⟩ ↔ eraseBuild d.development = b := by
  cases d with
  | mk inputs parsed a =>
    cases Except.ok.inj ((parseSources_iff.mpr hf).symm.trans parsed)
    constructor
    · intro eq
      have h := eq_of_heq (Standard.Linked.mk.inj eq).2
      have e := eq_of_heq (SourceDevelopmentWith.mk.inj h).2
      rw [← e, Batch.erase_recover]
    · intro h
      have e : b.recover hb = a := eraseBuild_injective ((b.erase_recover hb).trans h.symm)
      unfold Batch.standard; rw [e]

theorem resumed {t ss more} {d : Standard.Linked t ss} {next : Standard.Linked t (ss ++ more)}
    (ok : Standard.linkAfter d more = .ok next) :
    let a := eraseBuild d.development
    let ha := build_typed d.development
    Development.Continues d.development next.development ∧
    ∃ fs, List.Forall₂ FileGrammar more fs ∧
      ∃ (b : Batch d.development.exports d.development.world) (hb : b.Typed d.prepared.rules.target fs)
        (hf : List.Forall₂ FileGrammar (ss ++ more) (d.source.inputs ++ fs)),
        Scheduling.Schedule (a.exports.map Prod.fst) fs b.order ∧
        next = (a.append b).standard d.prepared hf (a.typed_append b ha hb) ∧
        (a.append b).link (a.typed_append b ha hb) = (a.link ha).comp (b.link hb) := by
  obtain ⟨fs, parsed, b, hb, joined, schedule, eq⟩ := after ok
  exact ⟨Standard.linkAfter_continues ok, fs, parseSources_iff.mp parsed, b, hb, parseSources_iff.mp joined,
    schedule, eq, Batch.link_append ..⟩

private theorem runtime_body {u v : World} (f : Extension u v) {s : Scheme}
    (c : v.frag.Const s) (b : Body u.frag s)
    (eq : ∀ δ, v.runtimeAt f.types_eq s c δ = @Term.value _ u.types _ _ u.runtime b δ)
    {D : TypeModel} (hv : v.types = D) (δ : TyEnv s.arity) :
    v.runtimeAt hv s c δ = @Term.value _ D _ _ (v.runtimeAt hv) (b.map f.hom) δ := by
  have hu := f.types_eq.symm.trans hv
  cases hu
  simp only [Term.value, Term.eval_map, Extension.runtime_reduct]
  exact eq δ

theorem ordinary_value {t reg w fs key ns spec rhs path} (a : Build t reg w fs)
    (defined : Defines a.world key ns spec rhs) (pub : (publicNames a.exports).Resolves path key) :
    ∃ (sig : Elaboration.Signature) (v : Shallow.Value a path sig.scheme) (body : Body a.world.frag sig.scheme),
      Shallow.value? a path sig.scheme = some v ∧ v.key = key ∧
      Lowers a.world ns sig.params [] Fin.elim0 rhs.val sig.result body.erase ∧
      ∀ δ, v.apply δ = @Term.value _ w.types _ _ (a.world.runtimeAt a.files.extension.types_eq) body δ := by
  obtain ⟨sig, u, b, f, c, _, _, _, lowers, found, h, _⟩ := defined
  let v : Shallow.Value a path sig.scheme := ⟨key, pub, c, found⟩
  exact ⟨sig, v, b.map f.hom, v.find, rfl, lowers, runtime_body f c b h _⟩

theorem source_value {t ss fs} {p : Standard.Prepared t} (b : Batch [] (World.start p.rules p.types))
    (hf : List.Forall₂ FileGrammar ss fs) (hb : b.Typed p.rules.target fs) {k ts binding n rhs path}
    (src : InSources fs k (.value (.plain ts binding))) (on : selected p.rules.target ts = true)
    (name : bindingRhs binding = some (n, rhs)) (pub : (publicNames b.exports).Resolves path (k ++ [n.val])) :
    let a := (b.standard p hf hb).development
    (∃ (ns : Namespace) (sig : Elaboration.Signature) (v : Shallow.Value a path sig.scheme)
        (body : Body a.world.frag sig.scheme),
      Shallow.value? a path sig.scheme = some v ∧ v.key = k ++ [n.val] ∧
      Lowers a.world ns sig.params [] Fin.elim0 rhs.val sig.result body.erase ∧
      ∀ δ, v.apply δ = @Term.value _ p.types _ _ (a.world.runtimeAt a.files.extension.types_eq) body δ) ∨
    Adapted a.world k (.value (.plain ts binding)) := by
  rcases (b.recover hb).defined src on with ⟨_, _, ns, _, same, defn⟩ | install
  · cases Option.some.inj (same.symm.trans name)
    exact .inl ⟨ns, ordinary_value (b.recover hb) defn pub⟩
  · exact .inr install

end Silmaril.Logic.Lem.Reconstruction.Proofs
