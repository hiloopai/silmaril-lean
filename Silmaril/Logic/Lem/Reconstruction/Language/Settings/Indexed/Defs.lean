module

public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Headers
public import Silmaril.Logic.Lem.Reconstruction.Language.Datatypes
public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Defs

/-! # Source identities of length-indexed representation templates -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed
open Core Elaboration Directives.Linker

/-- Freeze one visible record declaration and slot. Ordinary selectors
take precedence, just as in `Namespace.HasSelectorAt`. The original
record supplies the parameter names and the complete width domain. -/
structure Selector (t : Surface.Target) (s : Scope) (id : Surface.Path) where
  owner : Key
  decl : Surface.TypeDef
  slot : Fin (Datatypes.fields decl).length
  env : Datatype.Source.Env
  member : Datatypes.Member true owner env decl [((Datatypes.fields decl).get slot).2]
  key : Key
  label : key = owner ++ [((Datatypes.fields decl).get slot).1.val]
  found : s.visible.fieldAt (components id) = some key
  source : ∃ m ds, s.visible.ContainsModule (components id).dropLast m ∧
    (owner ++ [decl.name.val], Surface.DeclNode.types ds) ∈ m.symbols.sources ∧ decl ∈ ds ∧
    m.symbols.fieldKeys.lookup key = none ∧ m.symbols.indexedFields.lookup key = some member.binding
  free : Field.locked t s.visible id key = false

variable {t : Surface.Target} {s : Scope} {id : Surface.Path}

def Selector.sig (f : Selector t s id) : Numeric.Source.Signature :=
  let p := Datatype.Source.profile f.decl.params
  ⟨⟨p.types, p.lengths⟩, ⟨[], f.member.binding.body⟩⟩

theorem Selector.visible (f : Selector t s id) (ν : Numeric.Assignment f.sig.params.sizes.length)
    {n} (σ : Fin f.sig.params.types.length → Ty n) :
    s.visible.HasSelectorAt id (.named (Datatypes.head f.owner f.decl) ν σ) (f.member.binding.specialize ν) := by
  obtain ⟨m, _, hm, _, _, plain, seen⟩ := f.source
  exact ⟨f.key, m, f.found, hm, .inr ⟨plain, f.member.binding, seen, ν, σ, rfl, rfl⟩⟩

/-- A pending family is a local, frozen specification. A live family
keeps its identity, range and ordered dictionary prefix. Printer-only
publications also leave the store unchanged. -/
inductive Subject (t : Surface.Target) (g : Store) (s : Scope)
    (id : Surface.Path) (xs : List Surface.Name) (e : Surface.Expr) :
    Surface.Component → Numeric.Source.Signature → Publication → Store → Type where
  | pending {x} (q : Numeric.Class.Qualified) :
      TemplateAt t s (.directive (.termRep t .function id xs (.replacement e)))
        (s.key x) none xs.length (Field.template xs e) →
      g.Vacant (s.key x) → s.pending.lookup x = none → s.pendingFamilies.lookup x = some q.lower →
      (Numeric.Class.specifications g.numeric).lookup (s.key x) = some q →
      Subject t g s id xs e .function q.plain {families := [x]} (Qualified.record g (.signature (s.key x) q))
  | live {k pub} (q : Numeric.Class.Qualified) :
      TemplateAt t s (.directive (.termRep t .function id xs (.replacement e)))
        k none xs.length (Field.template xs e) →
      (Numeric.Class.signatures g.numeric).lookup k = some q →
      (pub = annotateKey k ∨ Recorded s (External.slot false k) pub) →
      Subject t g s id xs e .function q.plain pub g
  | field (f : Selector t s id) : Subject t g s id xs e .field f.sig (annotateKey f.key) g

end Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed
