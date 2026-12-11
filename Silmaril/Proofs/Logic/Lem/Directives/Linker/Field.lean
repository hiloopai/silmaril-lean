module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Defs
public import Silmaril.Logic.Lem.Resolution.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field.Proofs
open Core Elaboration

theorem spellings (s : Scope) (ts : Surface.Targets) (p : Surface.Path) (name : String) (k : Key) (x : String) :
    let out := s.install (annotateKey k) (.directive (.asciiRep ts .field p name))
    out.visible.fieldAt [x] = (if ts == .all && name == x then some k else s.visible.fieldAt [x]) ∧
    out.exports.fieldAt [x] = (if ts == .all && name == x then some k else s.exports.fieldAt [x]) := by
  have go (ns : Namespace) :
      (Namespace.table [] [] [] {sources := (k, .directive (.asciiRep ts .field p name)) :: ns.symbols.sources}).fieldAt [x] =
        (if ts == .all && name == x then some k else ns.fieldAt [x]) := by
    cases ts <;> try rfl
    have all : (Surface.Targets.all == .all) = true := rfl
    by_cases eq : name = x <;> simp [Namespace.fieldAt, Namespace.localField, Namespace.symbols, all, eq]
  exact ⟨go s.visible, go s.exports⟩

theorem shapes (s : Scope) (p : Surface.Path) (name : String) (k : Key) (m : Namespace)
    (hm : s.visible.ContainsModule (components p).dropLast m) :
    let out := s.install (annotateKey k) (.directive (.asciiRep .all .field p name))
    (∀ f, m.symbols.fieldKeys.lookup k = some f → out.exports.symbols.fieldKeys.lookup k = some f) ∧
    (∀ f, m.symbols.indexedFields.lookup k = some f → out.exports.symbols.indexedFields.lookup k = some f) := by
  cases m
  have copied := hm.moduleAt
  constructor <;> intro f h <;> simp only [Namespace.symbols] at h <;>
    simp [Scope.install, annotateKey, Scope.publish, Namespace.overlay, Namespace.symbols,
      Namespace.aliasFieldKeys, copied, h]

theorem agreement {D : TypeModel} {n} (b : Datatype.Adapter.Focus D n) (single : ∀ c, c = b.tag)
    (j : b.Slot) (δ : TyEnv n) (g : Val δ b.self → Val δ (b.arg j)) :
    g = (fun x => b.project δ x j) ↔ ∀ xs, g (b.build δ xs) = xs j := by
  constructor
  · rintro rfl xs
    exact b.project_build δ xs j
  · intro eq
    funext x
    have eta := b.extensional δ single (b.build δ (b.project δ x)) x (b.project_build δ (b.project δ x))
    exact (congrArg g eta.symm).trans (eq (b.project δ x))

end Silmaril.Logic.Lem.Directives.Linker.Field.Proofs
