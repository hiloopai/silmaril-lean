module

public import Silmaril.Logic.Lem.Directives.Linker.Presentation

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Proofs
open Elaboration

theorem published_alias (s : Scope) (d : Surface.DeclNode) (sym : Subject) (x : String) :
    let out := s.install (adminPub sym (.ascii x true)) d
    out.visible.values.lookup x = some sym.key ∧ out.exports.values.lookup x = some sym.key := by
  simp [Scope.install, Scope.publish, adminPub, Namespace.overlay, Namespace.values]

private theorem rows (s : Scope) (d : Surface.DeclNode) (sym : Subject) (op : Admin) :
    (s.install (adminPub sym op) d).visible.symbols.sources =
      (sym.key, d) :: s.visible.symbols.sources := by
  cases op <;> try rfl
  case ascii _ publicName => cases publicName <;> rfl

theorem published_metadata {s d sym op t} (m : Metadata s d sym op) (on : installs t d) :
    operations (s.install (adminPub sym op) (.directive d)).visible t sym =
      op :: operations s.visible t sym := by
  have same : (sym.kind == sym.kind) = true := by cases sym.kind <;> rfl
  simp [operations, annotations, rows, on, m.operation, same]

end Silmaril.Logic.Lem.Directives.Linker.Proofs
