module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Whole.Defs

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Union.Proofs
open Core Elaboration

variable {t : Surface.Target} {w v : World} {s : Scope} {d : Surface.Decl} {pub : Publication}
    {f : Extension w v}

private theorem written {k fresh ls e} (h : Linker.Whole.Written t s d k fresh ls e) :
    ¬ IsDirective d.val := by
  cases h with
  | rep eq _ => rw [eq]; intro h; cases h
  | binding b _ _ _ => cases d; intro h; cases h <;> cases b

private theorem preserved (h : Preserves t w.frame s d pub w.frame) : ¬ IsDirective d.val := by
  cases d
  cases h with
  | spec p | ignore p => cases p; intro h; cases h
  | typeRep p => cases p with | typeRep k => cases k; intro h; cases h
  | metadata p valid _ =>
    cases p with
    | admin _ k => cases k <;> intro h <;> cases h; cases valid

theorem header {xs} (h : Linker.Whole.Header t s f d pub xs) : ¬ IsDirective d.val := by
  cases h with
  | direct _ h =>
    rcases h with h | ⟨_, k, _⟩ | ⟨k, _⟩
    · exact preserved h
    · cases d; cases k; intro h; cases h
    · cases d; cases k <;> intro h <;> cases h
  | libraryRename => intro h; cases h
  | sorts a => rw [a.original]; intro h; cases h
  | @special _ _ _ _ spec => rw [spec.original]; intro h; cases h
  | replacement _ _ _ h _ | fresh _ _ _ _ _ _ h => exact written h
  | operator _ _ eq _ _ _ => rw [eq]; intro h; cases h

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Union.Proofs
