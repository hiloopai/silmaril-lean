module

public import Silmaril.Logic.Lem.Surface.Defs

public section
namespace Silmaril.Logic.Lem.Surface

/-- A file request occurs exactly at a top-level source import, optionally
combined with open or include. This holds for arbitrary untyped files. -/
theorem File.mem_imports_iff (f : File) (p : Path) :
    p ∈ f.imports ↔ ∃ d ∈ f.decls, ∃ ps : List Path, p ∈ ps ∧
      (d.val = .modules .importOnly ps ∨ d.val = .modules .openImport ps ∨
       d.val = .modules .includeImport ps) := by
  simp only [File.imports, List.mem_flatMap]
  apply exists_congr fun d => and_congr_right fun _ => ?_
  cases d.val <;> simp <;> cases ‹ModuleAction› <;> simp

end Silmaril.Logic.Lem.Surface
