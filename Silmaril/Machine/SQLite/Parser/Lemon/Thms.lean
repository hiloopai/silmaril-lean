module

public import Silmaril.Machine.SQLite.Parser.Lemon.Defs

public section
namespace Silmaril.Machine.SQLite.Parser.Lemon

open Silmaril.Machine.Lemon.Compilation

/-- SQLite's generated release wrapper has no early null return. -/
theorem null_free_not_admitted {V W O D : Type} (sem : Semantics V W O D)
    (tables : Tables) (artifact : Artifact) (callback : Silmaril.X86.Word)
    (state : World V D W) (s : Silmaril.X86.Sse9.XState) :
    ¬ (sem.spec tables artifact).ready (.free callback 0) state s := by
  simp [Spec.ready, Semantics.spec, layout]

end Silmaril.Machine.SQLite.Parser.Lemon
