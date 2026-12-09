module

import Silmaril.Wasm.Wax.Full.Decompile.Names.Alloc.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Names.Alloc.Thms

/-! # Fixtures for identifier allocation, with the ASCII policy -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Names.AllocTests

meta section

def P : Policy := Policy.ascii

def src (s : String) : Request := { source := some s }
def anon : Request := {}
def exp (e : String) : Request := { exports := [e] }

/-! ## Candidates and freshening -/

-- Source names kept; anonymous entities get the default, suffixed from 2 as upstream.
#guard assign P .regular [] "f" [src "main", anon, anon, src "go"] == ["main", "f", "f_2", "go"]
-- A keyword source name is suffixed (upstream renames it with a warning).
#guard assign P .regular [] "f" [src "if", src "loop"] == ["if_2", "loop_2"]
-- A repeated source name is suffixed.
#guard assign P .regular [] "f" [src "main", src "main", src "main"] == ["main", "main_2", "main_3"]
-- A suffix that is itself taken moves on.
#guard assign P .regular [] "f" [src "f_2", anon, anon] == ["f_2", "f", "f_3"]
#guard assign P .regular [] "f" [src "f", anon, src "f_2"] == ["f", "f_2", "f_2_2"]
-- Export names: used when valid and not reserved; otherwise the default.
#guard assign P .regular [] "f" [exp "run", exp "memory", exp "has-dash"] == ["run", "f", "f_2"]
-- A source name wins over an export name.
#guard assign P .regular [] "f" [{ source := some "a", exports := ["b"] }] == ["a"]
-- An invalid source name falls back to the export, then to the default.
#guard assign P .regular [] "f" [{ source := some "1x", exports := ["b"] }, src "", src "_"] ==
  ["b", "f", "f_2"]
-- Non-ASCII names are outside the ASCII policy (the Wax policy accepts XID names).
#guard assign P .regular [] "f" [src "größe"] == ["f"]
-- Type names avoid the built-in type names too; regular names do not.
#guard assign P .type [] "t" [src "i32", src "func", src "point"] == ["i32_2", "func_2", "point"]
#guard assign P .regular [] "f" [src "i32"] == ["i32"]
-- Locals avoid the module names the body uses.
#guard assign P .regular ["x", "counter"] "x" [anon, src "counter", src "y"] ==
  ["x_2", "counter_2", "y"]

/-! ## Recovering indices -/

#guard indexOf? (assign P .regular [] "f" [src "main", anon, anon]) "f_2" == some 2
#guard indexOf? (assign P .regular [] "f" [src "main", anon, anon]) "main" == some 0
#guard indexOf? (assign P .regular [] "f" [src "main", anon, anon]) "if" == none

/-! ## Labels -/

#guard sanitize P "label$1" == some "label_1"
#guard sanitize P "0_bytes" == some "_0_bytes"
#guard sanitize P "'q" == some "_'q"
#guard sanitize P "a-b" == some "a_b"
#guard sanitize P "a--b" == none
#guard sanitize P "!!!" == none
#guard sanitize P "" == none
#guard sanitize P "é" == none
#guard sanitize P "-" == none

/-- Push labels from the outside in; return the names and the final stack. -/
def pushAll (srcs : List (Option String)) : List String × LabelStack :=
  srcs.foldl (fun (acc : List String × LabelStack) s =>
    let (n, st) := acc.2.push P s
    (acc.1 ++ [n], st)) ([], [])

-- Nested anonymous blocks, and a source label clashing with an enclosing one.
#guard (pushAll [none, none, some "l", some "loop$1"]).1 == ["l", "l_2", "l_3", "loop_1"]
-- Labels reserve no keywords.
#guard (pushAll [some "if"]).1 == ["if"]
-- Depth recovery: the innermost label is depth 0.
#guard ((pushAll [none, none, some "exit"]).2).depth? "exit" == some 0
#guard ((pushAll [none, none, some "exit"]).2).depth? "l" == some 2

end

end Silmaril.Wasm.Wax.Full.Decompile.Names.AllocTests
