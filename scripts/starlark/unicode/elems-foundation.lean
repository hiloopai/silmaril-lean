import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringElems

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Proofs.Languages.Starlark.Functions.Builtins

#guard stringByteElements "é🙂" = [0xC3, 0xA9, 0xF0, 0x9F, 0x99, 0x82]

example : stringByteLength "Aé🙂z" = 8 := by decide
