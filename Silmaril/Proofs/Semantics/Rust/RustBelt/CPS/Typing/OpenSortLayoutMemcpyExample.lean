module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Memcpy.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutMemcpyExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.LayoutMemcpyExample
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem tail_valid : (tail.layoutJudgment instruction [receiverContract] frame).Valid GF := by
  intro env
  let k := (receiverContract.subst Substitution.weakenVal).interp env
  exact typed_body_jump [] [k] k #v[] List.mem_cons_self

theorem program_valid : program.Valid GF :=
  layout_let instruction tail [receiverContract] (frame ++ instruction.input) frame
    (layout_memcpy writeAccess readAccess destination copyWidth source (fun _ => rfl) (fun _ => rfl))
    tail_valid List.perm_append_comm

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutMemcpyExample
