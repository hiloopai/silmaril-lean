module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Recursive.Example.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveTraitExample

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveTraitExample

theorem send_only_rejected : ¬ RecursiveBodyHasTrait ambient [.send] .send body parameters := by
  intro witness
  change HasTrait (ambient.withSelf [.send]) .send
    (.product (.cons (.var (.there outer)) (.cons
      (.shared (lifetime.rename fun i => .there i) (.var .here)) .nil))) at witness
  cases witness with
  | product fields =>
    cases fields with
    | cons _ rest =>
      cases rest with
      | cons pointer _ =>
        cases pointer with
        | sharedSend pointee =>
          cases pointee with
          | var member => simp [TraitContext.withSelf, ambient, outer] at member

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveTraitExample
