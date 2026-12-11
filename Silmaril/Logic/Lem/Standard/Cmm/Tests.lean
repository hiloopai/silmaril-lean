module

import all Silmaril.Logic.Lem.Standard.Cmm.Thms
meta import Silmaril.Logic.Lem.Standard.Cmm.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Standard.Cmm.Tests
open Core Elaboration

private def scope (o : Printer) : Scope :=
  {path := ["Cmm"], visible := .mk ["Cmm"] [(o.name, o.key)] []}

private def order := "declare hol target_rep function strict_total_order_over = `strict_linear_order`"

private def accepts (o : Printer) (s : Scope) (text : String) : Bool :=
  match parseSources [("cmm.lem", text)] with
  | .ok [f] => f.decls.any fun d => candidate s d.val == some o && (site? s o d.val).isSome
  | _ => false

#guard accepts .order (scope .order) order
#guard !accepts .order {scope .order with path := ["Other"]} order
#guard !accepts .order {scope .order with visible := .mk ["Cmm"] [] []} order
#guard !accepts .order (scope .order) (order.replace "strict_linear_order" "linear_order")
#guard !accepts .order (scope .order) (order.replace " = " " s r = " ++ " r s")
#guard !accepts .order (scope .order) (order.replace "hol" "isabelle")
#guard accepts .prefixes (scope .prefixes) "declare hol target_rep function finite_prefixes = `finite_prefixes`"

-- The two checked set primitives have no implicit inputs. In
-- particular this hint does not strip the dictionaries of the order.
open Directives.Cmm (Op) in
example (ns : Namespace) (w : Frame) :
    (rules.claimScheme [] w ns Op.minimal.key Op.minimal.scheme).isSome := by
  simp [rules]

example (ns : Namespace) (w : Frame) :
    (rules.claimScheme [] w ns key orderScheme).isNone := by rfl

variable {p : Prepared .hol} {fs : List Surface.File} {dev : DevelopmentWith (policy p) p.types fs}
    (checked : Verified p dev)

example : ¬ OrderPrinterTypeChecks dev := OrderPrinter.blocks checked.order

example (e : @Val _ dev.world.types bits eqDict) :
    checked.source.applied bits false e singleton loop = true ∧ ¬ StrictLinear loop singleton :=
  checked.source.loop_differs checked.operations false e

example (s : Bool → Bool) (r : Bool × Bool → Bool) : FinitePrefixes r s :=
  fun _ _ => Set.toFinite _

run_elab do
  for decl in [``hooks, ``verify?, ``Certified.laws, ``OrderPrinter.blocks, ``Laws.swapped_iff,
      ``strict_part, ``Certified.loop_differs, ``Certified.empty_differs, ``Prefixes.law] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

end Silmaril.Logic.Lem.Standard.Cmm.Tests
