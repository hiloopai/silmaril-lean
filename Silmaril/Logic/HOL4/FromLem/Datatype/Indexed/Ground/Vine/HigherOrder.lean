module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Independent
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A linked higher-order law at both Vine signatures -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.HigherOrder

open Lem Lem.Datatype.Indexed.Ground.Client
open Indexed.Vine (original before exports original_equation)
open scoped Lem.Shallow
set_option maxRecDepth 30000
attribute [local irreducible] original specialized after before Table.entry Table.erase Table.rows
attribute [local irreducible] ToIsabelle.Variant.Ground.Example.checked ToIsabelle.Variant.Indexed.Example.g

abbrev sw := original.development.world
abbrev tw := specialized.development.world
noncomputable def vine := object same exports.layout Table.exported.layout Table.i
noncomputable def inputs := (Context.empty.push vine.list).push (vine.list.arr .bool)
abbrev code {n} := Program (d := n) sw.runtime tw.runtime
noncomputable def applyList : code inputs .bool := Program.app (.var 0) (.var 1)

variable {n} {Γ : Context sw.types tw.types n} (V : Family.Vocabulary 0)

def call {ss} {d : Lem.Standard.Linked .hol ss} (c : Indexed.Vine.Client d) {Γ : Core.Ctx 0 n}
    (x : Core.Term d.development.world.frag Γ .bool) : Core.Term d.development.world.frag Γ .bool :=
  .app (.global ⟨_, c.read.symbol, Fin.elim0⟩) (.app (.global ⟨_, c.bud.symbol, Fin.elim0⟩) x)

include V in
theorem readback (x : code Γ .bool) (ρ : @Core.Env _ _ sw.types Fin.elim0 Γ.src) :
    run sw.runtime (call before x.src) ρ = run sw.runtime x.src ρ :=
  (Basic.comparison_iff ..).mp (original_equation V) Fin.elim0 (fun _ => run sw.runtime x.src ρ)

include V in
def linked (x : code Γ .bool) : code Γ .bool :=
  ⟨call before x.src, call after x.dst, fun ρ =>
    ((Basic.comparison_iff ..).mp (specialized_equation V) Fin.elim0 (fun _ => run tw.runtime x.dst ρ)).trans
      ((x.same_bool ρ).trans (readback V x _).symm)⟩

noncomputable def arg : Core.Term Table.frag inputs.dst .bool := .app (.var 0) (.var 1)
noncomputable def lhs : Core.Term Table.frag inputs.dst .bool := .app (.global Table.read) (.app (.global Table.bud) arg)

theorem identified : lhs.map Table.erase = (linked V applyList).dst := by lem_rfl

theorem used : Lem.ToHOL.refs lhs ++ Lem.ToHOL.refs arg ⊆ Table.clients := by
  change [Table.read, Table.bud] ⊆ [Table.bud, Table.read, Table.fallen]
  simp

variable {O : TypeOps} (L : Library O) (K : KernelModel O) (std : @FromLem.Standard O tw.types L K.families)
  (base : ∀ r ∈ Table.imports, Table.ok L K r) (laws : Table.Laws L K)

include std base laws in
/-- The target judgment uses the qualified client names, with only
the declared dependencies and their three equations in this model. -/
theorem transfer :
    (kernelRoom O).Sat (.mk K) (Client.comparison (Table.link L) lhs arg).lower ↔
      (kernelRoom V.ops).Sat (.mk (Basic.induced V (linked V applyList).src applyList.src sw.runtime Fin.elim0).toKernel)
        (Basic.compareAt V (linked V applyList).src applyList.src).lower :=
  Client.checked_iff std V (linked V applyList) applyList lhs arg (identified V) rfl
    (Lem.Standard.VerifiedTargets.Emitted.Equation.check_subset (Table.schedule L K std) used) base
    (fun u hu => laws u (List.mem_reverse.mp hu))

include V std in
/-- Also applies to an alternative family of equations determining the
same three constants. -/
theorem of_clients (ok : ∀ r ∈ Table.clients, Table.ok L K r) :
    (kernelRoom O).Sat (.mk K) (Client.comparison (Table.link L) lhs arg).lower :=
  (Client.kernel_iff std V (linked V applyList) applyList lhs arg (identified V) rfl
    (fun r h => ok r (used h))).mpr ((Basic.kernel_compare_iff ..).mpr (readback V applyList))

include V std base laws in
theorem valid : (kernelRoom O).Sat (.mk K) (Client.comparison (Table.link L) lhs arg).lower :=
  (transfer V L K std base laws).mpr ((Basic.kernel_compare_iff ..).mpr (readback V applyList))

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.HigherOrder
