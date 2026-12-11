module

public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Batch
public import Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Defs

/-! # A signature realizing every observed nonlogical Maybe import -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe
open Core Standard.VerifiedTargets.Emitted

def logic := (Options.primitive.map Options.ref).map (Options.table false).key

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O)
  (h : O HOL4.FromLem.Datatype.Maybe.head = none)

def library := (HOL4.FromLem.Datatype.Maybe.pin B h).library

def signature := (profile .hol).signature (library B h) logic

theorem accepts : Options.declared (library B h) (signature B h) := by rfl

set_option maxRecDepth 8192 in
theorem visible : (profile .hol).declared (library B h) (signature B h) logic := by
  apply of_decide_eq_true
  rfl

theorem available : ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O),
    B.Separated ∧ Options.declared B S ∧ (profile .hol).declared B S logic := by
  obtain ⟨_, B, sep, _, free⟩ := HOL4.FromLem.exists_library_fresh 0
  have fresh := free HOL4.FromLem.Datatype.Maybe.head (by decide)
  exact ⟨_, library B fresh, signature B fresh, (HOL4.FromLem.Datatype.Maybe.pin B fresh).separated sep,
    accepts B fresh, visible B fresh⟩

variable {ss} {d : Standard.Linked .hol ss} {L : Options.Inputs d.development.world}
  {rows fields} (c : Certificate d L rows fields) (S : HOL4.Signature O)

include c in
/-- This links the queried declaration, the lowering's specialization
and every binder context of the same operation. -/
theorem Certificate.exact (ground : Options.declared B S) (schemes : (profile .hol).declared B S logic)
    {r} (hr : r ∈ (Options.table false).instances) (ext : (Options.table false).key r ∉ logic) :
    ∃ text x, (text, x) ∈ (profile .hol).terms ∧ (profile .hol).termFields text x ∈ rows ∧
      ∃ (v : Visible (profile .hol) B S x) (y : (Options.table false).Declared B S r),
        v.const = y.const ∧ ∀ Δ, Options.declaredGlobals B S Δ r = y.term Δ := by
  obtain ⟨y, hy⟩ := Options.named B S ground r hr (fun h => ext (List.mem_map_of_mem h))
  obtain ⟨text, x, hit, row, v, eq⟩ := c.batch.instance_eq schemes ((c.batch.origin_iff).mpr hr) ext y
  exact ⟨text, x, hit, row, v, y, eq, hy⟩

end Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe
