module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Vocabulary

/-! # Each term uses only the operations of its selected target -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Native.Proofs
open Core Standard.VerifiedTargets.Emitted
open HOL4.FromLem (OnUses)
variable {s : Instance} {d : Nat} {Γ : Ctx 0 d} {a : Ty 0} (isabelle : Bool)

private abbrev uses (v : Term (F s) Γ a) :=
  OnUses (fun x => Ground.op x.sym ∈ ops isabelle) v

private theorem atom_uses (x : Op) : uses isabelle (atom s (Γ := Γ) x) ↔ x ∈ ops isabelle := by
  have h {a : Ty 0} (r : Ref (F s) 0) (ok : r.type = a) :
      uses isabelle (r.term (Γ := Γ) ok) ↔ Ground.op r.sym ∈ ops isabelle := by cases ok; rfl
  exact h _ _

private theorem lower_uses (s : Instance) (r : Reading) (q : Quant) :
    uses isabelle (lower s isabelle r q) := by
  cases isabelle <;> cases r <;> cases q <;>
    simp only [lower, entry, full, uses, OnUses, atom_uses] <;> decide

private theorem numeral_uses (n : Nat) : uses isabelle (Native.numeral n) := by
  induction n with
  | zero => exact (atom_uses isabelle .zero).mpr (by cases isabelle <;> decide)
  | succ _ h => exact ⟨(atom_uses isabelle .suc).mpr (by cases isabelle <;> decide), h⟩

private theorem write_uses (k v m) (ok : uses isabelle m) : uses isabelle (write isabelle k v m) := by
  cases isabelle
  · exact ⟨⟨(atom_uses _ _).mpr (by decide), ok⟩, ⟨(atom_uses _ _).mpr (by decide), numeral_uses _ _⟩, trivial⟩
  · exact ⟨⟨⟨(atom_uses _ _).mpr (by decide), numeral_uses _ _⟩, trivial⟩, ok⟩

private theorem signed_uses (b) (u : Term (F instanceNB) Γ .bool) (ok : uses isabelle u) :
    uses isabelle (signed b u) := by
  cases b
  · exact ok
  · exact ⟨(atom_uses _ _).mpr (by cases isabelle <;> decide), ok⟩

private theorem covered {v : Term (F s) Γ a} (h : uses isabelle v) :
    Lem.ToHOL.refs v ⊆ (table s isabelle).instances :=
  fun x hx => List.mem_map.mpr ⟨_, (HOL4.FromLem.Mapping.onUses_iff _ _).mp h x hx, Ground.ref_op x⟩

theorem lower_covered (s : Instance) (r : Reading) (q : Quant) :
    Lem.ToHOL.refs (lower s isabelle r q) ⊆ (table s isabelle).instances :=
  covered isabelle (lower_uses isabelle s r q)

theorem assertion_covered (c : Test) (r : Reading) :
    Lem.ToHOL.refs (assertion c isabelle r) ⊆ (table instanceNB isabelle).instances := by
  apply covered isabelle
  apply signed_uses
  refine ⟨⟨lower_uses _ _ _ _, ?_⟩, write_uses _ _ _ _ (write_uses _ _ _ _ ?_)⟩
  · exact signed_uses isabelle _ _ trivial
  · exact (atom_uses _ _).mpr (by cases isabelle <;> decide)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Native.Proofs
