module

public import Silmaril.Logic.HOL4.FromLem.Names.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Allocation

@[expose] public section

namespace Silmaril.Logic.HOL4.FromLem.Names

variable {k : Nat}

@[simp] theorem index_key (t : Names k) (i : Fin k) : t.index (t.key i) = some i :=
  Proofs.Logic.HOL4.FromLem.index_key t i

@[simp] theorem declared {O : TypeOps} (t : Names k) (decl : Fin k → Scheme O) (i : Fin k) :
    (t.signature decl).lookup (t.key i) = some (decl i) := by
  simp [signature]

theorem undeclared {O : TypeOps} (t : Names k) (decl : Fin k → Scheme O) {q : QName}
    (h : q ∉ List.ofFn t.key) : (t.signature decl).lookup q = none := by
  have e : t.index q = none := Option.eq_none_iff_forall_not_mem.mpr
    (fun i eq => h (List.mem_ofFn.mpr ⟨i, t.index_sound eq⟩))
  exact congrArg (Option.map decl) e

theorem keys_spec (thy : String) (used : List QName) (stems : Fin k → String) :
    (∀ i, (keys thy used k stems i).thy = thy ∧ keys thy used k stems i ∉ used) ∧
      Function.Injective (keys thy used k stems) :=
  Proofs.Logic.HOL4.FromLem.keys_spec thy used k stems

def reserved : List QName := [⟨"bool", "T"⟩, ⟨"bool", "F"⟩, ⟨"bool", "!"⟩]

/-- Freshen internal names, never a requested external identity. -/
def allocate (thy : String) (h : thy ≠ "min") (used : List QName) (stems : Fin k → String) :
    Names k where
  key := keys thy (reserved ++ used) k stems
  inj := (keys_spec thy _ stems).2
  allowed i := by
    obtain ⟨e, ne⟩ := (keys_spec thy (reserved ++ used) stems).1 i
    refine ⟨fun eq => h (e.symm.trans eq), ?_⟩
    simpa [reserved] using fun mem => ne (List.mem_append_left used mem)

theorem avoids (thy : String) (h : thy ≠ "min") (used : List QName)
    (stems : Fin k → String) (i : Fin k) : (allocate thy h used stems).key i ∉ used :=
  fun e => ((keys_spec thy (reserved ++ used) stems).1 i).2 (List.mem_append_right reserved e)

end Silmaril.Logic.HOL4.FromLem.Names
