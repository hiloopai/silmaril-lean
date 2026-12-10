module

public import Silmaril.Logic.HOL4.Syntax.Thms

@[expose] public section

/-! # Finite qualified names for HOL4 declarations -/

namespace Silmaril.Logic.HOL4.FromLem

/-- A finite table of qualified constant names. External representations
must keep their names. Only generated declarations go through freshening. -/
structure Names (k : Nat) where
  key : Fin k → QName
  inj : Function.Injective key
  allowed : ∀ i, (key i).external

namespace Names

variable {k : Nat}

/-- Select a declared name without requiring decidable equality of schemes. -/
def index (t : Names k) (q : QName) : Option (Fin k) :=
  (List.finRange k).find? fun i => t.key i == q

theorem index_sound (t : Names k) {q : QName} {i : Fin k} (e : t.index q = some i) :
    t.key i = q :=
  eq_of_beq (List.find?_some (p := fun j => t.key j == q) e)

def signature {O : TypeOps} (t : Names k) (decl : Fin k → Scheme O) : Signature O where
  lookup q := (t.index q).map decl
  external q _ h := by
    obtain ⟨i, hi, _⟩ := Option.map_eq_some_iff.mp h
    exact t.index_sound hi ▸ t.allowed i

/-- Keep an available spelling. On collision, append enough underscores
to exceed every occupied basename in the same theory. -/
def width (thy : String) : List QName → Nat
  | [] => 0
  | q :: qs => max (if q.thy = thy then q.name.toList.length else 0) (width thy qs)

def fresh (thy : String) (used : List QName) (stem : String) : QName :=
  if ⟨thy, stem⟩ ∈ used then
    ⟨thy, String.ofList (stem.toList ++ List.replicate (width thy used + 1 - stem.toList.length) '_')⟩
  else ⟨thy, stem⟩

def keys (thy : String) (used : List QName) : (k : Nat) → (Fin k → String) → Fin k → QName
  | 0, _ => Fin.elim0
  | n + 1, stems =>
    let q := fresh thy used (stems 0)
    Fin.cases q (keys thy (q :: used) n (fun i => stems i.succ))

end Names
end Silmaril.Logic.HOL4.FromLem
