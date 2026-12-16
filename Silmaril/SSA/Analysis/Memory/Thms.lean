module

public import Silmaril.SSA.Analysis.Memory.Defs
public import Silmaril.SSA.Analysis.Thms

/-! # Alias evidence for accesses in Neel Krishnaswami's typed SSA
under the SimpleProfiles interpretation. -/

@[expose] public section

namespace Silmaril.SSA.Analysis.Memory

open SimpleProfiles

variable {g : Grants} {a b : Access} {xs ys : Values (BitVec 64)} {p q : BitVec 64}

theorem noAlias_iff : alias g a b xs ys = .noAlias ↔ Separates g a b xs ys := by
  simp [alias]

/-- Both accesses are permitted and their full byte windows are disjoint. -/
theorem noAlias_sound (ok : alias g a b xs ys = .noAlias)
    (hp : xs.allows p) (hq : ys.allows q) : Separate g a b p q := by
  have h := noAlias_iff.mp ok
  cases xs <;> cases ys <;> first | exact h.2.2 p hp q hq | exact False.elim h

variable {P : Type} {F : Flow P} {i : P} {s : F.State i}
variable {u v : (i : P) → F.State i → BitVec 64}
variable {x : Assignment (Observed u)} {y : Assignment (Observed v)}

/-- Compose independently checked pointer observations at a reachable point. -/
theorem reachable_noAlias (hx : Checked F (meaning F x)) (hy : Checked F (meaning F y))
    (ok : alias g a b (x i).values (y i).values = .noAlias) (r : Reachable F i s) :
    Separate g a b (u i s) (v i s) :=
  (hx.and hy).query (fun _ h => noAlias_sound ok h.1 h.2) r

end Silmaril.SSA.Analysis.Memory
