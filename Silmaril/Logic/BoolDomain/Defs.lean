module

@[expose] public section
namespace Silmaril.Logic

/-- All Boolean assignments on `Fin k`, branching on the first coordinate.
The empty carrier has one assignment. -/
def boolDomain : (k : Nat) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 => (boolDomain k).map (fun v i => Fin.cases false v i) ++
      (boolDomain k).map (fun v i => Fin.cases true v i)

end Silmaril.Logic
