module

public import Silmaril.SSA.HeapLocal.Sequence.Thms
public import Silmaril.SSA.HeapLocal.Cartesian.Thms
public import Silmaril.SSA.HeapLocal.Complete.Thms
public import Silmaril.SSA.HeapLocal.Comparison.Thms
public import Silmaril.SSA.HeapLocal.Algebra.Thms
public import Silmaril.SSA.HeapLocal.Realisation.Thms
public import Silmaril.SSA.HeapLocal.PER.Thms
public import Silmaril.SSA.HeapLocal.Values.Thms
public import Silmaril.SSA.Krishnaswami.Cat.ElgotMonad.Thms

/-!
# The commutative state monads over heaps

New proofs for Neel Krishnaswami, *A commutative state monad over heaps*,
`notes/heap-monad.md` §§4–6, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-heap-local.md`.
-/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]

theorem map_mul {b : Bool} {X Y : Family A H} (f : Hom X (T b Y)) :
    (map b f).comp (extend (Hom.id (T b Y))) = extend f :=
  (tripleOver A H b).monad_extend f

/-- Package the separating strength in Krishnaswami's categorical interface. -/
noncomputable def strongMonad (A : Type) [DecidableEq A] [Infinite A] (b : Bool)
    (H : Type := Heap A) [NomSepAlg A H] [Store A H] :
    _root_.SSA.StrongMonad (Family A H) where
  toMonad := monadOver A H b
  str := strength b
  str_naturality u f := (strength_natural b u f).symm
  str_leftUnitor := strength_unitor b
  str_associator := strength_assoc b
  str_eta := strength_unit b
  str_mu X Y := (strength_extend b X (Hom.id (T b Y))).trans
    (congrArg ((strength b X (T b Y)).comp ·) (map_mul (strength b X Y)).symm)

end Silmaril.SSA.HeapLocal
