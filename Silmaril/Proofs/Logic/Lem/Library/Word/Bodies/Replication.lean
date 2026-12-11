module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Replication
import Silmaril.Logic.Lem.Library.Lists.Equations.Thms
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
open scoped Shallow
set_option maxRecDepth 60000

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
  (g : Replicate) (b : Bool)

private theorem zero : replicateStep s t g 0 b = [] := by lem_rfl

private theorem succ (n : Nat) : replicateStep s t g (n+1) b = b :: g n b := by lem_rfl

theorem replicate_iff : replicateStep s t g = g ↔ g = List.replicate := by
  constructor
  · intro h
    funext n x
    exact Lists.Equations.replicate_eq (fun k => g k x) x (h ▸ zero s t g x)
      (fun k => (congrFun (congrFun h (k+1)) x).symm.trans (succ s t g x k)) n
  · rintro rfl
    funext n x
    cases n with
    | zero => exact zero s t _ x
    | succ k => rw [succ, List.replicate_succ]

theorem replicate_fixed : replicateStep s t (replicateBits s t) = replicateBits s t := by
  funext n x
  cases n with
  | zero =>
    rw [zero]
    exact (zero s t _ x).symm
  | succ k =>
    rw [succ]
    conv_rhs => unfold replicateBits runReplicate; rw [Function.iterate_succ_apply', succ]
    rfl

end Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
