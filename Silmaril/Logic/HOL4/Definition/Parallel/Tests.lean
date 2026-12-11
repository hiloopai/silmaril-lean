module

import Silmaril.Logic.HOL4.Definition.Parallel.Thms

/-! # A shared basename and a conflicting qualified name -/

namespace Silmaril.Logic.HOL4

variable {O : TypeOps}

private def flag (left value : Bool) : Definition (Signature.empty O) where
  key := ⟨if left then "left" else "right", "flag"⟩
  external := by cases left <;> decide
  fresh := rfl
  scheme := .ground .bool
  rhs := .bool value

private theorem distinct : Function.Injective (fun b => (flag (O := O) b b).key) := by
  intro i j eq
  cases i <;> cases j <;> first | rfl | simp [flag] at eq

example (E : Set (Sentence (Signature.empty O))) (p : Sentence (Signature.empty O)) :
    (kernelRoom O).Entails (Definition.parallelTheory (fun b => flag b b) E) p.lower ↔
      (room (Signature.empty O)).Entails E p :=
  Definition.parallel_conservative _ distinct E p

-- Both names are fresh in the parent. This alone cannot justify joint expansion.
example (K : KernelModel O)
    (h : ∀ b, (kernelRoom O).Sat (.mk K) ((flag true b).equation Fin.elim0).lower) : False := by
  have f := ((flag true false).equation_iff _ _).mp ((sat_lower _ _).mp (h false))
  have t := ((flag true true).equation_iff _ _).mp ((sat_lower _ _).mp (h true))
  exact Bool.false_ne_true (f.symm.trans t)

end Silmaril.Logic.HOL4
