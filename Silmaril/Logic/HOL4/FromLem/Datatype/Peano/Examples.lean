module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Peano.Thms

@[expose] public section

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Peano

variable {O : TypeOps} (B : Library O) (fresh : O head = none)

example : (Generated.declare group Fin.elim0 (pin B fresh).library (sig B fresh) [z]).isNone := rfl
example : ¬ Generated.Local (H := Lem.Datatype.Simple.header decl) Fin.elim0 (pin B fresh).library
    "indreln2" [] [head] plan (.empty _) := fun h => (h.2.1 root).1 (.head _)

private def rename : Lem.Directives.Update :=
  ⟨default, ⟨.function, s.source⟩, [.hol], .inl (.rename "Step")⟩

example : Generated.localCtor "indreln2" [rename] s = false := by decide
example : Generated.localCtor "indreln2" [rename] ⟨s.source, ⟨"indreln2", "Step"⟩, .renamed⟩ := by decide
example : Generated.localCtor "indreln2" [] {s with origin := .imported} = false := by decide

def double : Term (sig B fresh) [] (.arr (natTy B fresh) (natTy B fresh)) :=
  hol4%[[recursor B fresh (natTy B fresh)] [zero B fresh]
    (fun n r => [succ B fresh] ([succ B fresh] r))]

def doubleTwo : Sentence (sig B fresh) :=
  let inc := succ B fresh
  let two := inc.app (inc.app (zero B fresh))
  .eq ((double B fresh).app two) (inc.app (inc.app two))

theorem double_eq (X : Model (sig B fresh)) (ok : Holds X) :
    Equations X (start X) (fun _ r => next X (next X r)) ((double B fresh).closed X) :=
  selected X (natTy B fresh) ok (start X) (fun _ r => next X (next X r))

private theorem twice (X : Model (sig B fresh)) (ok : Holds X) :
    (double B fresh).closed X (next X (next X (start X))) = next X (next X (next X (next X (start X)))) := by
  have d := double_eq B fresh X ok
  rw [d.2, d.2, d.1]

theorem double_entails : (room (sig B fresh)).Entails (laws B fresh) (doubleTwo B fresh) :=
  fun ⟨X⟩ ok => (Term.denote_eq_iff _ _ _ _).2 (twice B fresh X ok)

theorem translate_zero : closed (link B fresh) Lem.Indreln.Examples.Peano.z = zero B fresh := by
  let ref (σ : Fin 0 → Ty (pin B fresh).ops 0) : Term (sig B fresh) [] (natTy B fresh) :=
    .const ⟨z.target, .ground (natTy B fresh), σ⟩ rfl
  exact congrArg ref (Subsingleton.elim _ _)

theorem translate_succ : closed (link B fresh) Lem.Indreln.Examples.Peano.s = succ B fresh := by
  let ref (σ : Fin 0 → Ty (pin B fresh).ops 0) : Term (sig B fresh) [] (.arr (natTy B fresh) (natTy B fresh)) :=
    .const ⟨s.target, .ground (.arr (natTy B fresh) (natTy B fresh)), σ⟩ rfl
  exact congrArg ref (Subsingleton.elim _ _)

end Silmaril.Logic.HOL4.FromLem.Datatype.Peano
