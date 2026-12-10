module

public import Silmaril.Logic.HOL4.Declaration.Defs
import Silmaril.Proofs.Logic.HOL4.Declaration

public section

namespace Silmaril.Logic.HOL4.FreshName

variable {O : TypeOps} {S : Signature O} (f : FreshName S) (s : Scheme O) (M : Model S)

@[simp] theorem reduct_assign (v : s.Meaning M.families) :
    (f.assign s M v).reduct (f.inclusion s) = M :=
  Proofs.Logic.HOL4.reduct_assign f M s v

@[simp] theorem value_assign (v : s.Meaning M.families) :
    (f.assign s M v).value f.key s (f.declared s) = v := by simp [assign]

@[simp] theorem reduct_give (a : Ty O 0) (x : Value M.families a) :
    (f.give a M x).reduct (f.inclusion (.ground a)) = M :=
  f.reduct_assign _ M _

@[simp] theorem ref_give (a : Ty O 0) (x : Value M.families a) :
    (f.ref a).closed (f.give a M x) = x :=
  Proofs.Logic.HOL4.ref_give f M a x

end Silmaril.Logic.HOL4.FreshName
