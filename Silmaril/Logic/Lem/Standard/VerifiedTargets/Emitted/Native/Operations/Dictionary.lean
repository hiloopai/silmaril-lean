module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Thms
public import Silmaril.Logic.Lem.Classes.Dictionary.Thms

/-! # Eliminating a selected method from a packed class dictionary -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core Directives.Inline Classes.Dictionary

variable {F G H : Fragment} {D : TypeModel}
  {l : Templates F G 0} {M : Model G} {r : Templates F H 0} {N : Model H}
  (data : Hom Data.fragment G) (ok : M.reduct data = Data.model)
  {k} {ts : Fin k → Ty 0} (methods : ∀ i, Term G Fin.elim0 (ts i)) (i : Fin k)

include ok in
private theorem projection {a : Ty 0} (h : ts i = a) :
    (h ▸ project data (pack data methods) i : Term G Fin.elim0 a).value M Fin.elim0 =
      (h ▸ methods i : Term G Fin.elim0 a).value M Fin.elim0 := by
  subst a
  exact project_pack M Fin.elim0 _ data ok methods i

/-- Schedule only the chosen method. The other fields can contain
different operations and need no corresponding native imports. -/
def Equation.method (x : Ref F 0) (h : ts i = x.type) (dep : Term F Fin.elim0 x.type)
    (src : l x = h ▸ project data (pack data methods) i)
    (selected : expand l dep = h ▸ methods i) : Equation (realizes l M r N) :=
  Equation.ofUnique x dep (fun value f => f = value)
    (by rw [src, selected]; exact projection data ok methods i h)
    (fun _ _ f g => f.trans g.symm)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
