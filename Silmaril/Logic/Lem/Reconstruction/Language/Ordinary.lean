module

public import Silmaril.Logic.Lem.Reconstruction.Language.OrdinaryDefs
public import Silmaril.Logic.Lem.Reconstruction.Language.Transition
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Ordinary

/-! # Constructing emissions and transitions for ordinary source trees -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration Expression
variable {w : World} {g : Store} {ns : Namespace} {D : TypeModel}

/-- Extend the symbol map at a fresh key, preserving the old specializations. -/
def Symbols.extend (f : Symbols g w) (k : Key) (s : Scheme) (t : Body w.frag s)
    (fresh : w.lookup k = none) (group : Option (Shape.Scheme s) := none) :
    Symbols (g.add [(k, s)]) (w.extend k s t group) where
  plain := f.extendPlain k s
  found := by exact Ordinary.Proofs.found f k s t group
  qualified := fun r x => .inl (f.qualified r x.prior)
  fits := by exact (Ordinary.Proofs.fits f).after (.add w k s t fresh group)

namespace Ordinary
section
variable {c : Demand} {e : Surface.ExprNode} (t : Tree c g ns e) (h : Scoped t) (f : Symbols g w)

def term : c.Term g ns e := ⟨t.mapForms lift, by exact (Proofs.scope t).mpr h⟩

def emission : Emission (term t h) f := ⟨t.mapForms lift, by exact Proofs.map t Step.forget⟩

theorem tree : (emission t h f).tree = (t.linkSymbols f.found).mapForms lift := by
  unfold Emission.tree emission
  rw [Proofs.link, Proofs.map]

theorem permitted : (emission t h f).Permitted := by
  rw [Emission.Permitted, tree]
  exact (Proofs.emitted _ _ _).2

theorem code_eq : (emission t h f).code = (checked t f).term := by
  rw [Emission.code, tree]
  exact (Proofs.emitted _ _ Packet.permitted).1

theorem realized (I : Inputs D) (M : @Model D w.frag)
    (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model) :
    (emission t h f).Realized I M := by
  rw [Emission.Realized, tree]
  exact ⟨data, lists, (Proofs.emitted _ _ _).2⟩

end

variable {z : World} {target : Surface.Target} {k : Key} {I : Basis D}
    {hd : w.types = D} {e : Surface.Expr} {f : Symbols g w} {js : List Job}

theorem runtime_data (h : w.rules.isSome) : (w.runtimeAt hd).reduct w.data = Data.model := by
  subst D
  exact w.dataLaw h

theorem runtime_lists (h : w.rules.isSome) : (w.runtimeAt hd).reduct w.lists = Lists.model := by
  subst D
  exact w.listsLaw h

/-- The ordinary definition constructs its new symbol map and the runtime
transition from the rigid source check and the linker's export conditions. -/
theorem definition {spec sig} (ok : Defines g k ns spec sig)
    (t : Tree (rhs sig) g ns e.val) (h : Scoped t)
    (admitted : Admitted w ns e.val spec sig (checked t f).term)
    (fresh : w.lookup k = none ∧ w.familyAt k = none)
    (data : (w.runtimeAt hd).reduct w.data = Data.model)
    (lists : (w.runtimeAt hd).reduct w.lists = Lists.model)
    (tail : Code (w.extend k sig.scheme (checked t f).term (Shape.exportKey w ns spec e sig)) js z) :
    Transition I (t := target) hd f
      (f.extend k sig.scheme (checked t f).term fresh.1 (Shape.exportKey w ns spec e sig))
      (.definition ok (term t h)) tail (.defn sig (checked t f) admitted fresh tail) :=
  .definition (emission t h f) (permitted t h f) (code_eq t h f)
    (realized t h f I.inputs _ data lists)

theorem concrete {kind} (cl : Closure g ns kind e [] ⟨[], Fin.elim0⟩ e.val)
    (fixed : Shallow.Sized.History.indexed (.claim k ns kind e) = false)
    (t : Tree (matrix [] ⟨[], Fin.elim0⟩) g ns e.val) (h : Scoped t)
    (data : (w.runtimeAt hd).reduct w.data = Data.model)
    (lists : (w.runtimeAt hd).reduct w.lists = Lists.model) (tail : Code w js z) :
    Transition I (t := target) hd f f (.claim cl fixed (term t h)) tail
      (.claim (.concrete (checked t f)) tail) :=
  .concrete (emission t h f) (permitted t h f) (code_eq t h f)
    (realized t h f I.inputs _ data lists)

theorem schema {kind ls ds src} (cl : Closure g ns kind e ls ds src)
    (fixed : Shallow.Sized.History.indexed (.claim k ns kind e) = false)
    (closes : Closes w ns e.val ls ds src)
    (t : Tree (matrix ls ds) g ns src) (h : Scoped t)
    (data : (w.runtimeAt hd).reduct w.data = Data.model)
    (lists : (w.runtimeAt hd).reduct w.lists = Lists.model) (tail : Code w js z) :
    Transition I (t := target) hd f f (.claim cl fixed (term t h)) tail
      (.claim (.schema ls ds src closes (checked t f)) tail) :=
  .schema (emission t h f) (permitted t h f) (code_eq t h f)
    (realized t h f I.inputs _ data lists)

end Ordinary
end Silmaril.Logic.Lem.Reconstruction.Language
