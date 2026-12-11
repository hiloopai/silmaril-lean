module

public import Silmaril.Logic.Lem.Recursion.Unfold.Equations
public import Silmaril.Logic.Lem.Recursion.Targets.Thms
public import Silmaril.Logic.Lem.Recursion.Spine.Targets

/-! # Closed equations with and without an explicit termination domain -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold
open Core

abbrev Family (isa : Bool) := (δ : TyEnv 2) → Candidate isa δ
abbrev expanded (isa : Bool) := (world isa).frag.sum (Spine.decl ty)
def domTy : Ty 2 := .arr producer (.arr (.param 0) .bool)
abbrev guarded (isa : Bool) := (expanded isa).sum (Spine.decl domTy)

/-- Close the actual checked term with one fresh constant at the declared scheme. -/
def rawSides (isa : Bool) (_ : Unit) :
    Term (expanded isa) Fin.elim0 ty × Term (expanded isa) Fin.elim0 ty :=
  (Spine.self ty, Spine.bindSelf (body isa).term)

def model (isa : Bool) (g : Family isa) : @Model (types isa) (expanded isa) :=
  letI := types isa
  (runtime isa).sum fun | _, .fresh => g

/-- An additional predicate on producers and seeds. Accessibility is
interpreted classically and is never tested by the source linker. -/
noncomputable def domain (isa : Bool) : @Model (types isa) (Spine.decl domTy) :=
  letI := Classical.propDecidable
  fun | _, .fresh => fun δ f x => decide (Acc (Follows (next isa δ f)) x)

noncomputable def onDomain (isa : Bool) (g : Family isa) : @Model (types isa) (guarded isa) :=
  letI := types isa
  (model isa g).sum (domain isa)

/-- λ d a b f x. if d f x then a f x else b f x. -/
def choose : Term Data.fragment Fin.elim0 (.arr domTy (.arr ty (.arr ty ty))) :=
  .lam (.lam (.lam (.lam (.lam
    (.app (.app (.app (Data.cond (.list (.param 1))) (.app (.app (.var 4) (.var 1)) (.var 0)))
      (.app (.app (.var 3) (.var 1)) (.var 0))) (.app (.app (.var 2) (.var 1)) (.var 0)))))))

/-- On the domain, equate the fresh symbol with its original unfolding.
Outside it, compare the symbol with itself. -/
def sides (isa : Bool) (_ : Unit) :
    Term (guarded isa) Fin.elim0 ty × Term (guarded isa) Fin.elim0 ty :=
  let left := (rawSides isa ()).1.map Hom.left
  let right := (rawSides isa ()).2.map Hom.left
  let cond := choose.map (((world isa).data.comp Hom.left).comp Hom.left)
  (left, .app (.app (.app cond (Spine.self domTy)) right) left)

end Silmaril.Logic.Lem.Recursion.Unfold
