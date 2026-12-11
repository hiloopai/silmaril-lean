module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Scope
public import Silmaril.Logic.Lem.Indreln.Binders.Thms

/-! # Rigid references to generated list modes and checkers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified
open Core Elaboration Indreln.Binders

/-- Hidden inputs in declaration order. Neither unused parameters nor
dictionaries with coincident carriers can be dropped. -/
structure RigidSite where
  params : List String
  widths : List (String × Nat)
  dicts : Pattern.Locals params.length
  result : Ty params.length

def RigidSite.scheme (x : RigidSite) : Scheme := ⟨_, Ty.arrows x.dicts.ctx x.result⟩

def rigidSite (q : Numeric.Class.Qualified) (ν : Width q) : RigidSite :=
  ⟨q.plain.params.types, sizes q ν.val, numeric q ν.val, q.plain.scheme.body.erase ν.val⟩

theorem rigid_layout (q : Numeric.Class.Qualified) (ν : Width q) :
    (⟨_, q.lower.scheme.body.erase ν.val⟩ : Scheme) = (rigidSite q ν).scheme := by
  obtain ⟨sig, ds⟩ := q
  induction ds with
  | nil => rfl
  | cons d ds ih => exact congrArg (fun a => Scheme.mk _ (Ty.arr (d.dict.erase ν.val) a)) (eq_of_heq (Scheme.mk.inj (ih ν)).2)

variable {g : Store} {k : Key} {q : Numeric.Class.Qualified} {ν : Width q}
  {ps ls : List String} {ws : List (String × Nat)} {Γ : Ctx ps.length ls.length} {a : Ty ps.length}

def rigidSlot (seen : (Numeric.Class.signatures g.numeric).lookup k = some q)
    {x : RigidSite} (eq : rigidSite q ν = x) : Slot g x.scheme :=
  ((rigid_layout q ν).trans (congrArg RigidSite.scheme eq)) ▸ Slot.family k q seen ν.val ν.property

/-- Read the nearest lexical binding of every hidden input. No instance
search or type substitution is available on this route. -/
structure RigidRef (g : Store) (ps : List String) (ws : List (String × Nat))
    (ls : List String) (Γ : Ctx ps.length ls.length) (a : Ty ps.length) where
  key : Key
  marked : key ∈ g.rigidModes
  profile : Numeric.Class.Qualified
  seen : (Numeric.Class.signatures g.numeric).lookup key = some profile
  width : Width profile
  dicts : Pattern.Locals ps.length
  site : rigidSite profile width = ⟨ps, ws, dicts, a⟩
  args : Ren dicts.ctx Γ
  bound : ∀ i, ls.finIdxOf? (dicts.get i).1 = some (args i).val

namespace RigidRef
variable (r : RigidRef g ps ws ls Γ a)

def term : Term (fragment g) Γ a :=
  Term.apps (global (F := fragment g) (rigidSlot r.seen r.site)) r.args.var

def value {D : TypeModel} (M : @Model D (fragment g)) (δ : TyEnv ps.length) (ρ : Env δ Γ) : Val δ a :=
  Curried.uncurry δ _ _ (M _ (rigidSlot r.seen r.site) δ) (r.args.pull ρ)

end RigidRef
end Silmaril.Logic.Lem.Reconstruction.Language.Qualified
