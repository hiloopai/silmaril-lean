module

public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Defs

/-! # Explicit typed imports with hidden dictionaries -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained
open Elaboration (World Namespace Component DevelopmentWith publicNames Check reject)

variable {w : World} {t : Surface.Target} {T D : Core.TypeModel} {r : Elaboration.Rules}

/-- Size and type arguments use declaration order within each kind.
The caller never supplies a fabricated dictionary as a source argument. -/
structure Imported (i : Site w) (ns : Namespace) (p : Surface.Path)
    (sizes : List Nat) (args : List (Core.Ty 0)) (a : Core.Ty 0)
    extends Elaboration.Checked w ns [] [] Fin.elim0 (.ident p) a where
  callee : Callee i ns p
  inst : Instance callee 0
  lengths : callee.sig.plain.params.sizes.length = sizes.length
  types : callee.sig.plain.params.types.length = args.length
  exactSizes : inst.sizes = fun j => sizes.get (j.cast lengths)
  exactTypes : inst.args = fun j => args.get (j.cast types)
  type : a = inst.ref.type
  applies : Applies (ps := []) (ls := []) inst (type ▸ term)

def explicit (i : Site w) (inc : (rules t T).Included i.policy) (ns : Namespace) (p : Surface.Path)
    (sizes : List Nat) (args : List (Core.Ty 0)) (a : Core.Ty 0) (fuel := 512) :
    Check (Imported i ns p sizes args a) := do
  let c ← calleeAt i ns p
  if hs : c.sig.plain.params.sizes.length = sizes.length then
    if ht : c.sig.plain.params.types.length = args.length then
      let ν := fun j => sizes.get (Fin.cast hs j)
      let τ := fun j => args.get (Fin.cast ht j)
      if ok : Satisfies c.sig.plain.scheme.ranges ν then
        let u : Instance c 0 := ⟨ν, ok, τ⟩
        if eq : u.ref.type = a then
          let ⟨_, h⟩ ← insert (ps := []) (ls := []) (Γ := Fin.elim0) u fuel
          let result : Imported i ns p sizes args u.ref.type :=
            ⟨certify (ps := []) (ls := []) (Γ := Fin.elim0) inc u h, c, u, hs, ht, rfl, rfl, rfl, h⟩
          return eq ▸ result
        else reject p.root.span "qualified numeric import type mismatch"
      else reject p.root.span "qualified numeric import violates declared constraints"
    else reject p.root.span "wrong number of type arguments"
  else reject p.root.span "wrong number of size arguments"

def specialize {fs : List Surface.File} (cls : Component (Classes.Adapter.rules t) r D)
    (mix : Component (rules t T) r D) (dev : DevelopmentWith r D fs)
    (p : Surface.Path) (sizes : List Nat) (args : List (Core.Ty 0)) (a : Core.Ty 0) :=
  explicit (site cls mix (w := dev.world) dev.files.extension.rules_eq) mix.rules
    (publicNames dev.exports) p sizes args a

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained
