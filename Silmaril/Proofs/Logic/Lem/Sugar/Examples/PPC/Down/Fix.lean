module

public import Silmaril.Proofs.Logic.Lem.Sugar.Examples.PPC.Down.Imports

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
open Core Elaboration Library.Collections Library.Collections.Sets.Iteration

private theorem retained {w : World} {D : TypeModel} (hd : w.types = D) {key : Key}
    (c : Recursion.Iteration.Installed w key .bool xsTy) (δ : TyEnv 1) :
    w.runtimeAt hd _ c.sym δ = c.kernel.bounded (w.runtimeAt hd) δ := by
  cases hd; exact c.equation δ

variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {fs : List Surface.File} {b : DevelopmentWith r p.types fs}
  (v : Dependencies p inc b) (lib : Client.Schemas.Imports p b)
  (δ : TyEnv 1) (d : Bool) (f : @Val _ p.types δ xsTy → @Val _ p.types δ xsTy)

include lib

private theorem loop_eq :
    v.fix.kernel.loop (d := .bool) (a := xsTy) (model p b) δ d f =
      ⟨fun s => p.carriers.subset δ (f s) s,
       fun s => (p.carriers.executable t none .union).get rfl δ (f s) s⟩ := by
  let _ := p.types
  unfold Recursion.Iteration.Kernel.loop
  rw [v.stop, v.next]
  dsimp only [kernel, Term.eval]
  congr 1
  · funext s
    erw [inst_eval v.subset.ref.symbol δ]
    exact congrFun (congrFun (subset_eq v lib δ d) (f s)) s
  · funext s
    erw [inst_eval v.un.ref.symbol δ]
    exact congrFun (congrFun (union_eq v lib δ d) (f s)) s

theorem fix_eq (n : Nat) (s : @Val _ p.types δ xsTy) :
    p.carriers.elts δ elt (model p b _ v.fix.sym δ d n f s) =
      bounded (decoded p.carriers δ f) n (p.carriers.elts δ elt s) := by
  let _ := p.types
  let g := (v.fix.kernel.loop (d := .bool) (a := xsTy) (model p b) δ d f).bounded
  have rows : g 0 = id ∧ ∀ j, g (j+1) = branch p.carriers t δ f (g j) := by
    unfold g
    rw [loop_eq v lib]
    exact ⟨rfl, fun _ => rfl⟩
  have e := congrFun ((bounded_iff p.carriers t δ f g).mp rows n) (p.carriers.elts δ elt s)
  change p.carriers.elts δ elt (g n (p.carriers.encode δ elt (p.carriers.elts δ elt s))) = _ at e
  rw [Carriers.encode_elts] at e
  have eq : model p b _ v.fix.sym δ = v.fix.kernel.bounded (model p b) δ := retained _ _ _
  erw [eq]
  exact e

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
