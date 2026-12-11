module

public import Original
public import CachedHol
meta import Lean.Util.CollectAxioms
import all CachedHol
import all Silmaril.Logic.Lem.Shallow.Checkpoint

/-! # A client of the unchanged Function module in the full Maybe link -/

open Silmaril.Logic.Lem Shallow MaybeClaims.Whole
public section
namespace CacheClient
noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
attribute [local irreducible] Standard.prepare Standard.Prepared.rules prepared

def library := files.cached (plan .hol (.inl rfl)) CachedHol.checked

theorem same : library = linked .hol (.inl rfl) :=
  files.cached_eq_start _ CachedHol.checked (accepted .hol (.inl rfl))

@[expose] def typ : Core.Scheme :=
  let a := Core.Ty.param (0 : Fin 3)
  let b := Core.Ty.param (1 : Fin 3)
  let c := Core.Ty.param (2 : Fin 3)
  ⟨3, .arr (.arr b c) (.arr (.arr a b) (.arr a c))⟩

def comb := lem_export% library.development ["Function", "comb"] typ

theorem composition (δ : Core.TyEnv 3) (f : (δ 1).carrier → (δ 2).carrier)
    (g : (δ 0).carrier → (δ 1).carrier) (x : (δ 0).carrier) :
    comb.apply δ f g x = f (g x) := by lem_rfl

run_elab do
  for thm in [``same, ``composition] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end
end CacheClient
