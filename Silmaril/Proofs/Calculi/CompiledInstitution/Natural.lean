module

public import Silmaril.Calculi.CompiledInstitution.Defs

public section
namespace Silmaril.SSA.CompiledInstitution.Proofs

open _root_.SSA (Sig Eff Ctx Tm)
open CalculusInstitution (SigMap)
open Calculi.SSABridge (index toIter toRegion Op)
open Isotope.Morphism
open Isotope.LetIter.LocallyNameless renaming Tm → ITm

variable {S T : Sig} (f : SigMap S T) {Γ : Ctx S} {ε : Eff} {A : S.Ty}

theorem compile_map {Φ Ψ : Type} (g : Φ → Ψ) {n} (t : ITm Empty Φ n)
    (ρ : IterSSA.Vars Empty n) (k : Isotope.LambdaSSA.Region Φ) :
    (IterSSA.compile t ρ k).mapInstr g = IterSSA.compile (t.mapInstr g) ρ (k.mapInstr g) := by
  induction t generalizing k <;>
    simp only [IterSSA.compile, ITm.mapInstr, Isotope.LambdaSSA.Region.mapInstr,
      Isotope.LambdaSSA.Tm.mapInstr, IterSSA.under, Isotope.LambdaSSA.Region.mapInstr_renameVars,
      Isotope.LambdaSSA.Region.mapInstr_renameLabels, *]

private theorem index_var (x : _root_.SSA.Var Γ A) :
    (index (f.var x)).val = (index x).val := by
  induction x with
  | z => rfl
  | s x ih => exact congrArg Nat.succ ih

private theorem popAt {Γ : Ctx T} {X Y : T.Ty} (p : T.POp) (src : X = T.psrc p)
    (trg : Y = T.ptrg p) (a : Tm T ε Γ X) :
    toIter (SigMap.popAt p src trg a) = .op (.pure p) (toIter a) := by
  cases src; cases trg; rfl

private theorem eopAt {Γ : Ctx T} {X Y : T.Ty} (p : T.EOp) (src : X = T.esrc p)
    (trg : Y = T.etrg p) (a : Tm T .imp Γ X) :
    toIter (SigMap.eopAt p src trg a) = .op (.imp p) (toIter a) := by
  cases src; cases trg; rfl

private theorem bv_heq {n m : Nat} (h : n = m) (i : Fin n) (j : Fin m)
    (ij : i.val = j.val) : HEq (ITm.bv i : Iter T n) (ITm.bv j : Iter T m) := by
  cases h; cases Fin.ext ij; rfl

theorem iter_map (a : Tm S ε Γ A) :
    HEq (toIter (f.tm a)) ((toIter a).mapInstr (opcode f)) := by
  induction a <;> simp only [SigMap.tm, toIter, ITm.mapInstr, popAt, eopAt, opcode]
  case var x => exact bv_heq (List.length_map f.ty) _ _ (index_var f x)
  all_goals grind only [= List.length_map, = List.map_cons, = List.length_cons]

private theorem compile_heq {n m : Nat} (h : n = m) {x : Iter T n} {y : Iter T m}
    (xy : HEq x y) : SSAIter.compileSingle x = SSAIter.compileSingle y := by
  cases h
  rw [eq_of_heq xy]

theorem region_map (a : Tm S ε Γ A) :
    toRegion (f.tm a) = (toRegion a).mapInstr (opcode f) :=
  (compile_heq (List.length_map f.ty) (iter_map f a)).trans
    (compile_map (opcode f) (toIter a) (IterSSA.Vars.identity _) (.br 0 (.var 0))).symm

end Silmaril.SSA.CompiledInstitution.Proofs
