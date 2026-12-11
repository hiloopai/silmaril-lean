module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Equality
public import Silmaril.Logic.Lem.Recursion.Ranked.Equality
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Adapter

/-! # Evaluate string comparisons inside the original nominal fold -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10.Execute
open Core Elaboration Nominal.Mutual
open Indreln.Binders (Ren eval_rename)
open Directives

variable (w : World) (on : w.rules.isSome) (sc : Library.Scalar.Realizes w.types)
  {d : Nat} {Γ : Ctx 0 d} {a : Ty 0}

abbrev Eval (t : Term w.frag Γ a) :=
  letI := w.types
  {f : Env Fin.elim0 Γ → Val Fin.elim0 a // ∀ ρ, f ρ = t.eval w.runtime Fin.elim0 ρ}

@[instance_reducible] def nameEq : DecidableEq (@Val _ w.types Fin.elim0 str) :=
  cast (congrArg DecidableEq (strings sc).symm) (inferInstance : DecidableEq (List UInt8))

/-- Prove the comparison closed, then check the entire Leibniz
predicate at its actual universal and Boolean primitives. -/
def comparand (t : Term w.frag Γ (Ranked.cmp str)) : Option (Eval w t) := do
  let _ := w.types
  let _ := nameEq w sc
  let r : Ren Fin.elim0 Γ := fun j => j.elim0
  let ⟨u, eq⟩ ← Ranked.narrow r t
  let ⟨valid⟩ ← Ranked.comparator w on u
  return ⟨fun _ x y => decide (x = y), fun ρ => by
    rw [← eq, eval_rename, Subsingleton.elim (r.pull ρ) (fun i => i.elim0)]
    funext x y
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (valid x y).symm)⟩

def comparison? (t : Term w.frag Γ a) : Option (Eval w t) :=
  if eq : a = Ranked.cmp str then by cases eq; exact comparand w on sc t
  else none

def eval : {d : Nat} → {Γ : Ctx 0 d} → {a : Ty 0} → (t : Term w.frag Γ a) → Eval w t
  | _, _, _, .lam u =>
    match comparison? w on sc (.lam u) with
    | some v => v
    | none =>
      letI := w.types
      let v := eval u
      ⟨fun ρ x => v.val (ρ.push x), fun ρ => funext fun x => v.property (ρ.push x)⟩
  | _, _, _, .app f x =>
    let g := eval f
    let y := eval x
    ⟨fun ρ => g.val ρ (y.val ρ), fun ρ => congr (g.property ρ) (y.property ρ)⟩
  | _, _, _, t => letI := w.types; ⟨t.eval w.runtime Fin.elim0, fun _ => rfl⟩

def residual (t : Term w.frag Γ a) : Eval w t :=
  letI := w.types
  let u := Inline.expand (Ranked.savedRules w).templates t
  let v := eval w on sc (Inline.expand (Ranked.savedRules w).templates u)
  ⟨v.val, fun ρ => (v.property ρ).trans ((Inline.eval_rules w.runtime Fin.elim0 _ (Ranked.saved_agrees w) u ρ).trans
    (Inline.eval_rules w.runtime Fin.elim0 _ (Ranked.saved_agrees w) t ρ))⟩

variable {family : Nominal.Mutual.Family} (b : Nominal.Mutual.Code w.frag family) (h : family.G.Realizes w.types)

def algebra : {v // v = b.algebra Fin.elim0 w.runtime} :=
  letI := w.types
  let step i c := residual w on sc (b i c).term
  ⟨fun i c xs ys vs => (step i c).val (fun j =>
      ((b i c).locals j).value Fin.elim0 xs vs (fun k r => r.folded Fin.elim0 (ys k))),
    by funext i c xs ys vs; exact (step i c).property _⟩

def run (δ : TyEnv 0) : {v // v = b.run δ w.runtime h} := by
  cases Subsingleton.elim δ Fin.elim0
  let v := algebra w on sc b
  exact ⟨h.para Fin.elim0 Fin.elim0 v.val, congrArg (h.para Fin.elim0 Fin.elim0) v.property⟩

def implementation {t} (p : Standard.Prepared t) : Implementation p.groups :=
  fun w on hd s a b h =>
    if s.path == ["Out10"] && a.names == ["tsubst_term"] then
      letI := w.types
      let f := run w on (hd.symm ▸ p.scalars) b h
      ⟨fun _ sym => sym.property ▸ fun δ =>
        Curried.curry δ a.pre.get _ (fun vs x => (f δ).val sym.val x vs), by
        funext _ sym
        cases sym with | mk i eq => cases eq; funext δ; simp only [(f δ).property]; rfl⟩
    else ⟨b.runtime h, rfl⟩

end Silmaril.Logic.Lem.Recursion.Examples.Out10.Execute
