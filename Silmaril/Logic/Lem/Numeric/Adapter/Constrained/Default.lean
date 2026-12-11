module

public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Signature
public import Silmaril.Logic.Lem.Classes.Interpretation.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Constrained.Default

/-! # Uniform default instances for sized nominal heads -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained
open Classes (Goal Entry Evidence Builds Selected Bindings)
open Elaboration (Check reject)
variable {n k d : Nat} {F : Core.Fragment} {Γ : Core.Ctx n d}

/-- Retain the selected factory tree, including every abstract leaf.
Its interpretation needs no proposed term. -/
structure Dictionary (rs : List (Entry F)) (b : Bindings Γ) (g : Goal n) where
  tree : Evidence F g
  selected : Selected rs tree
  bound : ∀ p ∈ tree.requirements, (b p).isSome

namespace Dictionary
variable {rs : List (Entry F)} {b : Bindings Γ} {g : Goal n} (x : Dictionary rs b g)

def val : Core.Term F Γ g.dict :=
  (x.tree.build b.env).get ((x.tree.build_isSome _).mpr fun p hp => Option.isSome_map.trans (x.bound p hp))

theorem builds : Builds b.env x.tree x.val := Evidence.build_iff.mp (Option.some_get _).symm

theorem property : ∃ p, Selected rs p ∧ Builds b.env p x.val := ⟨x.tree, x.selected, x.builds⟩

variable {D : Core.TypeModel} (M : @Core.Model D F) (δ : Core.TyEnv n) (ρ : Core.Env δ Γ)

theorem interpret : x.tree.interpret M δ (b.values ρ) = some (x.val.eval M δ ρ) := by
  rw [← b.eval_env (M := M)]
  exact x.builds.interpret ρ

def value : Core.Val δ g.dict :=
  (x.tree.interpret M δ (b.values ρ)).get (congrArg Option.isSome (x.interpret M δ ρ))

theorem eval : x.val.eval M δ ρ = x.value M δ ρ :=
  Option.some.inj ((x.interpret M δ ρ).symm.trans (Option.some_get _).symm)

theorem value_iff (v : Core.Val δ g.dict) :
    (∃ p : Evidence F g, Selected rs p ∧ p.interpret M δ (b.values ρ) = some v) ↔ v = x.value M δ ρ := by
  constructor
  · rintro ⟨p, hp, h⟩; rw [hp.unique x.selected] at h; exact Option.some.inj (h.symm.trans (Option.some_get _).symm)
  · rintro rfl; exact ⟨x.tree, x.selected, (Option.some_get _).symm⟩

end Dictionary

/-- An ordinary flat instance head cannot match a constructor taking
numeric parameters. This holds independently of the actual widths. -/
theorem default_priority {rs : List (Entry F)} {c : Classes.Class} {r : Entry F}
    {head : Core.TypeCtor} {ws : Fin head.numArity → Nat} {ts : Fin head.arity → Core.Ty n}
    (h : rs.find? (fun e => decide (e.profile.cls = c) && e.profile.isDefault) = some r)
    (sized : head.numArity ≠ 0) :
    ∃ left right, rs = left ++ r :: right ∧
      ∀ e ∈ left, ¬ Classes.Viable rs (Goal.mk c (.named head ws ts)) e :=
  Proofs.priority h sized

/-- Check the *first* default for this class. A default with
prerequisites cannot be skipped in favor of a later one. -/
def defaultAt (rs : List (Entry F)) (c : Classes.Class) (span : Surface.Span)
    (head : Core.TypeCtor) (sized : head.numArity ≠ 0) :
    Check (∀ (ws : Fin head.numArity → Nat) (ts : Fin head.arity → Core.Ty n)
      (Γ : Core.Ctx n d) (b : Bindings Γ), Dictionary rs b ⟨c, .named head ws ts⟩) :=
  match h : rs.find? (fun e => decide (e.profile.cls = c) && e.profile.isDefault) with
  | none => reject span "no default for class goal at a symbolic size"
  | some r =>
    if simple : r.profile.spec = ⟨⟨1, .param 0⟩, []⟩ then
      have cls : r.profile.cls = c :=
        of_decide_eq_true ((Bool.and_eq_true_iff.mp (List.find?_eq_some_iff_append.mp h).1).1)
      have empty : r.profile.spec.needs.length = 0 := by rw [simple]; rfl
      .ok fun ws ts _ b =>
        let a := Core.Ty.named head ws ts
        let σ : r.Args n := fun _ => a
        have same : r.result σ = ⟨c, a⟩ := by unfold Entry.result σ; rw [cls, simple]; rfl
        let es := fun (j : r.Index) => (j.cast empty).elim0 (α := Evidence F (r.premise σ j))
        let ev := Evidence.use r σ same es
        have chosen : Selected rs ev := .use _ _ _ _ rfl (default_priority h sized) (fun j => (j.cast empty).elim0)
        have noPremises : ev.requirements = [] := by
          simp [ev, Evidence.requirements, empty]
        ⟨ev, chosen, by simp [noPremises]⟩
    else reject span "default with prerequisites at a symbolic size"

def varying (rs : List (Entry F)) (c : Classes.Class) (span : Surface.Span) :
    (a : Ty n k) → Check (∀ ν (Γ : Core.Ctx n d) (b : Bindings Γ), Dictionary rs b ⟨c, a.erase ν⟩)
  | .named head ws ts =>
    if sized : head.numArity ≠ 0 then do
      let mk ← defaultAt rs c span head sized
      return fun ν => mk (fun j => (ws j).eval ν) (fun j => (ts j).erase ν)
    else reject span "nested symbolic size in class goal"
  | _ => reject span "nested symbolic size in class goal"

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained
