module

public import Silmaril.Logic.Lem.Numeric.Shallow.Qualified

/-! # Observing an interpreted numeric family at a checked call site -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
open Elaboration (World Namespace Synth Premise Lowers components)
open Core (TypeModel TyEnv Env Term Ctx Ref Val)
open Classes.Adapter (Applied AppliedValue Spine)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}

private theorem observeArgs {a b xs cs} {u : Term w.frag Γ a} {v : Term w.frag Γ b}
    (h : Applied ls Γ u xs v cs) (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    ∀ y, AppliedValue w.runtime δ ρ a (u.eval w.runtime δ ρ) xs cs b y ↔ y = v.eval w.runtime δ ρ := by
  induction h with
  | nil => exact fun y => ⟨fun h => by cases h; rfl, fun eq => eq.symm ▸ .nil _⟩
  | cons _ ih => exact fun y => ⟨fun h => by cases h; exact (ih y).mp (by assumption), fun eq => .cons ((ih y).mpr eq)⟩

/-- A single head and a single list of original, checked operands suffice
in every environment. The type of the remaining result may be an arrow. -/
theorem Application.denotes {H : HeadRule w ps ls Γ} {e} {u : Synth w ns ps ls Γ e} (h : Application H e u) :
    letI := w.types
    ∃ p xs a, ∃ (head : Term w.frag Γ a) (cs : List (Premise w.frag ps)), Spine e p xs ∧ H p xs a head ∧
      (∀ c ∈ cs, Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase) ∧
      ∀ δ ρ y, AppliedValue w.runtime δ ρ a (head.eval w.runtime δ ρ) xs cs u.1 y ↔ y = u.2.term.eval w.runtime δ ρ := by
  obtain ⟨p, xs, a, head, cs, origin, selected, applied, children⟩ := h
  exact ⟨p, xs, a, head, cs, origin, selected, children, observeArgs applied⟩

theorem PlainHead.denotes {keys p xs a} {t : Term w.frag Γ a} (h : PlainHead w ns ps ls keys p xs a t) :
    letI := w.types
    ∃ k f ν ok, ∃ σ : Fin f.arity → Core.Ty ps.length, ns.Resolves (components p) k ∧ w.familyAt k = some f ∧
      a = (f.scheme.body.erase ν).subst σ ∧
      ∀ δ ρ, HEq (t.eval w.runtime δ ρ) (f.denote w.runtime ν ok (fun j => (σ j).denote δ)) := by
  cases h with
  | mk ν ok σ _ name found _ =>
    exact ⟨_, _, ν, ok, σ, name, found, rfl, fun _ _ => (cast_heq _ _).trans (Family.denote_at ..).symm⟩

namespace Constrained
variable {T : TypeModel} {F : Core.Fragment} {n : Nat}

/-- Supply dictionaries at substituted type arguments. The original
assignment, including hidden indices, selects the native function first. -/
def Signature.invoke (q : Signature) (v : q.lower.scheme.Values T)
    (ν : Assignment q.plain.params.sizes.length) (ok : Satisfies q.plain.scheme.ranges ν)
    (δ : TyEnv n) (σ : Fin q.plain.params.types.length → Core.Ty n)
    (ds : @Env _ _ T δ ((q.instanceAt ν).domains σ)) : @Val _ T δ ((q.plain.scheme.body.erase ν).subst σ) :=
  letI := T
  let s := q.instanceAt ν
  let args := fun j => (σ j).denote δ
  let raw := (q.lower.scheme.valuesEquiv T).symm v _ (.mk ν ok) args
  let fn : Val args s.lower.body := Eq.ndrec (motive := Val args) raw (erase_arrows q.needs q.plain.scheme.body ν)
  let inst := cast (congrArg HOL.Pointed.carrier (s.lower.body.denote_subst σ δ).symm) fn
  Core.Curried.uncurry δ (s.domains σ) (s.plain.body.subst σ) (s.subst_lower σ ▸ inst) ds

theorem Signature.invoke_denote (q : Signature) (f : Core.Hom q.lower.scheme.fragment F) (M : @Core.Model T F)
    (ν : Assignment q.plain.params.sizes.length) (ok : Satisfies q.plain.scheme.ranges ν)
    (δ : TyEnv n) (σ : Fin q.plain.params.types.length → Core.Ty n)
    (ds : @Env _ _ T δ ((q.instanceAt ν).domains σ)) :
    letI := T
    q.invoke ((family q f).denote M) ν ok δ σ ds = (q.instanceAt ν).invoke M δ (symbol q f ν ok) σ ds := by
  let _ := T
  unfold Signature.invoke Classes.Qualified.invoke Ref.eval
  erw [Equiv.symm_apply_apply, symbol_eval M q f ν ok]; rfl

/-- The keyed factory semantics determines the arguments to the native
family in the canonical table. The selection is relative to the given
lexical keys, and retains all of the operands of the source call. -/
theorem Selection.native {i : Site w} {p} {c : Callee i ns p} {u : Instance c ps.length}
    {keys : Elaboration.Shape.Locals Γ} {xs} (h : Selection (ps := ps) (ls := ls) u keys xs)
    (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    let q := c.sig.instanceAt u.sizes
    ∃ ds : Env δ (q.domains u.args),
      (∀ j v, Classes.Adapter.ValueAt w.runtime δ ρ (Classes.Adapter.dictionaries ls Γ).env h.entries
        (q.goals u.args j) (h.keys.inst.args (q.needs.get j).param) v ↔ v = ds j) ∧
      h.term.eval w.runtime δ ρ = c.sig.invoke ((family c.sig c.hom).denote w.runtime) u.sizes u.admitted δ u.args ds := by
  let _ := w.types
  obtain ⟨ds, chosen, eq⟩ := h.denotes δ ρ
  exact ⟨ds, chosen, eq.trans (c.sig.invoke_denote c.hom w.runtime u.sizes u.admitted δ u.args ds).symm⟩

end Constrained
end Silmaril.Logic.Lem.Numeric.Adapter
