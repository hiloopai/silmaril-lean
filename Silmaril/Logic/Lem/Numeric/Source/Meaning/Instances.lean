module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Defs
public import Silmaril.Logic.Lem.Numeric.Adapter.Call

/-! # Source references to a complete rank-one numeric profile -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning
open Elaboration (Key Frame Namespace components)
open Reconstruction.Expression
open Core (TypeModel Model Hom Ref TyEnv)

/-- The source environment need only advertise profiles. Even phantom
sizes and parameters are part of the occurrence. -/
inductive Instances (known : Key → FamilyProfile → Prop) (ns : Namespace) (ps : List String) :
    Site ps → {n : Nat} → (Fin n → Site ps) → Type 1 where
  | ref {ls Γ p k s} (ν : Assignment s.lengths) (ok : Satisfies s.scheme.ranges ν)
      (τ : Fin s.arity → Core.Ty ps.length) :
      ls.finIdxOf? p.root.val = none → ns.Resolves (components p) k → known k s →
      Instances known ns ps ⟨ls, Γ, .ident p, (s.scheme.body.erase ν).subst τ⟩ Fin.elim0

namespace Instances

def present (w : Frame) (k : Key) (s : FamilyProfile) : Prop :=
  ∃ h, w.familyAt k = some ⟨s.arity, s.lengths, s.scheme, h⟩

variable {w : Frame} {ns : Namespace} {ps : List String} {known : Key → FamilyProfile → Prop}

/-- Recover the unique inclusion by table lookup. The typing evidence
only names a profile and does not store code. -/
def inclusion {k s} (h : present w k s) :
    {f : Hom s.scheme.fragment w.frag // w.familyAt k = some ⟨s.arity, s.lengths, s.scheme, f⟩} :=
  match eq : w.familyAt k with
  | none => False.elim (by obtain ⟨_, found⟩ := h; rw [eq] at found; cases found)
  | some f =>
    have same : f.profile = s := by
      obtain ⟨_, found⟩ := h
      exact congrArg Family.profile (Option.some.inj (eq.symm.trans found))
    same ▸ (⟨f.hom, rfl⟩ : {g // some f = some ⟨f.arity, f.lengths, f.scheme, g⟩})

theorem inclusion_eq {k} {f : Family w.frag} (found : w.familyAt k = some f) (h : present w k f.profile) :
    (inclusion h).val = f.hom :=
  eq_of_heq (Family.mk.inj (Option.some.inj ((inclusion h).property.symm.trans found))).2.2.2

def code : Handler (Instances (present w) ns ps) (Site.Code w.frag)
  | _, _, _, .ref ν ok τ _ _ h, _ => .global ⟨_, (inclusion h).val _ (.mk ν ok), τ⟩

variable {D : TypeModel}

/-- A model of the profile fragment is equivalent to its entire native
function by `Scheme.valuesEquiv`. No expression lowering occurs here. -/
def value (μ : ∀ k s, known k s → Model s.scheme.fragment) (δ : TyEnv ps.length) :
    Handler (Instances known ns ps) (Site.Value δ)
  | _, _, _, .ref (s := s) ν ok τ _ _ h, _, _ =>
      (Ref.mk (F := s.scheme.fragment) _ (Scheme.Instance.mk ν ok) τ).eval (μ _ _ h) δ

def interpretation (M : Model w.frag) (k : Key) (s : FamilyProfile)
    (h : present w k s) : Model s.scheme.fragment := M.reduct (inclusion h).val

theorem realizes (M : Model w.frag) (δ : TyEnv ps.length)
    (ok : Condition (Instances (present w) ns ps) w.frag) :
    Realizes M δ code ok (value (interpretation M) δ) := by
  intro _ _ _ tag cs _
  cases tag; rfl

theorem licensed {v : Elaboration.World} {r} (c : Adapter.Calls v r)
    (ok : Condition (Instances (present v.frame) ns ps) v.frag) :
    Licensed v ns code ok := by
  rintro _ _ _ ⟨ν, h, τ, free, hk, found⟩ _ _ _
  exact (c.checked _ _ ν h τ free hk (inclusion found).property).2.lowers

end Instances
end Silmaril.Logic.Lem.Numeric.Source.Meaning
