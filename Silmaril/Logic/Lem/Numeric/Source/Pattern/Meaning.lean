module

public import Silmaril.Logic.Lem.Numeric.Source.Pattern.Defs
public import Silmaril.Logic.Lem.Numeric.Expression.Thms

/-! # Specialization into ordinary positional Lem patterns -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Capture

variable {s : Signature} {F : Core.Fragment} {T : Core.TypeModel}
  {M : @Core.Model (Vector.types T) F}

abbrev Value (T : Core.TypeModel) (ν : Assignment s.params.sizes.length)
    (δ : Core.TyEnv s.params.types.length) (a : s.params.Ty) :=
  @Core.Val _ (Vector.types T) δ (a.erase ν)

abbrev Values (T : Core.TypeModel) (ν : Assignment s.params.sizes.length)
    (δ : Core.TyEnv s.params.types.length) (ls : Locals s) :=
  @Core.Env _ _ (Vector.types T) δ (ctx ls ν)

variable (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν)
  (δ : Core.TyEnv s.params.types.length)

/-- The positional values in last-binder-first order. No primitive model is used. -/
def extend : {a : s.params.Ty} → (p : Capture s a) → Value T ν δ a →
    (ls : Locals s) → Values T ν δ ls → Values T ν δ (p.scope ls)
  | _, .wild, _, _, ρ => ρ
  | _, .bind _, x, _, ρ => letI := Vector.types T; ρ.push x
  | _, .both p q, x, ls, ρ => q.extend x (p.scope ls) (p.extend x ls ρ)
  | _, .item i lt p, x, ls, ρ => p.extend (x ⟨i.eval ν, lt ν ok⟩) ls ρ
  | _, .part lo k h p, x, ls, ρ => p.extend (fun j => x (Pattern.sliceIndex (lo.eval ν) (k.eval ν) (h ν ok) j)) ls ρ

/-- Relate the two lexical environments without identifying distinct
symbolic types that happen to erase to one carrier. -/
inductive Agrees : {ls : Locals s} → Values T ν δ ls →
    {l : Pattern.Locals s.params.types.length} → @Core.Env _ _ (Vector.types T) δ l.ctx → Prop where
  | nil : Agrees (ls := []) (fun i => i.elim0) (l := []) (fun i => i.elim0)
  | push {ls ρ l σ} (x : String) {a : s.params.Ty} (v : Value T ν δ a) :
      Agrees (ls := ls) ρ (l := l) σ →
      Agrees (ls := (x, a) :: ls) (letI := Vector.types T; ρ.push v)
        (l := (x, a.erase ν) :: l) (letI := Vector.types T; σ.push v)

variable [@Pattern.Observations (Vector.types T)]
  (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))

/-- Use the same views and match judgment as the ordinary linker. -/
def specialize : {a : s.params.Ty} → Capture s a →
    (letI := Vector.types T; Pattern.Pat M (a.erase ν))
  | _, .wild => letI := Vector.types T; .wild
  | _, .bind x => letI := Vector.types T; .bind x
  | _, .both p q => letI := Vector.types T; .both p.specialize q.specialize
  | _, .item (a := a) (w := w) i lt p =>
    letI := Vector.types T
    .via ((Vector.family V (a.erase ν)).index (w.eval ν) ⟨i.eval ν, lt ν ok⟩).view p.specialize
  | _, .part (a := a) lo k h p =>
    letI := Vector.types T
    (Vector.family V (a.erase ν)).segment (lo.eval ν) (k.eval ν) (h ν ok) p.specialize

end Silmaril.Logic.Lem.Numeric.Source.Capture
