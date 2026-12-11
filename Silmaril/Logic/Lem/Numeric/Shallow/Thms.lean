module

public import Silmaril.Logic.Lem.Numeric.Shallow.Defs
public import Silmaril.Logic.Lem.Numeric.Adapter.Determination
import Silmaril.Proofs.Logic.Lem.Numeric.Shallow.Family

/-! # Compilation and staged specialization of whole families -/

public section
namespace Silmaril.Logic.Lem.Numeric
open Core (TypeModel TyEnv Fragment Model Hom NumExpr)
variable {n k m l : Nat} {T : TypeModel} {F G : Fragment}

theorem Family.denote_map (f : Family F) (h : Hom F G) (N : @Model T G) :
    (f.map h).denote N = f.denote (@Model.reduct T _ _ h N) := rfl

theorem Family.denote_at (f : Family F) (M : @Model T F)
    (ν : Assignment f.lengths) (ok : Satisfies f.scheme.ranges ν) (δ : TyEnv f.arity) :
    HEq (f.denote M ν ok δ) (M _ (f.symbol ν ok) δ) := cast_heq _ _

/-- Any Core instance giving the observed arguments and result is admitted
and has the value of the inferred specialization. This identifies the
right-hand side of the Core and target compilation equations. -/
theorem Adapter.Match.Unique.value_at {s : Scheme m l} {cs : List (Constraint k)}
    {obs : Adapter.Observations m l n k} {u : Adapter.Match s cs obs} (unique : u.Unique)
    (v : s.Values T) (ν : Assignment k) (ok : Satisfies cs ν) (δ : TyEnv n)
    (μ : Assignment l) (τ : Fin m → Core.Ty n) (h : ∀ e ∈ obs, (e.1.erase μ).subst τ = e.2.erase ν) :
    letI := T
    ∃ accepted : Satisfies s.ranges μ,
      HEq (Scheme.Values.pull v u.types u.sizes u.admitted ν ok δ) (v μ accepted (fun j => (τ j).denote δ)) := by
  obtain ⟨rfl, rfl⟩ := unique ν ok μ τ h
  exact ⟨u.admitted ν ok, Proofs.pull_at u v ν ok δ⟩

theorem Adapter.Match.Determines.value_at {s : Scheme m l} {cs : List (Constraint k)}
    {obs : Adapter.Observations m l n k} {u : Adapter.Match s cs obs} (unique : u.Determines)
    (v : s.Values T) (ν : Assignment k) (ok : Satisfies cs ν) (δ : TyEnv n)
    (μ : Assignment l) (τ : Fin m → Core.Ty n) (h : ∀ e ∈ obs, (e.1.erase μ).subst τ = e.2.erase ν) :
    letI := T
    ∃ accepted : Satisfies s.ranges μ,
      HEq (Scheme.Values.pull v u.types u.sizes u.admitted ν ok δ) (v μ accepted (fun j => (τ j).denote δ)) :=
  unique.unique.value_at v ν ok δ μ τ h

/-- Checking additional operands preserves the value at every admitted
assignment when the original observations determine the instance. -/
theorem Adapter.Match.Determines.refined_value {s : Scheme m l} {cs : List (Constraint k)}
    {obs more : Adapter.Observations m l n k} {u : Adapter.Match s cs obs} (unique : u.Determines)
    (w : Adapter.Match s cs more) (included : obs ⊆ more)
    (v : s.Values T) (ν : Assignment k) (ok : Satisfies cs ν) (δ : TyEnv n) :
    HEq (Scheme.Values.pull v u.types u.sizes u.admitted ν ok δ)
      (Scheme.Values.pull v w.types w.sizes w.admitted ν ok δ) := by
  obtain ⟨_, eq⟩ := unique.value_at v ν ok δ _ _ (fun e h => w.agrees ν ok e (included h))
  exact eq.trans (Proofs.pull_at w v ν ok δ).symm

variable {M : @Model (Vector.types T) F} {N : @Model (Vector.types T) G}
  (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
  (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))

/-- Compilation into a single Core batch preserves the entire
dependent function, even for infinite admission domains. -/
theorem Scheme.denote_compile (s : Scheme n k) (e : s.Body F) :
    letI := Vector.types T
    s.valuesEquiv _ ((s.definitions D.hom V.hom e).model M) = s.denote M e :=
  congrArg (s.valuesEquiv _) (Adapter.model_eq_meaning D V s e)

theorem Adapter.Realization.denote {s : Scheme n k} {e : s.Body F} (i : Adapter.Realization M s e N) :
    i.family.denote N = s.denote M e :=
  letI := Vector.types T
  congrArg (s.valuesEquiv _) i.agrees

/-- Instantiate both kinds of parameter before erasure or pull back
the native function afterwards. The result agrees on the whole caller domain. -/
theorem Family.denote_pull (f : Family F) {cs : List (Constraint l)}
    (τ : Fin f.arity → Ty m l) (σ : Fin f.lengths → NumExpr l)
    (valid : ∀ ν, Satisfies cs ν → Satisfies f.scheme.ranges (fun j => (σ j).eval ν)) :
    (Scheme.mk cs (f.scheme.body.subst τ σ)).denote M (f.global τ σ valid).expr =
      Scheme.Values.pull (f.denote M) τ σ valid :=
  Proofs.pull f M τ σ valid

/-- A checked match suffices. No assumption about search or the
result of executing the compiled code is needed. -/
theorem Adapter.Match.compile {cs : List (Constraint l)} {f : Family F} {obs : Adapter.Observations f.arity f.lengths m l}
    (u : Adapter.Match f.scheme cs obs) :
    letI := Vector.types T
    let s := Scheme.mk cs (f.scheme.body.subst u.types u.sizes)
    let call := (f.global u.types u.sizes u.admitted).expr
    s.valuesEquiv _ ((s.definitions D.hom V.hom call).model M) =
      Scheme.Values.pull (f.denote M) u.types u.sizes u.admitted :=
  (Scheme.denote_compile D V _ _).trans (f.denote_pull _ _ _)

end Silmaril.Logic.Lem.Numeric

namespace Silmaril.Logic.Lem.Shallow
open Elaboration Numeric
variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}
  {b : Build t reg w fs} {path : Key} {p : FamilyProfile}

theorem family?_iff :
    (family? b path p).isSome ↔ ∃ k f, (publicNames b.exports).Resolves path k ∧
      b.world.familyAt k = some f ∧ f.profile = p :=
  Numeric.Proofs.lookup

theorem FamilyValue.atModel_eq {other : Key} {T : Core.TypeModel} (v : FamilyValue b path p) (u : FamilyValue b other p)
    (hd : b.world.types = T) (h : v.key = u.key) : v.atModel hd = u.atModel hd := by
  have e := Option.some.inj (v.found.symm.trans ((congrArg b.world.familyAt h).trans u.found))
  have same : v.hom = u.hom := eq_of_heq (Family.mk.inj e).2.2.2
  exact congrArg (fun f => p.scheme.valuesEquiv T ((b.world.runtimeAt hd).reduct f)) same

theorem FamilyValue.apply_eq {other : Key} (v : FamilyValue b path p) (u : FamilyValue b other p)
    (h : v.key = u.key) : v.apply = u.apply :=
  v.atModel_eq u b.files.extension.types_eq h

/-- Use the actual publication and its realization, including in
worlds extended by later declarations or files. -/
theorem FamilyValue.realized {T F} {M : @Core.Model (Vector.types T) F} {e : p.scheme.Body F}
    (v : FamilyValue b path p) (hd : b.world.types = Vector.types T)
    (i : Adapter.Realization M p.scheme e (b.world.runtimeAt hd))
    (found : b.world.familyAt v.key = some i.family) :
    v.atModel hd = p.scheme.denote M e := by
  let _ := Vector.types T
  have same : v.hom = i.hom := eq_of_heq (Family.mk.inj (Option.some.inj (v.found.symm.trans found))).2.2.2
  exact (congrArg (fun h => p.scheme.valuesEquiv _ ((b.world.runtimeAt hd).reduct h)) same).trans i.denote

end Silmaril.Logic.Lem.Shallow
