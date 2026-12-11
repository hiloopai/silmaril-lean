module

public import Silmaril.Logic.Lem.Numeric.Adapter.Resolve
public import Silmaril.Logic.Lem.Elaboration.Shape.Pattern
public import Silmaril.Logic.Lem.Numeric.Shallow.Indexed
import Silmaril.Logic.Lem.Resolution.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Proofs
open Elaboration (World Namespace components)
open Pattern.Linker.Keys (ConstructorScheme)
variable {n k : Nat} {cs : List (Constraint k)} {w : World} {ns : Namespace} {p : Surface.Path}
  {g : Global w.frame.frag n cs} {key : Ty n k}

theorem reference {w : Elaboration.Frame} {g : Global w.frag n cs}
    (h : KeyReference w ns p g key) : Reference w ns p g := by
  cases h with
  | plain hr _ => exact hr
  | member b hom τ σ hx _ _ _ _ fam _ => exact .numeric τ σ hx fam _ (fun _ _ => rfl)

theorem atFamily {w : Elaboration.Frame} {g : Global w.frag n cs} {x : Elaboration.Key}
    {f : Family w.frag} (h : Reference w ns p g) (hk : ns.Resolves (components p) x)
    (exclusive : w.lookup x = none) (found : w.familyAt x = some f) :
    ∃ (τ : Fin f.arity → Ty n k) (σ : Fin f.lengths → Core.NumExpr k)
      (valid : ∀ ν, Satisfies cs ν → Satisfies f.scheme.ranges (fun i => (σ i).eval ν)),
      ∀ ν ok, (g.atSize ν ok).val = ⟨_, f.symbol _ (valid ν ok), fun i => (τ i).erase ν⟩ := by
  cases h with
  | ordinary _ r there _ => cases r.unique hk; simp [exclusive] at there
  | numeric τ σ r there valid ref =>
    cases r.unique hk
    cases Option.some.inj (there.symm.trans found)
    exact ⟨τ, σ, valid, ref⟩

theorem at_member (h : KeyReference w.frame ns p g key)
    (ν : Assignment k) (ok : Satisfies cs ν) (amb : ¬ TupleShape.clear (g.atSize ν ok).val.scheme.body) :
    ∃ (b : Elaboration.Shape.IndexedMember) (μ : Assignment b.parent.numArity) (τ : Fin b.parent.arity → Core.Ty n),
      (∃ (x : Elaboration.Key) (hom : Core.Hom (Scheme.mk [] b.body).fragment w.frag) (bound : Satisfies [] μ),
        ns.Resolves (components p) x ∧ w.familyAt x = some ⟨_, _, ⟨[], b.body⟩, hom⟩ ∧
        (g.atSize ν ok).val = ⟨_, hom _ (.mk μ bound), τ⟩) ∧
      ConstructorScheme w ns p (.named b.parent μ τ) (b.specialize μ) ∧
      key.erase ν = ((b.specialize μ).key.val).subst τ ∧
      TupleShape.Valid (key.erase ν) ∧ TupleShape.lower (key.erase ν) = g.type.erase ν := by
  cases h with
  | plain _ clear => exact (amb (clear ν ok)).elim
  | member b hom τ σ hx tag ex mod found family ordinary =>
    let μ := fun i => (σ i).eval ν
    let args := fun i => (τ i).erase ν
    let ks := fun i => (⟨τ i, TupleShape.Symbolic.ordinary (ordinary i)⟩ : TupleShape.Symbolic.Key (τ i))
    exact ⟨b, μ, args, ⟨_, hom, by simp [Satisfies], hx, family, rfl⟩,
      .indexed tag ex mod found family rfl ⟨_, _, rfl, rfl⟩,
      Ty.erase_subst _ _ _ _, ((b.key.subst ks σ).erase ν).property⟩

end Silmaril.Logic.Lem.Numeric.Adapter.Proofs

namespace Silmaril.Logic.Lem.Numeric.Source.Proofs

variable {F : Core.Fragment} {s : Signature} {gs : Resolution F s} {ls : Locals s} {e : Surface.ExprNode}
  {a key : s.params.Ty} {t : Expr F s.scheme.ranges (ctx ls) a}

theorem at_tuple (h : LowersIn gs ls e t key) {xs : List Surface.Expr}
    (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν) (eq : e = .tuple xs) :
    ∃ ks : List s.params.Ty, ks.length = xs.length ∧ key.erase ν = (TupleShape.Symbolic.tuple ks).erase ν := by
  induction h with
  | @convert ls x a b t same h ih => rw [← same ν ok]; exact ih eq
  | keyedConvert h same ih => rw [← same ν ok]; exact ih eq
  | @pair ls x y a b u v k j _ _ _ _ => cases eq; exact ⟨[k, j], rfl, rfl⟩
  | @tuple ls x y z xs a b u v k ks _ _ count _ _ =>
    cases eq
    exact ⟨k :: ks, congrArg Nat.succ count, rfl⟩
  | _ => cases eq

theorem tuple_arity {xs : List Surface.Expr} (h : LowersIn gs ls (.tuple xs) t key)
    (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν)
    {ks : List s.params.Ty} (known : key.erase ν = (TupleShape.Symbolic.tuple ks).erase ν) :
    xs.length = ks.length := by
  obtain ⟨ts, count, shape⟩ := at_tuple h ν ok rfl
  have eq := shape.symm.trans known
  rw [← count]
  rcases ts with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rcases ks with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
    first | rfl | exact congrArg Core.TypeCtor.arity (Core.Ty.named.inj eq).1 | cases eq

theorem components {x y : Surface.Expr} {xs : List Surface.Expr} (h : LowersIn gs ls e t key)
    (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν) (eq : e = .tuple (x :: y :: xs)) :
    ∃ (A B d r : s.params.Ty) (u : Expr F s.scheme.ranges (ctx ls) A)
        (v : Expr F s.scheme.ranges (ctx ls) B),
      LowersIn gs ls x.val u d ∧ LowersIn gs ls (if xs.isEmpty then y.val else .tuple (y :: xs)) v r ∧
      a.erase ν = .prod (A.erase ν) (B.erase ν) ∧
      ∀ (T : Core.TypeModel) (M : @Core.Model (Vector.types T) F) δ ρ,
        HEq (t.eval M ν ok δ ρ) (u.eval M ν ok δ ρ, v.eval M ν ok δ ρ) := by
  induction h with
  | @convert ls x a b t same h ih | @keyedConvert ls x a b t same _ _ h _ ih =>
    obtain ⟨A, B, d, r, u, v, hu, hv, ty, ev⟩ := ih eq
    exact ⟨A, B, d, r, u, v, hu, hv, (same ν ok).symm.trans ty,
      fun T M δ ρ => (eqRec_heq _ _).trans (ev T M δ ρ)⟩
  | pair hu hv _ _ | tuple hu hv _ _ _ =>
    cases eq
    exact ⟨_, _, _, _, _, _, hu, hv, rfl, fun _ _ _ _ => HEq.rfl⟩
  | _ => cases eq

theorem at_application {f x : Surface.Expr} (h : LowersIn gs ls e t key)
    (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν) (eq : e = .app f x) :
    ∃ (A B d r : s.params.Ty) (u : Expr F s.scheme.ranges (ctx ls) (.arr A B))
        (v : Expr F s.scheme.ranges (ctx ls) A),
      LowersIn gs ls f.val u (.arr d r) ∧ LowersIn gs ls x.val v d ∧
      key.erase ν = r.erase ν ∧ a.erase ν = B.erase ν ∧
      ∀ (T : Core.TypeModel) (M : @Core.Model (Vector.types T) F) δ ρ,
        HEq (t.eval M ν ok δ ρ) ((u.eval M ν ok δ ρ) (v.eval M ν ok δ ρ)) := by
  induction h with
  | @convert ls x a b t same h ih =>
    obtain ⟨A, B, d, r, u, v, hf, hx, rk, bk, ev⟩ := ih eq
    exact ⟨A, B, d, r, u, v, hf, hx, (same ν ok).symm.trans rk, (same ν ok).symm.trans bk,
      fun T M δ ρ => (eqRec_heq _ _).trans (ev T M δ ρ)⟩
  | @keyedConvert ls x a b t same k j h equal ih =>
    obtain ⟨A, B, d, r, u, v, hf, hx, rk, bk, ev⟩ := ih eq
    exact ⟨A, B, d, r, u, v, hf, hx, (equal ν ok).symm.trans rk, (same ν ok).symm.trans bk,
      fun T M δ ρ => (eqRec_heq _ _).trans (ev T M δ ρ)⟩
  | app hf hx _ _ =>
    cases eq
    exact ⟨_, _, _, _, _, _, hf, hx, rfl, rfl, fun _ _ _ _ => HEq.rfl⟩
  | _ => cases eq

end Silmaril.Logic.Lem.Numeric.Source.Proofs

namespace Silmaril.Logic.Lem
open Elaboration (World Extension components)
open Standard.Variant.Indexed (Exported)
variable {w v : World} {g : Datatype.Indexed.Schema} {i : g.header.Index} {c : g.group.Tag i}
  {x : String} (E : Exported w g) (name : (g.group.body i).constructorName c = some x)
  (sized : (g.heads i).numArity ≠ 0)

include name sized in
/-- The symbolic occurrence itself denotes the injection of this
member under all caller assignments and carrier environments.
The width substitution is fixed before either is chosen. -/
theorem Numeric.Adapter.Proofs.eval_indexed {ns path n k} {cs : List (Numeric.Constraint k)}
    {u : Numeric.Global v.frame.frag n cs} (r : Numeric.Adapter.Reference v.frame ns path u)
    (e : Extension w v) (key : ns.Resolves (components path) (g.header.modulePath ++ [x]))
    (exclusive : v.lookup (g.header.modulePath ++ [x]) = none) :
    letI := w.types
    ∃ (τ : Fin (g.heads i).arity → Numeric.Ty n k) (σ : Fin (g.heads i).numArity → Core.NumExpr k),
      ∀ ν ok (δ : Core.TyEnv n),
        let μ := fun j => (σ j).eval ν
        let args := fun j => (τ j).erase ν
        let carriers := fun j => (args j).denote δ
        let ref := (u.atSize ν ok).val
        u.type.erase ν = (g.labels.ctorTy i c μ).subst args ∧
        HEq (v.runtimeAt e.types_eq _ ref.sym (fun j => (ref.args j).denote δ))
          (Core.Curried.curry carriers _ _ (E.layout.make i (μ, carriers) c)) := by
  let _ := w.types
  obtain ⟨f, found⟩ := Numeric.indexed_after E name sized e
  obtain ⟨τ, σ, valid, atSize⟩ := Numeric.Adapter.Proofs.atFamily r key exclusive found
  refine ⟨τ, σ, fun ν ok δ => ?_⟩
  have ty := (u.atSize ν ok).property.symm
  rw [atSize ν ok] at ty
  dsimp only
  rw [atSize ν ok, ← g.labels.erase_ctorScheme]
  exact ⟨ty, (heq_of_eq ((g.labels.ctorFamily i c).eval_map _ _ _ f.agrees _ (valid ν ok) _)).trans
    (g.labels.ctorFamily_eval i c _ E.layout _ (valid ν ok))⟩

end Silmaril.Logic.Lem
