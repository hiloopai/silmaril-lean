module

public import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Alignment
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! Identify the published constructors on the allocated option carrier. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Index.Proofs
open Core Elaboration Structural Recursion.Spine
open Recursion (one)
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project Index.origin
variable (isa : Bool)
open Datatype.Adapter (anchor)

def make {H : Datatype.Header} {G A : Datatype.Group H} {D : TypeModel} (h : G.Realizes D)
    (e : G = A) (δ : TyEnv H.params) (i : H.Index) (c : A.Tag i) : Val δ (A.ctorTy anchor i c) :=
  cast (by cases e; rfl) (h.model _ (.op anchor i (Source.tag e i c) .ctor) δ)

theorem make_eq {H : Datatype.Header} {G A : Datatype.Group H} {D : TypeModel} (h : G.Realizes D)
    (e : G = A) (δ : TyEnv H.params) (i : H.Index) (c : A.Tag i) :
    make h e δ i c = (e ▸ h).model _ (.op anchor i c .ctor) δ := by cases e; rfl
variable (δ : TyEnv 1)

def mkCtor (i : Fin 2) :=
  let p := checked isa
  make (p.original p.law) p.eq δ 0 i

theorem nCtor : (nothing isa).apply δ = mkCtor isa δ 0 := by cases isa <;> lem_rfl

theorem jCtor : (just isa).apply δ = mkCtor isa δ 1 := by cases isa <;> lem_rfl

theorem nValue {old : List TypeCtor} {D : TypeModel} (h : (Maybe.group old).Realizes D)
    (ν : Fin 0 → Nat) :
    h.model _ (.op (G := Maybe.group old) ν 0 (0 : Fin 2) .ctor) δ = repAt h ν δ none := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  exact h.ctor_eq Fin.elim0 0 (0 : Fin 2) δ (fun i : Fin 0 => i.elim0)

theorem jValue {old : List TypeCtor} {D : TypeModel} (h : (Maybe.group old).Realizes D)
    (ν : Fin 0 → Nat) :
    h.model _ (.op (G := Maybe.group old) ν 0 (1 : Fin 2) .ctor) δ = fun x => repAt h ν δ (some x) := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  funext x
  exact h.ctor_eq Fin.elim0 0 (1 : Fin 2) δ (fun _ => x)

theorem n_eval {d} {Γ : Ctx 1 d} (ρ : @Env _ _ (types isa) δ Γ) :
    @Term.eval _ (types isa) _ (runtime isa) δ _ _ _ ((nothingRef isa).term (nothing_type isa)) ρ = rep isa δ none := by
  let _ := types isa
  have h : HEq (((nothingRef isa).term (nothing_type isa)).eval (runtime isa) δ ρ) ((nothing isa).apply δ) :=
    (nothingRef isa).eval_term (nothing_type isa) (runtime isa) δ ρ
  rw [nCtor] at h
  dsimp only [mkCtor] at h
  erw [make_eq, nValue] at h
  apply eq_of_heq
  refine h.trans ?_
  unfold rep
  have ep : Maybe.Source.params (types isa) (k := 0) δ = δ := by funext i; rw [Fin.eq_zero i]; rfl
  have gen (τ : TyEnv 1) (ν : Fin 0 → Nat) (e : τ = δ) :
      HEq (repAt (checked isa).law anchor δ none) (repAt (checked isa).law ν τ none) := by
    subst τ; rw [show ν = anchor from Subsingleton.elim _ _]
  exact gen _ _ ep

theorem j_eval {d} {Γ : Ctx 1 d} (ρ : @Env _ _ (types isa) δ Γ) :
    @Term.eval _ (types isa) _ (runtime isa) δ _ _ _ ((justRef isa).term (just_type isa)) ρ =
      (fun x => rep isa δ (some x)) := by
  let _ := types isa
  have h : HEq (((justRef isa).term (just_type isa)).eval (runtime isa) δ ρ) ((just isa).apply δ) :=
    (justRef isa).eval_term (just_type isa) (runtime isa) δ ρ
  rw [jCtor] at h
  dsimp only [mkCtor] at h
  erw [make_eq, jValue] at h
  apply eq_of_heq
  refine h.trans ?_
  unfold rep
  have ep : Maybe.Source.params (types isa) (k := 0) δ = δ := by funext i; rw [Fin.eq_zero i]; rfl
  have gen (τ : TyEnv 1) (ν : Fin 0 → Nat) (e : τ = δ) :
      HEq ((fun x => repAt (checked isa).law anchor δ (some x))) ((fun x => repAt (checked isa).law ν τ (some x))) := by
    subst τ; rw [show ν = anchor from Subsingleton.elim _ _]
  exact gen _ _ ep

end
end Silmaril.Logic.Lem.Library.Lists.Index.Proofs
