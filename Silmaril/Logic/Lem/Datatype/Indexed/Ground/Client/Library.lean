module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Defs

/-! # Products, lists and logical operators in paired clients -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Program
open Core
variable {D J : TypeModel} {F G : Fragment} {M : @Model D F} {N : @Model J G}
  {d : Nat} {Γ : Context D J d} {a b : Types D J}
  (L : @Sugar.Library D _ M) (R : @Sugar.Library J _ N)

def pair (x : Program M N Γ a) (y : Program M N Γ b) : Program M N Γ (a.prod b) :=
  ⟨.app (.app ((Data.pair _ _).map (letI := D; L.data.hom)) x.src) y.src,
   .app (.app ((Data.pair _ _).map R.data.hom) x.dst) y.dst, fun ρ => by
    simp only [run, Term.eval, Pattern.Includes.eval, Data.eval_pair]
    exact Prod.ext (x.commutes ρ) (y.commutes ρ)⟩

def fst (x : Program M N Γ (a.prod b)) : Program M N Γ a :=
  ⟨.app ((Data.fst _ _).map (letI := D; L.data.hom)) x.src, .app ((Data.fst _ _).map R.data.hom) x.dst, fun ρ => by
    simp only [run, Term.eval, Pattern.Includes.eval, Data.eval_fst]
    exact congrArg Prod.fst (x.commutes ρ)⟩

def snd (x : Program M N Γ (a.prod b)) : Program M N Γ b :=
  ⟨.app ((Data.snd _ _).map (letI := D; L.data.hom)) x.src, .app ((Data.snd _ _).map R.data.hom) x.dst, fun ρ => by
    simp only [run, Term.eval, Pattern.Includes.eval, Data.eval_snd]
    exact congrArg Prod.snd (x.commutes ρ)⟩

def nil (a : Types D J) : Program M N Γ a.list :=
  ⟨(Lists.nil _).map (letI := D; L.lists.hom), (Lists.nil _).map R.lists.hom, fun _ => by
    simp only [run, Pattern.Includes.eval, Lists.eval_nil]; rfl⟩

def cons (x : Program M N Γ a) (xs : Program M N Γ a.list) : Program M N Γ a.list :=
  ⟨.app (.app ((Lists.cons _).map (letI := D; L.lists.hom)) x.src) xs.src,
   .app (.app ((Lists.cons _).map R.lists.hom) x.dst) xs.dst, fun ρ => by
    simp only [run, Term.eval, Pattern.Includes.eval, Lists.eval_cons]
    exact congrArg₂ List.cons (x.commutes ρ) (xs.commutes ρ)⟩

theorem same_bool (p : Program M N Γ .bool) (ρ : @Env _ _ J Fin.elim0 Γ.dst) :
    run N p.dst ρ = run M p.src (Γ.env ρ) := p.commutes ρ

def branch (p : Program M N Γ .bool) (yes no : Program M N Γ a) : Program M N Γ a :=
  ⟨(letI := D; Pattern.branch L.data p.src yes.src no.src), Pattern.branch R.data p.dst yes.dst no.dst, fun ρ => by
    have h := p.same_bool ρ; unfold run at h ⊢; rw [Sugar.eval_branch, Sugar.eval_branch, h]
    split <;> first | exact yes.commutes ρ | exact no.commutes ρ⟩

theorem equation (x y : Program M N Γ a) (ρ : @Env _ _ J Fin.elim0 Γ.dst) :
    run N x.dst ρ = run N y.dst ρ ↔ run M x.src (Γ.env ρ) = run M y.src (Γ.env ρ) := by
  rw [← x.commutes, ← y.commutes]; exact a.back.injective.eq_iff.symm

def equal (s : @Sugar.EqualityAt D _ _ M a.src) (t : @Sugar.EqualityAt J _ _ N a.dst)
    (x y : Program M N Γ a) : Program M N Γ .bool :=
  ⟨.app (L.singleton s x.src) y.src, .app (R.singleton t x.dst) y.dst, fun ρ => by
    apply Bool.eq_iff_iff.mpr
    erw [Sugar.eval_singleton, Sugar.eval_singleton]
    exact x.equation y ρ⟩

def all (s : @Sugar.Full D _ M) (t : @Sugar.Full J _ N)
    (p : Program M N Γ (a.arr .bool)) : Program M N Γ .bool :=
  ⟨.app (s.all _) p.src, .app (t.all _) p.dst, fun ρ => by
    apply Bool.eq_iff_iff.mpr
    erw [Sugar.eval_all, Sugar.eval_all]
    exact a.back.forall_congr (fun x => iff_of_eq (congrArg (· = true) (p.call ρ x)))⟩

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Program
