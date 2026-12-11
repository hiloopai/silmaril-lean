module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Targets
public import Silmaril.Logic.HOL4.FromLem.Thms

/-! # Vector operations in independently supplied target models -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church
universe u
open Core (Term TypeModel TyEnv Val)
variable {n : Nat} {a : Core.Ty n} {U : TypeModel} {s : Core.Scheme}

section HOL4
open HOL4.FromLem (Link Library Standard params closed value_ty closed_agrees)
variable {O : HOL4.TypeOps} {B : Library O} {S : HOL4.Signature O}

def link (B : Library O) (S : HOL4.Signature O) : Link B pure S where
  key _ c := nomatch c
  covers _ c := nomatch c
  declared _ c := nomatch c

variable (N : HOL4.Model S) (std : @Standard _ U B N.families) (σ : Fin n → HOL4.Ty O 0)
  (t : Term pure Fin.elim0 a)

/-- Compile before instantiating the type parameters. No named imports
or equations about target constants are required. -/
noncomputable def hol4At : @Val _ U (params N.families σ) a :=
  cast (value_ty std σ a) (((closed (link B S) t).subst σ).closed N)

theorem hol4At_eq :
    letI := U
    hol4At N std σ t = t.value (noGlobals U) (params N.families σ) :=
  eq_of_heq ((cast_heq _ _).trans (closed_agrees std (fun _ c => Empty.elim c) σ t))

theorem hol4_primitive (T : TypeModel) (c : Sym s) (σ : Fin s.arity → HOL4.Ty O 0) :
    observe T U c _ (hol4At N std σ (body c)) = model T s c (params N.families σ) := by
  rw [hol4At_eq]
  exact observe_body T U c _

end HOL4

section Isabelle
open ToIsabelle (frame fits)
open Lem.ToHOL (AtomEquiv Representation)
variable (t : Term pure Fin.elim0 a) (δ : TyEnv n)
  (N : HOLLight.Model.{u} (frame t).sig.sig) (A : AtomEquiv U (frame t).layout δ N)
  (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv N ρ)

theorem count_zero (L : ToIsabelle.Frame pure n) : L.count = 0 := by
  by_contra h
  exact Empty.elim (L.ref ⟨0, Nat.pos_of_ne_zero h⟩).sym

/-- A layout for this fragment cannot contain a user constant. -/
def represent {l : Lem.ToHOL.Layout n} {X : HOLLight.Model.{u} l.sig} (b : Lem.ToHOL.Binding pure l)
    (e : AtomEquiv U l δ X) : Representation b (noGlobals U) δ X :=
  Representation.ofAtoms b (noGlobals U) e (fun _ _ r _ => Empty.elim r.sym)

/-- Evaluate the exact checked Isabelle object term in any HOL reduct.
Only the allocated ground atoms need carrier conversions. -/
noncomputable def isabelleAt : @Val _ U δ a :=
  (A.encode ρ a (fits t).result).symm ((fits t).checked.denote N ρ ν .empty)

theorem isabelleAt_eq :
    letI := U
    isabelleAt t δ N A ρ ν = t.value (noGlobals U) δ :=
  ((A.encode ρ a (fits t).result).symm_apply_eq).mpr
    (((represent δ _ A).denote ρ (fits t).represents (fits t).bound ν .empty).trans
      (congrArg (fun xs => A.encode ρ a (fits t).result (t.eval (noGlobals U) δ xs)) (funext fun i => i.elim0)))

theorem isabelle_primitive (T : TypeModel) (c : Sym s) (δ : TyEnv s.arity)
    (N : HOLLight.Model.{u} (frame (body c)).sig.sig) (A : AtomEquiv U (frame (body c)).layout δ N)
    (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv N ρ) :
    observe T U c δ (isabelleAt (body c) δ N A ρ ν) = model T s c δ := by
  rw [isabelleAt_eq]
  exact observe_body T U c δ

end Isabelle

/-! Equality in the target theories, including on noncanonical inputs. -/

variable {T : TypeModel} {w k : Nat} (a : Core.Ty n) (f : Fin k → Fin w) (i : Fin k)

open HOL4.FromLem (Library closed params) in
theorem hol4_getGather {O : HOL4.TypeOps} {B : Library O} {S : HOL4.Signature O}
    (X : HOL4.Model S) (std : @HOL4.FromLem.Standard _ T B X.families) (σ : Fin n → HOL4.Ty O 0) :
    (((closed (link B S) (getGather a w f i)).subst σ).eq
      ((closed (link B S) (get a w (f i))).subst σ)).closed X = true := by
  apply (HOL4.Term.denote_eq_iff _ _ X _).mpr
  apply (cast_inj (HOL4.FromLem.value_ty std σ (.arr (code a w) a))).mp
  exact (hol4At_eq X std σ _).trans ((getGather_eq (params X.families σ) _ f i).trans (hol4At_eq X std σ _).symm)

open ToIsabelle (pairFrame fits_left fits_right represented_equation) in
theorem isabelle_getGather (δ : TyEnv n) :
    let s := getGather (Γ := Fin.elim0) a w f i
    let t := get (Γ := Fin.elim0) a w (f i)
    ∀ (X : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (pairFrame s t).sig).Mod),
      Lem.ToHOL.AtomEquiv T (pairFrame s t).layout δ X.obj.as.object →
        Isabelle.Pure.Valid X.obj.as ((fits_left s t).equation (fits_right s t)) := by
  intro s t X A
  exact (represented_equation s t (noGlobals T) δ X (represent δ _ A)).mpr fun ρ => getGather_eq δ ρ f i

end Silmaril.Logic.Lem.Numeric.Vector.Church
