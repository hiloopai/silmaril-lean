module

public import Silmaril.Logic.HOL4.FromLem.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Translation

@[expose] public section

/-! # Preservation of Lem values at every HOL4 type instance -/

namespace Silmaril.Logic.HOL4.FromLem

open Lem

variable {O : TypeOps} {S : Signature O} {B : Library O} {F : Core.Fragment}
variable {types : Core.TypeModel}
variable {H : Families O} {n d : Nat} {L : Link B F S} {M : Core.Model F} {N : Model S}
variable {Γ : Core.Ctx n d} {Δ : List (Ty O n)} {a : Core.Ty n}

/-- Specialized nominal heads remain distinct even at equal carriers. -/
theorem Library.Separated.named_inj (sep : B.Separated) {x y : Nominal}
    {as : Fin x.1.arity → Core.Ty n} {bs : Fin y.1.arity → Core.Ty n}
    (h : ty B (.named x.1 x.2 as) = ty B (.named y.1 y.2 bs)) : x = y :=
  Proofs.Logic.HOL4.FromLem.named_inj sep h

/-- The carrier supplied for a type parameter is the kernel value type.
This uses no interpretation laws for imported operations. -/
theorem pointed_carrier (H : Families O) (A : Ty O 0) : (pointed H A).carrier = Value H A :=
  Proofs.Logic.HOL4.FromLem.carrier H A

theorem pointed_ty (std : Standard B H) (σ : Fin n → Ty O 0) (a : Core.Ty n) :
    pointed H ((ty B a).subst σ) = a.denote (params H σ) :=
  Proofs.Logic.HOL4.FromLem.pointed_ty std σ a

theorem value_ty (std : Standard B H) (σ : Fin n → Ty O 0) (a : Core.Ty n) :
    Value H ((ty B a).subst σ) = Core.Val (params H σ) a :=
  Proofs.Logic.HOL4.FromLem.value_ty std σ a

theorem Agrees.uses (globals : Agrees L M N) (σ : Fin n → Ty O 0) (t : Core.Term F Γ a) :
    OnUses (AgreesAt L M N σ) t := by
  induction t <;> simp only [OnUses, *] <;> try trivial
  exact globals _ _ _

theorem OnUses.mono {P Q : Core.Ref F n → Prop} (h : ∀ r, P r → Q r) (t : Core.Term F Γ a) :
    OnUses P t → OnUses Q t := by
  induction t <;> simp only [OnUses] <;> aesop

theorem AgreesAt.globals (std : Standard B N.families) (σ : Fin n → Ty O 0) (r : Core.Ref F n)
    (h : AgreesAt L M N σ r) : Globals.AgreesAt L.globals M N σ r :=
  Proofs.Logic.HOL4.FromLem.eval_global std σ r h

/-- Compose named or inline replacements through arbitrary applications and binders. -/
theorem eval_with {g : Globals B F S n} (std : Standard B N.families)
    (σ : Fin n → Ty O 0) (t : Core.Term F Γ a) (ok : OnUses (Globals.AgreesAt g M N σ) t)
    (v : Slots B Γ Δ) (ρ : Core.Env (params N.families σ) Γ)
    (η : Env N.families (Δ.map (Fam.subst σ)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst σ)).denote N η) (ρ i)) :
    HEq (((translateWith g t v).subst σ).denote N η) (t.eval M (params N.families σ) ρ) :=
  Proofs.Logic.HOL4.FromLem.eval_with std σ t ok v ρ η vars

/-- No unused global or unused instance needs to agree. -/
theorem eval_uses (std : Standard B N.families)
    (σ : Fin n → Ty O 0) (t : Core.Term F Γ a) (ok : OnUses (AgreesAt L M N σ) t)
    (v : Slots B Γ Δ) (ρ : Core.Env (params N.families σ) Γ)
    (η : Env N.families (Δ.map (Fam.subst σ)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst σ)).denote N η) (ρ i)) :
    HEq (((translate L t v).subst σ).denote N η) (t.eval M (params N.families σ) ρ) :=
  eval_with std σ t (OnUses.mono (AgreesAt.globals std σ) t ok) v ρ η vars

/-- Pointwise agreement on the variables and imported declarations suffices.
The term is translated once, before its parameters are instantiated. -/
theorem eval_translate (std : Standard B N.families) (globals : Agrees L M N)
    (σ : Fin n → Ty O 0) (t : Core.Term F Γ a) (v : Slots B Γ Δ)
    (ρ : Core.Env (params N.families σ) Γ) (η : Env N.families (Δ.map (Fam.subst σ)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst σ)).denote N η) (ρ i)) :
    HEq (((translate L t v).subst σ).denote N η) (t.eval M (params N.families σ) ρ) :=
  eval_uses std σ t (globals.uses σ t) v ρ η vars

/-- Compare the checked sorted HOL shallow value directly with Lem. -/
theorem checked_value (K : KernelModel O) (std : Standard B K.families)
    (globals : Agrees L M (K.restrict S)) (σ : Fin n → Ty O 0)
    (t : Core.Term F Γ a) (v : Slots B Γ Δ) (ρ : Core.Env (params K.families σ) Γ)
    (ν : @HOL.FreeEnv _ K.families.toHOL) (η : Env K.families (Δ.map (Fam.subst σ)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst σ)).denote (K.restrict S) η) (ρ i)) :
    letI := K.families.toHOL
    letI := K.terms
    HEq (((translate L t v).subst σ).lower.typing.value ν η) (t.eval M (params K.families σ) ρ) :=
  (heq_of_eq (((translate L t v).subst σ).value_lower K ν η)).trans
    (eval_translate std globals σ t v ρ η vars)

theorem closed_agrees (std : Standard B N.families) (globals : Agrees L M N)
    (σ : Fin n → Ty O 0) (t : Core.Term F Fin.elim0 a) :
    HEq (((closed L t).subst σ).closed N) (t.value M (params N.families σ)) :=
  eval_translate std globals σ t _ _ _ (fun i => i.elim0)

theorem definition?_isSome_iff (q : QName) (ext : q.external) (fresh : S.lookup q = none)
    (s : Core.Scheme) (covers : ∀ i, i ∈ (ty B s.body).vars) (body : Core.Linked F s.arity 0) :
    (definition? L q ext fresh s covers body).isSome ↔ Core.HasType F Fin.elim0 body s.body := by
  rw [definition?, Option.isSome_map]
  exact Core.check_isSome_iff

/-- Read the translated constant itself in any extending model that
satisfies its equation at the requested instance. -/
theorem definition_agrees (q : QName) (ext : q.external) (fresh : S.lookup q = none) (s : Core.Scheme)
    (covers : ∀ i, i ∈ (ty B s.body).vars) (body : Core.Term F Fin.elim0 s.body)
    (σ : Fin s.arity → Ty O 0) :
    let D := definition L q ext fresh s covers body
    ∀ (X : Model D.target), Standard B X.families → Agrees L M (X.reduct D.inclusion) →
      (D.equation σ).closed X = true →
      HEq ((D.ref σ).closed X) (body.value M (params X.families σ)) := by
  intro D X std globals eq
  exact (heq_of_eq ((D.equation_iff X σ).1 eq)).trans
    (closed_agrees (N := X.reduct D.inclusion) std globals σ body)

/-- A model exists with the prescribed families and imports. Additional
assertions about the target constants are separate obligations. -/
theorem realize (std : Standard B H) (inj : Function.Injective L.name) (M : Core.Model F) :
    ∃ N : Model S, N.families = H ∧ Agrees L M N :=
  Proofs.Logic.HOL4.FromLem.realize std inj M

end Silmaril.Logic.HOL4.FromLem
