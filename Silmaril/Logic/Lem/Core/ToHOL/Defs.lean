module

public import Silmaril.Logic.Lem.Core.Defs
public import Silmaril.Logic.Lem.Core.ToHOL.Application.Defs
import Silmaril.Proofs.Logic.Lem.Core.Application

/-!
# Representation in Silmaril's sorted HOL

Type parameters become fresh base symbols. Nominal operators, products and lists are
type families. Each explicit instance of a global becomes a term primitive.
Neither the representation nor its image uses HOL subtypes or choice.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Core.ToHOL

inductive Family (n : Nat) : HOL.Kind → Type where
  | param (i : Fin n) : Family n .star
  | nat : Family n .star
  | named (c : TypeCtor) (sizes : Fin c.numArity → Nat) : Family n (HOL4.kind c.arity)
  | list : Family n (.arr .star .star)
  | prod : Family n (.arr .star (.arr .star .star))

def sig (F : Fragment) (n : Nat) : HOL.Signature
  | .tm => Ref F n
  | .kind k => Family n k

variable {n d : Nat} {F : Fragment}

def ty (F : Fragment) : Ty n → HOL.Ty (sig F n)
  | .named c sizes args =>
      applyArgs c.arity (.primFam (Family.named c sizes)) (fun i => ty F (args i))
  | .param i => .primFam (Family.param i)
  | .bool => .boolTy
  | .nat => .primFam Family.nat
  | .list a => .tyApp (.primFam Family.list) (ty F a)
  | .prod a b => .tyApp (.tyApp (.primFam Family.prod) (ty F a)) (ty F b)
  | .arr a b => .arr (ty F a) (ty F b)

instance : HOL.SigTyping (sig F n) where
  HasType r A := A = ty F (Ref.type r)

instance : HOL.FunctionalSigTyping (sig F n) where
  typeOf r := ty F (Ref.type r)
  hasType_iff := Iff.rfl

def ctx (F : Fragment) (Γ : Ctx n d) : HOL.BoundCtx (sig F n) d := fun i => ty F (Γ i)

/-- Translation is defined even before application types have been checked. -/
def term {d : Nat} : Linked F n d → HOL.Tm (sig F n) d
  | .var i => .bv i
  | .global r => .primTm r
  | .bool b => .bool b
  | .lam a t => .lam (ty F a) (term t)
  | .app t u => .app (term t) (term u)

variable [TypeModel]

def family (δ : TyEnv n) : {k : HOL.Kind} → Family n k → HOL.DenoteKind k
  | _, .named c sizes => curry c.arity (TypeModel.interpret c sizes)
  | _, .param i => δ i
  | _, .nat => ⟨Nat, 0⟩
  | _, .list => listCarrier
  | _, .prod => prodCarrier

@[instance_reducible] def families (F : Fragment) (δ : TyEnv n) : HOL.FamilyModel (sig F n) :=
  ⟨family δ⟩

private theorem denote_named (F : Fragment) (δ : TyEnv n) (c : TypeCtor)
    (sizes : Fin c.numArity → Nat) (xs : Fin c.arity → HOL.Ty (sig F n)) :
    @HOL.DenoteFam _ (families F δ) .star (applyArgs c.arity (.primFam (Family.named c sizes)) xs) =
      TypeModel.interpret c sizes (fun i => @HOL.DenoteFam _ (families F δ) .star (xs i)) := by
  letI := families F δ
  apply Proofs.denote_applyArgs
  exact HOL.DenoteFam.eq_1 (Sig := sig F n) (HOL4.kind c.arity) (Family.named c sizes)

omit [TypeModel] in
private theorem denoteFam_arr {S : HOL.Signature} [HOL.FamilyModel S] (a b : HOL.Ty S) :
    HOL.DenoteFam (.arr a b) = arrCarrier (HOL.DenoteFam a) (HOL.DenoteFam b) := by
  rw [HOL.DenoteFam]; rfl

theorem denoteFam_ty (F : Fragment) (δ : TyEnv n) (a : Ty n) :
    @HOL.DenoteFam _ (families F δ) .star (ty F a) = a.denote δ := by
  induction a <;>
    simp only [ty, HOL.DenoteFam.eq_4, denote_named, denoteFam_arr, Ty.denote, *] <;> rfl

theorem denoteTy_ty (F : Fragment) (δ : TyEnv n) (a : Ty n) :
    @HOL.DenoteTy _ (families F δ) (ty F a) = Val δ a := by
  letI := families F δ
  exact (Proofs.denoteTy_carrier _).trans (congrArg HOL.Pointed.carrier (denoteFam_ty F δ a))

def encode (F : Fragment) (δ : TyEnv n) (a : Ty n) (x : Val δ a) :
    @HOL.DenoteTy _ (families F δ) (ty F a) :=
  cast (denoteTy_ty F δ a).symm x

/-- An induced HOL model. Instances of one scheme share the same shallow definition. -/
@[instance_reducible] def primitives (M : Model F) (δ : TyEnv n) :
    @HOL.TermModel (sig F n) _ (families F δ) :=
  letI := families F δ
  { denote r _ h := h.symm ▸ encode F δ (Ref.type r) (Ref.eval M δ r) }

def env {Γ : Ctx n d} (F : Fragment) (δ : TyEnv n) (ρ : Env δ Γ) :
    @HOL.BoundEnv _ (families F δ) _ (ctx F Γ) :=
  fun i _ h => h ▸ encode F δ (Γ i) (ρ i)

end Silmaril.Logic.Lem.Core.ToHOL
