module

public import Silmaril.Logic.HOL4.FromLem.Basic.Library
public import Silmaril.Logic.HOL4.FromLem.Mapping.Source

@[expose] public section

/-! # Mixing native equality, pair construction and named HOL4 calls -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering

open Lem
open Lem.Elaboration (Build Claim World)
open Lem.Library.Basic (Op)

def pairScheme : Core.Scheme :=
  ⟨2, .arr (.param 0) (.arr (.param 1) (.prod (.param 0) (.param 1)))⟩

variable {O : TypeOps} (p : Mapping.Plan) (w : World) (L : Library O) (S : Signature O)

/-- The distinguished equality needs no declaration. The intrinsic tuple
constructor needs a real import but has no source key. All other names
pass through the usual route and scheme checks. -/
inductive Target : Core.Scheme → Type where
  | named {s} (r : Mapping.Visible p w L S s) : Target s
  | equality (c : w.frag.Const Op.structural.scheme)
      (found : w.lookup Op.structural.key = some ⟨_, c⟩) : Target Op.structural.scheme
  | pair (decl : S.lookup (Product.comma (O := O)).key = some (Product.mkScheme L)) : Target pairScheme

def fragment : Core.Fragment := ⟨Target p w L S⟩

def forget : Core.Hom (fragment p w L S) w.frag
  | _, .named r => r.sym
  | _, .equality c _ => c
  | _, .pair _ => w.data _ .pair

/-- Recognize only the exact Basic key at its scheme. A plan cannot also
route that occurrence to a named symbol. For anonymous slots the linker
must positively identify its own tuple constructor. -/
def lookup (ids : w.Identities) (s : Core.Scheme) (c : w.frag.Const s) :
    Option {x : Target p w L S s // forget p w L S s x = c} := do
  match ids s c with
  | some ⟨key, found⟩ =>
    if k : key = Op.structural.key then
      guard (key ∉ p.val.map Mapping.Route.source)
      if h : s = Op.structural.scheme then
        let x := Target.equality (p := p) (L := L) (S := S) (w := w) (h ▸ c)
          (by cases h; exact k ▸ found)
        return ⟨h.symm ▸ x, by cases h; rfl⟩
      else none
    else
      let ⟨r, e⟩ ← Mapping.lookup p w L S ids s c
      return ⟨.named r, e⟩
  | none =>
    if h : s = pairScheme then
      let ⟨same⟩ ← w.symbolEq pairScheme (w.data _ .pair) (h ▸ c)
      if decl : S.lookup (Product.comma (O := O)).key = some (Product.mkScheme L) then
        return ⟨h.symm ▸ Target.pair decl, by cases h; exact same⟩
      else none
    else none

variable {p w L S} {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n}

def globals : Globals L (fragment p w L S) S n
  | Δ, ⟨s, .named r, args⟩ => (Mapping.link p w L S).globals Δ ⟨s, r, args⟩
  | _, ⟨_, .equality .., args⟩ => eqT (ty L (args (0 : Fin 1)))
  | _, ⟨_, .pair h, args⟩ =>
      .const ⟨(Product.comma (O := O)).key, Product.mkScheme L, fun i => ty L (args i)⟩ h

abbrev Annotated (p : Mapping.Plan) (L : Library O) (S : Signature O) (t : Core.Term w.frag Γ a) :=
  {u : Core.Term (fragment p w L S) Γ a // u.map (forget p w L S) = t}

def check (p : Mapping.Plan) (L : Library O) (S : Signature O) (ids : w.Identities)
    (t : Core.Term w.frag Γ a) : Option (Annotated p L S t) :=
  Mapping.annotateWith (forget p w L S) (lookup p w L S ids) t

def checkClaim (p : Mapping.Plan) (L : Library O) (S : Signature O)
    {reg start fs} (b : Build .hol reg start fs) (c : Claim b.world) :
    Option (Annotated p L S c.term) :=
  check p L S (b.files.extension.trackKeys fun _ _ => none) c.term

def closed {t : Core.Term w.frag Fin.elim0 a} (u : Annotated p L S t) : Term S [] (ty L a) :=
  translateWith globals u.val (fun i => i.elim0)

/-- Ordinary imports use the existing leaf obligation. Equality needs
the Basic interpretation. Transport of pair *values* requires the constructor
to use the standard coordinates, even if the pair equations hold. -/
def Required (N : Model S) (σ : Fin n → Ty O 0) : Core.Ref (fragment p w L S) n → Prop
  | ⟨s, .named r, args⟩ =>
      letI := w.types
      AgreesAt (Mapping.link p w L S) (w.runtime.reduct (Mapping.forget p w L S)) N σ ⟨s, r, args⟩
  | ⟨_, .equality .., _⟩ => Op.structural.Realized w.frame
  | ⟨_, .pair h, args⟩ =>
      let τ := fun i => (ty L (args i)).subst σ
      letI := w.types
      w.runtime.reduct w.data = Core.Data.model ∧ ∀ x y, HEq (N.value _ _ h τ x y) (x, y)

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering
