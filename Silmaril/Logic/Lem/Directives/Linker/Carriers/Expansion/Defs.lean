module

public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Types

/-! # Applying selected type templates to typed Lem Core terms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion
open Core

variable {n d : Nat} {Γ Δ : Ctx n d} {a : Ty n} {F : Fragment} {r : Table} {D : TypeModel}

def scheme (r : Table) (s : Scheme) : Scheme := ⟨s.arity, type r s.body⟩

/-- Keep the original scheme as well as the symbol. Different source
schemes can become identical after type expansion. -/
inductive Symbol (r : Table) (F : Fragment) : Scheme → Type where
  | of (s : Scheme) (c : F.Const s) : Symbol r F (scheme r s)

def fragment (r : Table) (F : Fragment) : Fragment := ⟨Symbol r F⟩

def Symbol.original {s} : Symbol r F s → Σ s, F.Const s
  | .of src c => ⟨src, c⟩

def ref (r : Table) (c : Ref F n) : Ref (fragment r F) n :=
  ⟨scheme r c.scheme, .of c.scheme c.sym, fun i => type r (c.args i)⟩

theorem ref_original (c : Ref F n) : Symbol.original (ref r c).sym = ⟨c.scheme, c.sym⟩ := rfl

theorem instanceType (c : Ref F n) : (ref r c).type = type r c.type :=
  (type_subst r c.scheme.body c.args).symm

abbrev Context (r : Table) (Γ Δ : Ctx n d) := ∀ i, Δ i = type r (Γ i)

theorem Context.push (h : Context r Γ Δ) (a : Ty n) :
    Context r (Γ.push a) (Δ.push (type r a)) := Fin.cases rfl h

/-- Binder positions and applications stay fixed. Rewrite every lambda
domain, every global scheme and every type argument, including phantoms. -/
def term (r : Table) {d : Nat} {Γ Δ : Ctx n d} (h : Context r Γ Δ) {a : Ty n} :
    Term F Γ a → Term (fragment r F) Δ (type r a)
  | .var i => h i ▸ Term.var i
  | .global c => (ref r c).term (instanceType c)
  | .bool b => .bool b
  | .lam body => .lam (term r (h.push _) body)
  | .app f x => .app (term r h f) (term r h x)

theorem carrier (ok : Agrees r D) (a : Ty n) (δ : TyEnv n) :
    @Val _ D δ (type r a) = @Val _ D δ a := congrArg HOL.Pointed.carrier (denote ok a δ)

/-- Interpret the translated symbols by transport on the proved
carrier equality. The source runtime and keys need no modification. -/
def model (ok : Agrees r D) (M : @Model D F) : @Model D (fragment r F)
  | _, .of s c, δ => cast (carrier ok s.body δ).symm (M s c δ)

def env (ok : Agrees r D) (h : Context r Γ Δ) (δ : TyEnv n) (ρ : @Env _ _ D δ Γ) : @Env _ _ D δ Δ :=
  fun i => cast ((congrArg (@Val _ D δ) (h i)).trans (carrier ok _ δ)).symm (ρ i)

end Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion
