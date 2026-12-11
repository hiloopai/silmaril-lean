module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms
public import Silmaril.Logic.Lem.Classes.Adapter.Thms
public import Silmaril.Logic.Lem.Classes.Interpretation.Thms

/-! # Scalar atoms and the selected numeral method in an open Lem expression -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals
open Core Elaboration
open Classes.Adapter (numeralClass conversion dictionaries)

variable {w : World} {ns : Namespace} {base : TypeModel} {hd : w.types = Library.Scalar.types base}
  {lib : Library.Adapter.Imports base w hd} {ctx : Classes.Adapter.Context} {ps : List String}

section
variable {ls : List String}
  {Γ : Ctx ps.length ls.length} {a : Ty ps.length}

/-- An open source dictionary. Selection depends only on the instance
table and the requested type. Local requirements read environment slots. -/
def Selects (ctx : Classes.Adapter.Context) (M : @Model (Library.Scalar.types base) w.frag)
    (ls : List String) {n : Nat} {Γ : Ctx n ls.length} (δ : TyEnv n)
    (ρ : @Env _ _ (Library.Scalar.types base) δ Γ) (a : Ty n)
    (v : @Val _ (Library.Scalar.types base) δ (numeralClass.dict a)) : Prop :=
  letI := Library.Scalar.types base
  ∃ rs, Classes.Adapter.Installed w ctx.factories rs ∧
    ∃ p : Classes.Evidence w.frag ⟨numeralClass, a⟩,
      Classes.Selected rs p ∧ p.interpret M δ ((dictionaries ls Γ).values ρ) = some v

/-- The source value uses the dictionary's fromNumeral field on the
decoded natural. Availability is proved from the conversion trace. -/
noncomputable def numeral {M : @Model (Library.Scalar.types base) w.frag} (k : Nat) (δ : TyEnv ps.length)
    (ρ : @Env _ _ (Library.Scalar.types base) δ Γ) (h : ∃ v, Selects ctx M ls δ ρ a v) :
    @Val _ (Library.Scalar.types base) δ a :=
  letI := Library.Scalar.types base
  (Classes.Dictionary.get δ h.choose conversion : Nat → Val δ a) k

theorem available (M : @Model (Library.Scalar.types base) w.frag) {k} {u : Term w.frag Γ a}
    (h : Classes.Adapter.Converted ctx ns lib (dictionaries ls Γ) k u)
    (δ : TyEnv ps.length) (ρ : @Env _ _ (Library.Scalar.types base) δ Γ) :
    ∃ v, Selects ctx M ls δ ρ a v := by
  let _ := Library.Scalar.types base
  obtain ⟨_, _, rs, hr, p, u, hp, made, _⟩ := h
  exact ⟨_, rs, hr, p, hp, (dictionaries ls Γ).eval_env (M := M) ρ ▸ made.interpret ρ⟩

end

/-- The explicit types distinguish a scalar bit from a Boolean.
All leaf terms use the installed scalar library or its class adapter. -/
inductive Form (lib : Library.Adapter.Imports base w hd) (ctx : Classes.Adapter.Context)
    (ns : Namespace) (ps : List String) : Forms ps where
  | unit {ls Γ} : Form lib ctx ns ps ⟨ls, Γ, .lit .unit, Library.Scalar.unit⟩ Fin.elim0
  | bit {ls Γ b} : Form lib ctx ns ps ⟨ls, Γ, .lit (.bit b), Library.Scalar.bit⟩ Fin.elim0
  | char {ls Γ raw k} (fits : k < 256) :
      Form lib ctx ns ps ⟨ls, Γ, .lit (.char raw k), Library.Scalar.char⟩ Fin.elim0
  | string {ls Γ raw s} : Form lib ctx ns ps ⟨ls, Γ, .lit (.str raw s), Library.Scalar.string⟩ Fin.elim0
  | number {ls Γ raw k a} (u : Term w.frag Γ a)
      (trace : Classes.Adapter.Converted ctx ns lib (dictionaries ls Γ) k u) :
      Form lib ctx ns ps ⟨ls, Γ, .lit (.num raw k), a⟩ Fin.elim0

def embed (lib : Library.Adapter.Imports base w hd) : Hom Library.Scalar.fragment w.frag :=
  letI := Library.Scalar.types base
  lib.scalar.hom

def code : Handler (Form lib ctx ns ps) (Site.Code w.frag)
  | _, _, _, .unit, _ => Library.Scalar.litUnit.map (embed lib)
  | _, _, _, .bit (b := b), _ => (Library.Scalar.litBit b).map (embed lib)
  | _, _, _, .char (k := k) _, _ => (Library.Scalar.litChar k.toUInt8).map (embed lib)
  | _, _, _, .string (s := s), _ => (Library.Scalar.litString s.toUTF8.data.toList).map (embed lib)
  | _, _, _, .number u _, _ => u

def ready : Condition (Form lib ctx ns ps) w.frag := fun _ _ => True

noncomputable def meaning (M : @Model (Library.Scalar.types base) w.frag) (δ : TyEnv ps.length) :
    Handler (Form lib ctx ns ps) (@Site.Value ps (Library.Scalar.types base) δ)
  | _, _, _, .unit, _, _ => ()
  | _, _, _, .bit (b := b), _, _ => b
  | _, _, _, .char (k := k) _, _, _ => k.toUInt8
  | _, _, _, .string (s := s), _, _ => s.toUTF8.data.toList
  | _, _, _, .number (k := k) _ h, _, ρ => numeral k δ ρ (available M h δ ρ)

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals
