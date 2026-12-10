module

public import Silmaril.Logic.Lem.Datatype.Operators.Thms

/-! # Extending an existing Core model across a change of carrier table -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype
open Core
variable {n d : Nat}

/-- Embed an already specialized Core type as a template with no length variables. -/
def Template.closed : Ty n → Template n 0
  | .param i => .param i
  | .bool => .bool
  | .nat => .nat
  | .list a => .list (closed a)
  | .prod a b => .prod (closed a) (closed b)
  | .arr a b => .arr (closed a) (closed b)
  | .named c ns ts => .named c (fun i => .lit (ns i)) fun j => closed (ts j)

theorem Template.type_closed (t : Ty n) : (closed t).type Fin.elim0 = t := by
  induction t <;> simp only [closed, type, Ty.specialize, NumExpr.eval, *]

def Supported (old : List TypeCtor) (t : Ty n) : Prop := (Template.closed t).Uses old

variable {old : List TypeCtor} {I J : TypeModel} {F : Fragment}

theorem Agrees.type_eq (e : Agrees old J I) {a : Ty n} (safe : Supported old a) (δ : TyEnv n) :
    @Ty.denote _ J δ a = @Ty.denote _ I δ a := by
  simpa only [Template.type_closed] using (Template.closed a).denote_eq e Fin.elim0 δ safe

def SchemesOver (old : List TypeCtor) (F : Fragment) : Prop :=
  ∀ s, F.Const s → Supported old s.body

/-- Transport a pre-existing interpretation without choosing new values for its constants. -/
def Agrees.lift (e : Agrees old J I) (hs : SchemesOver old F) (M : @Model I F) : @Model J F :=
  fun s c δ => cast (congrArg HOL.Pointed.carrier (e.type_eq (hs s c) δ).symm) (M s c δ)

def TermOver (old : List TypeCtor) {d : Nat} {Γ : Ctx n d} {a : Ty n} : Term F Γ a → Prop
  | .var _ => True
  | .bool _ => True
  | .global r => ∀ i, Supported old (r.args i)
  | .lam (a := a) t => Supported old a ∧ TermOver old t
  | .app (b := b) t u => Supported old b ∧ TermOver old t ∧ TermOver old u

def Group.Checked.extend {H : Header} {G : Group H} (ok : G.Checked)
    (hs : SchemesOver H.old F) (M : @Model I F) : @Model (ok.install I) (F.sum G.fragment) :=
  @Model.sum (ok.install I) _ _ ((ok.agrees I).lift hs M) (ok.realizes I).model

end Silmaril.Logic.Lem.Datatype
