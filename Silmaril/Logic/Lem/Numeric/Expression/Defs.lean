module

public import Silmaril.Logic.Lem.Numeric.Vector.Defs

/-! # Symbolic vector expressions over an existing Core context and fragment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric

open Core (NumExpr Ctx Term Fragment Hom TypeModel TyEnv Env Val Model)

variable {k n d : Nat}

/-- A local Core context may itself mention the assigned sizes. -/
abbrev Context (n k d : Nat) := Assignment k → Ctx n d

def Context.push (Γ : Context n k d) (a : Ty n k) : Context n k (d+1) :=
  fun ν => (Γ ν).push (a.erase ν)

/-- A linker can insert its own checked subterms at the leaves. Bounds and conversions
must hold for *all* instances satisfying the declared ranges. -/
inductive Expr (F : Fragment) (cs : List (Constraint k)) :
    {d : Nat} → Context n k d → Ty n k → Type
  | leaf {d : Nat} {Γ : Context n k d} {a}
      (t : ∀ ν, Satisfies cs ν → Term F (Γ ν) (a.erase ν)) : Expr F cs Γ a
  /-- An inserted basis reference. Its interpretation must be tracked
  separately from source-written globals when varying a model. -/
  | primitive {d : Nat} {Γ : Context n k d} {a}
      (r : ∀ ν, {t : Core.Ref F n // t.type = a.erase ν}) : Expr F cs Γ a
  | lam {d : Nat} {Γ : Context n k d} {a b} (body : Expr F cs (Γ.push a) b) : Expr F cs Γ (.arr a b)
  | app {d : Nat} {Γ : Context n k d} {a b} (f : Expr F cs Γ (.arr a b)) (x : Expr F cs Γ a) : Expr F cs Γ b
  | convert {d : Nat} {Γ : Context n k d} {a b} (x : Expr F cs Γ a)
      (same : ∀ ν, Satisfies cs ν → a.erase ν = b.erase ν) : Expr F cs Γ b
  | cond {d : Nat} {Γ : Context n k d} (a : Ty n k) :
      Expr F cs Γ (.arr .bool (.arr a (.arr a a)))
  | pair {d : Nat} {Γ : Context n k d} (a b : Ty n k) :
      Expr F cs Γ (.arr a (.arr b (.prod a b)))
  | size {d : Nat} {Γ : Context n k d} (w : NumExpr k) : Expr F cs Γ .nat
  | bit {d : Nat} {Γ : Context n k d} (b : Bool) : Expr F cs Γ .bit
  | literal {d : Nat} {Γ : Context n k d} {a}
      (w : Nat) (xs : Fin w → Expr F cs Γ a) : Expr F cs Γ (.vector a (.lit w))
  | index {d : Nat} {Γ : Context n k d} {a w} (xs : Expr F cs Γ (.vector a w)) (i : NumExpr k)
      (lt : Entails cs (.le (.add i (.lit 1)) w)) : Expr F cs Γ a
  | slice {d : Nat} {Γ : Context n k d} {a w} (xs : Expr F cs Γ (.vector a w)) (lo hi count : NumExpr k)
      (end_eq : Entails cs (.eq (.add lo count) hi))
      (fits : Entails cs (.le hi w)) : Expr F cs Γ (.vector a count)

variable {F : Fragment} {cs : List (Constraint k)}

def Expr.lower (D : Hom Core.Data.fragment F) (V : Hom Vector.fragment F)
    (ν : Assignment k) (ok : Satisfies cs ν) {d : Nat} {Γ : Context n k d} :
    {a : Ty n k} → Expr F cs Γ a → Term F (Γ ν) (a.erase ν)
  | _, .leaf t => t ν ok
  | _, .primitive r => (r ν).val.term (r ν).property
  | _, .lam t => .lam (t.lower D V ν ok)
  | _, .app f x => .app (f.lower D V ν ok) (x.lower D V ν ok)
  | _, .convert x same => same ν ok ▸ x.lower D V ν ok
  | _, .cond a => (Core.Data.cond (a.erase ν)).map D
  | _, .pair a b => (Core.Data.pair (a.erase ν) (b.erase ν)).map D
  | _, .size w => (Core.Data.numeral (w.eval ν)).map D
  | _, .bit b => (Vector.bitLit b).map V
  | _, .literal (a := a) w xs => Vector.build V (a.erase ν) w (fun i => (xs i).lower D V ν ok)
  | _, .index (w := w) xs i lt =>
      .app ((Vector.get _ (w.eval ν) ⟨i.eval ν, lt ν ok⟩).map V) (xs.lower D V ν ok)
  | _, .slice (a := a) (w := w) xs lo _ count end_eq fits =>
      let h := Nat.le_trans (Nat.le_of_eq (end_eq ν ok)) (fits ν ok)
      .app ((Vector.sub (a.erase ν) (w.eval ν) (lo.eval ν) (count.eval ν) h).map V)
        (xs.lower D V ν ok)

/-- Direct positional semantics, independent of primitive names and Core lowering. -/
def Expr.eval {T : TypeModel} (M : @Model (Vector.types T) F)
    (ν : Assignment k) (ok : Satisfies cs ν) (δ : TyEnv n)
    {d : Nat} {Γ : Context n k d} (ρ : @Env _ _ (Vector.types T) δ (Γ ν)) :
    {a : Ty n k} → Expr F cs Γ a → @Val _ (Vector.types T) δ (a.erase ν)
  | _, .leaf t => letI := Vector.types T; (t ν ok).eval M δ ρ
  | _, .primitive r => letI := Vector.types T; ((r ν).val.term (r ν).property).eval M δ ρ
  | _, .lam t => letI := Vector.types T; fun x => t.eval M ν ok δ (ρ.push x)
  | _, .app f x => f.eval M ν ok δ ρ (x.eval M ν ok δ ρ)
  | _, .convert x same => same ν ok ▸ x.eval M ν ok δ ρ
  | _, .cond _ => fun (c : Bool) x y => if c then x else y
  | _, .pair _ _ => Prod.mk
  | _, .size w => w.eval ν
  | _, .bit b => b
  | _, .literal _ xs => fun i => (xs i).eval M ν ok δ ρ
  | _, .index xs i lt => xs.eval M ν ok δ ρ ⟨i.eval ν, lt ν ok⟩
  | _, .slice xs lo _ count end_eq fits => fun i =>
      let h := Nat.le_trans (Nat.le_of_eq (end_eq ν ok)) (fits ν ok)
      xs.eval M ν ok δ ρ (Pattern.sliceIndex (lo.eval ν) (count.eval ν) h i)

end Silmaril.Logic.Lem.Numeric
