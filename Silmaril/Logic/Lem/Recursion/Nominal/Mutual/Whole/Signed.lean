module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Linked
public import Silmaril.Logic.Lem.Reconstruction.Whole.Defs

/-! # A complete signed nominal match in its original function scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Signed
open Core Elaboration Reconstruction.Expression

variable {a : Family} {i : a.Id} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}
    (m : Member a i s bs) {I : TypeModel}

abbrev Param (a : Family) := a.Id ⊕ Fin a.pre.length

def parameters (a : Family) : List (Param a) := List.ofFn .inl ++ List.ofFn .inr

def type : Param a → Ty 0 := Sum.elim (fun k => (a.scheme k).body) a.pre.get

def names : List String :=
  (parameters a).map (Sum.elim a.fn (fun j => (m.form.extra (j.cast m.size)).name.val))

def input (j : Fin (names m).length) := (parameters a).get (j.cast (List.length_map ..))

abbrev locals := m.form.input.name.val :: names m
abbrev ctx : Ctx 0 (locals m).length := Ctx.push (fun j => type (input m j)) (a.self i)

def value (δ : TyEnv 0) (f : a.Table (I := I) δ) (vs : a.Args (I := I) δ) : (b : Param a) → Val δ (type b)
  | .inl k => Curried.curry δ a.pre.get _ fun ys x => f k x ys
  | .inr j => vs j

def env (δ : TyEnv 0) (f : a.Table (I := I) δ) (x : Val δ (a.self i)) (vs : a.Args (I := I) δ) :
    Env δ (ctx m) := Env.push (fun j => value δ f vs (input m j)) x

def atParam (δ : TyEnv 0) (ρ : @Env _ _ I δ (ctx m)) (b : Param a) : Val δ (type b) :=
  have mem : b ∈ parameters a := by cases b <;> simp [parameters]
  let j : Fin (names m).length := ⟨(parameters a).idxOf b, by simpa [names] using List.idxOf_lt_length_of_mem mem⟩
  have same : input m j = b := List.getElem_idxOf _
  cast (congrArg (fun z => Val δ (type z)) same) (ρ j.succ)

def functions (δ : TyEnv 0) (ρ : @Env _ _ I δ (ctx m)) : a.Table (I := I) δ :=
  fun k x vs => Curried.uncurry δ a.pre.get _ (atParam m δ ρ (.inl k)) vs x

def arguments (δ : TyEnv 0) (ρ : @Env _ _ I δ (ctx m)) : a.Args (I := I) δ :=
  fun j => atParam m δ ρ (.inr j)

def arm (c : a.G.Tag i) : Reconstruction.Expression.Site [] :=
  ⟨Written.locals (m.env c), Written.ctx (m.env c), (m.form.rows.get (c.cast m.count)).2.val, a.out i⟩

def children (e : Surface.Expr) : Fin ((a.G.body i).count + 1) → Reconstruction.Expression.Site [] :=
  Fin.cons ⟨locals m, ctx m, e.val, a.self i⟩ (arm m)

/-- Only this member's own constructor matrix. Member supplies the
constructor keys, linear patterns and bindings in declaration order. -/
inductive Form (m : Member a i s bs) : Reconstruction.Expression.Site [] →
    {n : Nat} → (Fin n → Reconstruction.Expression.Site []) → Type 1 where
  | cases (e : Surface.Expr) : Traversal.localName e = some m.form.input.name.val →
      Form m ⟨locals m, ctx m, .cases (some e) m.form.rows, a.out i⟩ (children m e)

def context (X : Forms []) : Reconstruction.Whole.Context :=
  ⟨[], locals m, ctx m, a.out i, Forms.sum (Form m) X⟩

/-- Decompose the value of the scrutinee in the nominal carrier, then
evaluate the corresponding arm on the original constructor fields. -/
def meaning (h : a.G.Realizes I) (δ : TyEnv 0) : Handler (Form m) (@Site.Value [] I δ)
  | _, _, _, .cases _ _, cs => fun ρ =>
    let x := cs 0 ρ
    let fields := h.out Fin.elim0 δ i x
    cs fields.1.succ (Written.env (m.env fields.1) δ (functions m δ ρ) x fields.2 (arguments m δ ρ))

variable {F : Fragment} {get : Lookup F} {X : Forms []}

abbrev Arms := (c : a.G.Tag i) → Tree get s.visible [] X
  (arm m c).locals (arm m c).ctx (arm m c).node (arm m c).type

abbrev Input (e : Surface.ExprNode) :=
  Tree get s.visible [] (Forms.sum (Form m) X) (locals m) (ctx m) e (a.self i)

/-- A path to parameter zero through exactly the grouping nodes Lem
allows on the scrutinee. There is no semantic premise. -/
inductive Reads (m : Member a i s bs) {get : Lookup F} {X : Forms []} :
    {e : Surface.ExprNode} → Input m (get := get) (X := X) e → Prop where
  | var {p : Surface.Path} (bare : p.rest = []) (hit : (locals m).finIdxOf? p.root.val = some 0) :
      Reads m (.var (i := 0) bare hit)
  | paren {e : Surface.Expr} {z : Input m (get := get) (X := X) e.val} : Reads m z → Reads m (.paren z)
  | block {e : Surface.Expr} {z : Input m (get := get) (X := X) e.val} : Reads m z → Reads m (.block z)

theorem Reads.eval {e : Surface.ExprNode} {z : Input m (get := get) (X := X) e} (hit : Reads m z)
    (M : @Model I F) (δ : TyEnv 0) (H : Handler (Forms.sum (Form m) X) (Site.Value δ))
    (ρ : Env δ (ctx m)) : z.denote (ps := []) M δ H ρ = ρ 0 := by
  induction hit with
  | var => rfl
  | paren _ ih | block _ ih => exact ih

def assemble (e : Surface.Expr) (var : Traversal.localName e = some m.form.input.name.val)
    (z : Input m (get := get) (X := X) e.val) (ts : Arms m (get := get) (X := X)) :
    Tree get s.visible [] (Forms.sum (Form m) X) (locals m) (ctx m) (.cases (some e) m.form.rows) (a.out i) :=
  .form (qs := children m e) (.inl (.cases e var))
    (Fin.cons z (fun c => (ts c).mapForms Forms.right))

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Signed
