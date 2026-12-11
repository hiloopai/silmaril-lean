module

public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Use

/-! # Hidden arguments from lexical binders and the two installed instance tables -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified
open Elaboration (World Key Namespace Check reject)
open Core (Term Ref TyEnv Model TypeModel Val Ctx)
variable {w : World} {notes : List Note} {ns : Namespace} {p : Surface.Path} {n k d : Nat}
  {cs : List (Constraint k)} {Γ : Ctx n d}

abbrev Bound (d : Nat) := Key → Nat → Fin d → Prop

inductive Argument (w : World) (notes : List Note) (Γ : Ctx n d) (bound : Bound d)
    (path : Key) (width : Nat) (a : Core.Ty n) where
  | localVar (j : Fin d) : bound path width j → Γ j = a → Argument w notes Γ bound path width a
  | factory (key : Key) (sc : Core.Ty 0) (sym : w.frag.Const ⟨0, sc⟩) :
      (factories notes).lookup (path, width) = some key → w.lookup key = some ⟨⟨0, sc⟩, sym⟩ →
      sc.subst Fin.elim0 = a → Argument w notes Γ bound path width a

namespace Argument
variable {bound : Bound d} {path : Key} {width : Nat} {a : Core.Ty n} {D : TypeModel}

def term : Argument w notes Γ bound path width a → Term w.frag Γ a
  | .localVar j _ h => h ▸ .var j
  | .factory _ sc sym _ _ h => (Ref.mk ⟨0, sc⟩ sym Fin.elim0).term h

def value (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ) :
    Argument w notes Γ bound path width a → Val δ a
  | .localVar j _ h => h ▸ ρ j
  | .factory _ sc sym _ _ h => h ▸ (Ref.mk ⟨0, sc⟩ sym Fin.elim0).eval M δ

theorem eval (a' : Argument w notes Γ bound path width a) (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ) :
    a'.term.eval M δ ρ = a'.value M δ ρ := by
  cases a' with
  | localVar _ _ h => cases h; rfl
  | factory _ sc sym _ _ h => exact Call.value_cast M δ ρ ⟨⟨0, sc⟩, sym, Fin.elim0⟩ h

end Argument

/-- The ordinary and type-qualified numeric logs come from the same
preceding world. Reuse its class inventory and installed factory keys. -/
structure Catalog (w : World) (ns : Namespace) where
  ctx : Classes.Adapter.Context
  table : Adapter.Constrained.Table
  known : ∃ site : Adapter.Constrained.Site w, ctx = (site.inventory ns).context ∧ table = site.table
  entries : List (Classes.Entry w.frag)
  installed : Classes.Adapter.Installed w ctx.factories entries

def Catalog.scope (c : Catalog w ns) : Adapter.Constrained.Scope w :=
  ⟨ns, c.ctx, c.table, c.entries, c.installed⟩

def catalog (w : World) (ns : Namespace) (atSite : Option (Adapter.Constrained.Site w))
    (sp : Surface.Span) : Check (Catalog w ns) := do
  let some site := atSite | reject sp "no ordinary class component"
  let ⟨b, _, hc, ht⟩ ← site.read ns sp
  return ⟨b.ctx, b.table, ⟨site, hc, ht⟩, b.entries, b.installed⟩

structure Pick (w : World) (ns : Namespace) (bs : Classes.Bindings Γ) (g : Classes.Goal n) where
  source : Catalog w ns
  dict : Adapter.Constrained.Dictionary source.entries bs g

section
variable {s : Source.Signature} {m : Nat}
variable (τ : Fin s.params.types.length → Ty m k) (σ : Fin s.params.sizes.length → Core.NumExpr k)
  (ν : Assignment k)

theorem length_layout (c : Header) (i : Fin s.params.sizes.length) :
    ((c.need (s := s) i).dict.subst τ σ).erase ν =
      (Classes.Dictionary.type (c.atWidth ((σ i).eval ν))).subst Fin.elim0 := by
  simp only [Header.need, Need.dict, Ty.erase_subst, Core.Ty.subst_comp, Core.NumExpr.eval, erase_dictionary]
  congr 1
  funext j; exact j.elim0

theorem type_layout (r : Classes.Requirement s.params.types.length) :
    ((Need.ordinary (s := s) r).dict.subst τ σ).erase ν = r.cls.dict ((τ r.param).erase ν) := by
  rw [Need.dict, Ty.erase_subst, Ty.erase_rigid, Classes.Goal.dict, Classes.Class.subst_dict]
  rfl

end

namespace Use
variable (u : Use w notes ns p n cs) (ν : Assignment k) (ok : Satisfies cs ν)
  {bound : Bound d} {bs : Classes.Bindings Γ} {D : TypeModel}

def goal (r : Classes.Requirement u.sig.plain.params.types.length) :=
  r.at fun j => (u.types j).erase ν

def layoutAt (a : Need u.sig.plain) := (a.dict.subst u.types u.sizes).erase ν

theorem ordinary_layout (r : Classes.Requirement u.sig.plain.params.types.length) :
    (u.goal ν r).dict = u.layoutAt ν (.ordinary r) :=
  (type_layout u.types u.sizes ν r).symm

def Input (Γ : Ctx n d) (bound : Bound d) (bs : Classes.Bindings Γ) : Need u.sig.plain → Type
  | .length path i a => Argument w notes Γ bound path ((u.sizes i).eval ν) ((a.subst u.types u.sizes).erase ν)
  | .ordinary r => Pick w ns bs (u.goal ν r)

abbrev Args (Γ : Ctx n d) (bound : Bound d) (bs : Classes.Bindings Γ) :=
  ∀ i, u.Input ν Γ bound bs (u.need i)

def inputTerm : (a : Need u.sig.plain) → u.Input ν Γ bound bs a → Term w.frag Γ (u.layoutAt ν a)
  | .length .., x => x.term
  | .ordinary r, x => u.ordinary_layout ν r ▸ x.dict.val

def inputValue (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ) :
    (a : Need u.sig.plain) → u.Input ν Γ bound bs a → Val δ (u.layoutAt ν a)
  | .length .., x => x.value M δ ρ
  | .ordinary r, x => u.ordinary_layout ν r ▸ x.dict.value M δ ρ

private theorem cast_eval {a b : Core.Ty n} (eq : a = b) (t : Term w.frag Γ a) (M : @Model D w.frag)
    (δ : TyEnv n) (ρ : Core.Env δ Γ) : (eq ▸ t : Term w.frag Γ b).eval M δ ρ = (eq ▸ t.eval M δ ρ : Val δ b) := by
  cases eq; rfl

theorem input_eval (a : Need u.sig.plain) (x : u.Input ν Γ bound bs a)
    (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ) :
    (u.inputTerm ν a x).eval M δ ρ = u.inputValue ν M δ ρ a x := by
  cases a with
  | length => exact Argument.eval x M δ ρ
  | ordinary r => simp only [inputTerm, inputValue, cast_eval, Adapter.Constrained.Dictionary.eval]

def term (xs : u.Args ν Γ bound bs) := u.apply ν ok fun i => u.inputTerm ν _ (xs i)

def meaning (xs : u.Args ν Γ bound bs) (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ) :=
  u.value ν ok M δ fun i => u.inputValue ν M δ ρ _ (xs i)

theorem correct (xs : u.Args ν Γ bound bs) (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ) :
    (u.term ν ok xs).eval M δ ρ = u.meaning ν ok xs M δ ρ :=
  (u.eval ν ok M δ _ ρ).trans (congrArg _ (funext fun i => u.input_eval ν _ (xs i) M δ ρ))

/-- A constant width may use the newest factory. Prove constancy and
agreement of its whole layout before extending the result to any size. -/
def factory (path : Key) (i : Fin u.sig.plain.params.sizes.length) (dict : u.sig.plain.params.Ty)
    (sample : Assignment k) (ctx : Context n k d) (lengths : Assignment k → Bound d) :
    Check (∀ ν, Satisfies cs ν →
      Argument w notes (ctx ν) (lengths ν) path ((u.sizes i).eval ν) ((dict.subst u.types u.sizes).erase ν)) :=
  let width := u.sizes i
  let domain := dict.subst u.types u.sizes
  let sp := p.root.span
  let v := width.eval sample
  if stable : Solver.proves cs (.eq width (.lit v)) then
    match h : (factories notes).lookup (path, v) with
    | none => reject sp s!"no numeric class instance at width {v}"
    | some key =>
      match hf : w.lookup key with
      | some ⟨⟨0, sc⟩, sym⟩ =>
        if same : Solver.compatible cs (Ty.ofCore Fin.elim0 sc) domain then
          .ok fun ν ok =>
            have hv : width.eval ν = v := Solver.sound stable ν ok
            have hd := (Ty.erase_ofCore sc Fin.elim0 ν).symm.trans (Solver.compatible_sound same ν ok)
            .factory key sc sym (by rw [hv]; exact h) hf (by
              rw [show (fun j => (Fin.elim0 j : Ty n k).erase ν) = Fin.elim0 from funext fun j => j.elim0] at hd
              exact hd)
        else reject sp "length class factory layout mismatch"
      | _ => reject sp "missing monomorphic length class factory"
  else reject sp "missing dictionary for a varying class index"

end Use

structure Closed (w : World) (notes : List Note) (ns : Namespace) (p : Surface.Path) (Γ : Ctx n d) where
  head : Use w notes ns p n ([] : List (Constraint 0))
  args : head.Args Fin.elim0 Γ (fun _ _ _ => False) (fun _ => none)

def closedInput (atSite : Option (Adapter.Constrained.Site w))
    (u : Use w notes ns p n ([] : List (Constraint 0))) (Γ : Ctx n d) :
    (a : Need u.sig.plain) → Check (u.Input Fin.elim0 Γ (fun _ _ _ => False) (fun _ => none) a)
  | .length path j a => do
    let x ← u.factory path j a Fin.elim0 (fun _ => Γ) (fun _ _ _ _ => False)
    return x Fin.elim0 (by simp [Satisfies])
  | .ordinary r => do
    let sp := p.root.span
    let c ← catalog w ns atSite sp
    let g := u.goal Fin.elim0 r
    unless Classes.Grouping.clear g.arg do reject sp "ambiguous grouping at type-class use"
    match h : Classes.resolve c.entries 512 g with
    | .missing => reject sp "no type class instance for numeric family"
    | .exhausted => reject sp "class search exhausted for numeric family"
    | .found tree =>
      let bs : Classes.Bindings Γ := fun _ => none
      if ready : ∀ r ∈ tree.requirements, (bs r).isSome then
        return ⟨c, tree, Classes.resolve_selected h, ready⟩
      else reject sp "missing type dictionary for numeric family"

def closed (w : World) (notes : List Note) (ns : Namespace) (p : Surface.Path) (Γ : Ctx n d)
    (ex : Source.Expected (Ty n 0)) (atSite : Option (Adapter.Constrained.Site w) := none) :
    Check (Closed w notes ns p Γ) := do
  let u ← select w notes ns p [] ex
  let ds ← Elaboration.gather fun i => closedInput atSite u Γ (u.need i)
  return ⟨u, ds⟩

variable (u : Closed w notes ns p Γ)
def Closed.type := u.head.result.erase Fin.elim0
def Closed.term : Term w.frag Γ u.type := u.head.term Fin.elim0 (by simp [Satisfies]) u.args
def Closed.value {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ) : Val δ u.type :=
  u.head.meaning Fin.elim0 (by simp [Satisfies]) u.args M δ ρ

end Silmaril.Logic.Lem.Numeric.Class.Qualified
