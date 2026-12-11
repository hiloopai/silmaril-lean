module

public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Defs
public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Thms
public import Silmaril.Logic.Lem.Library.Adapter.Source

/-! # An opt-in declaration rule for the two pinned unfoldr branches -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Unfoldr
open Core Elaboration Structural
open Recursion.Spine

def publication : Publication := {values := ["unfoldr"]}

def variableIs (ns : Namespace) (x : String) : Surface.Pattern → Bool
  | ⟨_, .app p []⟩ => components p == [x] && (ns.constructorAt [x]).isNone
  | _ => false

def refers (x : String) : Surface.Expr → Bool
  | ⟨_, .ident p⟩ => components p == [x]
  | _ => false

/-- All binder occurrences, both ordered arms, the recursive generator
and the successor state are checked. No annotations or other rows. -/
def clauses (ns : Namespace) : Surface.DeclNode → Bool
  | .value (.recursive .all [⟨.function name [f, x], none, ⟨_, .cases (some ⟨_, .app gen arg⟩)
      [(⟨_, .app just [⟨_, .tuple [y, z]⟩]⟩, ⟨_, .cons b ⟨_, .app ⟨_, .app recCall next⟩ a⟩⟩),
       (⟨_, .app nothing []⟩, ⟨_, .list []⟩)]⟩⟩]) =>
    name.val == "unfoldr" && variableIs ns "f" f && variableIs ns "x" x &&
    refers "f" gen && refers "x" arg && ns.constructorAt (components just) == some ["Maybe", "Just"] &&
    variableIs ns "y" y && variableIs ns "x'" z && refers "y" b &&
    refers "unfoldr" recCall && refers "f" next && refers "x'" a &&
    ns.constructorAt (components nothing) == some ["Maybe", "Nothing"]
  | _ => false

def selected (s : Scope) : Surface.DeclNode → Bool
  | .value (.recursive _ [⟨.function x _, _, _⟩]) => s.key x.val == key
  | _ => false

def accepts (s : Scope) (d : Surface.DeclNode) : Bool :=
  letI := Library.Adapter.sameScheme
  selected s d && clauses s.visible d &&
    s.visible.values.lookup "unfoldr" == some key && s.visible.values.lookup "::" == some Cons.key &&
    decide ((s.pending.lookup "unfoldr").map Signature.scheme = some scheme)

def ConsLaw (v : Frame) :=
  ∃ c : v.frag.Const Cons.scheme, v.lookup Cons.key = some ⟨_, c⟩ ∧ ∀ δ, v.runtime _ c δ = List.cons

def checkCons (w : World) (on : w.rules.isSome) : Option (PLift (ConsLaw w.frame)) := do
  let c ← Inline.Check.resolve w Cons.key Cons.scheme.body
  let ⟨eq⟩ ← c.check w.symbolEq (Cons.body w)
  letI := w.types
  return ⟨c.sym, c.found, fun δ => (congrFun eq.symm δ).trans (Cons.value w w.runtime (w.listsLaw on) δ)⟩

/-- The declaration law imposes no equation at an inaccessible input. -/
def Realized (v : Frame) :=
  ∃ (old : List TypeCtor) (h : (Maybe.group old).Realizes v.types) (c : v.frag.Const scheme),
    v.lookup key = some ⟨_, c⟩ ∧ Law h (v.runtime _ c)

/-- A successful declaration at any site retains the guarded symbol
and its canonical name in every checked continuation. -/
theorem Realized.after {w v : World} (r : Realized w.frame) (e : Extension w v) :
    ∃ (old : List TypeCtor) (h : (Maybe.group old).Realizes w.types) (c : v.frag.Const scheme),
      v.lookup key = some ⟨_, c⟩ ∧ Law h (v.runtimeAt e.types_eq _ c) := by
  obtain ⟨old, h, c, found, law⟩ := r
  have eq : v.runtimeAt e.types_eq _ (e.hom _ c) = w.runtime _ c := congrFun (congrFun e.runtime_reduct _) c
  exact ⟨old, h, e.hom _ c, e.lookup found, eq.symm ▸ law⟩

def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d p v := (t == .hol || t == .isabelle) ∧ accepts s d.val ∧ ConsLaw w ∧
    w.lookup key = none ∧ p = publication ∧ Realized v

variable {other : Outside} (v : Supply other) {old : List TypeCtor}

def primitive (w : World) (old : List TypeCtor) (free : w.lookup key = none) : Primitives w where
  frag := single scheme
  symbolEq := Single.symbolEq _
  names k := if k = key then some ⟨_, .fresh⟩ else none
  fresh k _ hc := by by_cases e : k = key <;> simp_all
  unique k l _ hk hl := by by_cases e : k = key <;> by_cases f : l = key <;> simp_all
  reference := model v old w.types
  implementation := model v old w.types
  correct := rfl
  abstractModel := fun [D : TypeModel] => model v old D

theorem realizes (w : World) (h : (Maybe.group old).Realizes w.types) (free : w.lookup key = none) :
    Realized (w.install (primitive v w old free)).frame :=
  ⟨old, h, Sum.inr Single.fresh, by simp [World.frame, World.install, World.batch, primitive, Entry.map, Hom.right],
    supply_law h v⟩

def adapterWith (t : Surface.Target) (g : Datatype.Adapter.Prepared) :
    Adapter (rules t) g.types := fun _ inc => {
  plan _ s d := if selected s d.val then some (.ok publication) else none
  install w hr hd s d pub _ :=
    if !selected s d.val then none else some do
      let some family := findGroup g Maybe.schema | reject d.span "unfoldr requires the allocated Maybe datatype"
      let some ⟨cons⟩ := checkCons w (by simp [hr]) | reject d.span "unfoldr requires standard List.(::)"
      if ok : (t == .hol || t == .isabelle) ∧ accepts s d.val ∧ pub = publication then
        match free : w.lookup key with
        | some _ => reject d.span "duplicate List_extra.unfoldr"
        | none =>
          let h : (Maybe.group family.val).Realizes w.types := hd.symm ▸ family.property
          let e := Extension.install w (primitive v w family.val free) (by simp [hr])
          return ⟨_, e, _, hr, inc.rules.2.2.1 _ _ _ _ _
            ⟨ok.1, ok.2.1, cons, free, ok.2.2, realizes v w h free⟩⟩
      else reject d.span "unrecognized guarded List_extra.unfoldr" }

noncomputable def adapter (t : Surface.Target) (g : Datatype.Adapter.Prepared) (other : Outside) :
    Adapter (rules t) g.types := adapterWith ⟨table other, rfl⟩ t g

end Silmaril.Logic.Lem.Library.Lists.Unfoldr
