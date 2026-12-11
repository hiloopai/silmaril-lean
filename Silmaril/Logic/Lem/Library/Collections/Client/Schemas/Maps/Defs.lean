module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Equations.Thms
public import Silmaril.Logic.Lem.Library.Lists.Fold.Check
public import Silmaril.Logic.Lem.Library.Standard.Numeral.Defs
public import Silmaril.Logic.Lem.Standard.Variant.Thms

/-! # Exact interpretations and partial observations for linked Map claims -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals Directives
open Indreln.Source.Adapter (Results maybeTy)

/-- Make the two characteristic-function carriers transparent for computation
in proofs. The equality in `Input` prevents changing the model. -/
@[instance_reducible] def types (D : TypeModel) :=
  (D.bind mapHead mapMeaning).bind Sugar.Sets.head Sugar.Sets.meaning

theorem carriers (D : TypeModel) : Carriers (types D) := ⟨rfl, rfl⟩

structure Input (w : World) where
  base : TypeModel
  same : w.types = types base
  on : w.rules.isSome
  target : Surface.Target
  codec : Option (Results (types base))
  off : Supply (types base)
  has : Op → Bool
  installed : ∀ o, has o → ∃ f, (carriers base).mathematical target codec off o = some f ∧
    Realized o f w.frame
  numeral? : Option ((k : Nat) → {t : Closed w .nat // Equations.value t = k})
  sets : Codec w

variable {w : World} (i : Input w) {n d : Nat} {Γ : Ctx n d} {a : Ty n}

abbrev Input.model := w.runtimeAt i.same
abbrev Input.val (a : Ty 0) := @Val _ (types i.base) Fin.elim0 a
theorem dataAt {D : TypeModel} (h : w.types = D) (on : w.rules.isSome) :
    (w.runtimeAt h).reduct w.data = @Data.model D := by cases h; exact w.dataLaw on

theorem listsAt {D : TypeModel} (h : w.types = D) (on : w.rules.isSome) :
    (w.runtimeAt h).reduct w.lists = @Core.Lists.model D := by cases h; exact w.listsLaw on

def Input.L : @Sugar.Library (types i.base) _ i.model :=
  letI := types i.base
  ⟨⟨w.data, dataAt i.same i.on⟩, ⟨w.lists, listsAt i.same i.on⟩⟩

abbrev Input.v {a : Ty 0} (u : Closed w a) := @Term.value _ (types i.base) _ _ i.model u Fin.elim0

/-- Ordinary source definitions only. In particular, leave installed
primitives and the recursive fold intact for their separate checks. -/
def unfoldKey (t : Surface.Target) : Key → Bool
  | ["Map", name] => ["member","singleton","null","all","any","fromList","size"].contains name ||
      (name == "delete" && t == .hol)
  | ["Map_extra", "find"] | ["Basic_classes", "#inline:="] => true
  | _ => false

def rules (w : World) (t : Surface.Target) : Inline.Rules w.frag := fun s c =>
  match w.observe s c with
  | .definition key => if unfoldKey t key then Recursion.Ranked.savedRules w s c else none
  | _ => none

def expand (w : World) (t : Surface.Target) (u : Term w.frag Γ a) :=
  let f := Inline.expand (rules w t).templates (Γ := Γ) (a := a)
  Linker.beta (Linker.beta (Linker.beta (f (f u))))

abbrev Slot (o : Op) := {_s : Symbol w o // i.has o}

def slot? (o : Op) : Option (Slot i o) :=
  if h : i.has o then (symbol? w o).map (fun s => ⟨s, h⟩) else none

def ref₂ {o : Op} (s : Symbol w o) (x y : Ty n) : Ref w.frag n :=
  ⟨_, s.sym, fun j => if j.val = 0 then x else y⟩

theorem subst_map {m} (x y : Ty n) (σ : Fin n → Ty m) :
    (mapTy x y).subst σ = mapTy (x.subst σ) (y.subst σ) := by
  apply congrArg (Ty.named mapHead Fin.elim0)
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

local infixr:60 " ⇒ " => Ty.arr

def empty (s : Symbol w .mapEmpty) (x y : Ty n) : Term w.frag Γ (.bool ⇒ mapTy x y) :=
  (ref₂ s x y).term (congrArg (Ty.arr .bool) (subst_map ..))

def insert (s : Symbol w .mapInsert) (x y : Ty n) :
    Term w.frag Γ (.bool ⇒ x ⇒ y ⇒ mapTy x y ⇒ mapTy x y) :=
  (ref₂ s x y).term (congrArg (fun m => .bool ⇒ x ⇒ y ⇒ m ⇒ m) (subst_map ..))

def domain (s : Symbol w .domain) (x y : Ty n) :
    Term w.frag Γ (.bool ⇒ .bool ⇒ mapTy x y ⇒ set x) :=
  (ref₂ s x y).term (congrArg (fun m => .bool ⇒ .bool ⇒ m ⇒ set x) (subst_map ..))

def lookup (s : Symbol w .lookup) (x y : Ty n) :
    Term w.frag Γ (.bool ⇒ x ⇒ mapTy x y ⇒ maybeTy y) :=
  (ref₂ s x y).term (congrArg (fun m => .bool ⇒ x ⇒ m ⇒ maybeTy y) (subst_map ..))

def delete (s : Symbol w .delete) (x y : Ty n) :
    Term w.frag Γ (.bool ⇒ x ⇒ mapTy x y ⇒ mapTy x y) :=
  (ref₂ s x y).term (congrArg (fun m => .bool ⇒ x ⇒ m ⇒ m) (subst_map ..))

def swap (s : Symbol w .deleteSwap) (x y : Ty n) :
    Term w.frag Γ (.bool ⇒ mapTy x y ⇒ x ⇒ mapTy x y) :=
  (ref₂ s x y).term (congrArg (fun m => .bool ⇒ m ⇒ x ⇒ m) (subst_map ..))

def graph (s : Symbol w .graph) (x y : Ty n) :
    Term w.frag Γ (.bool ⇒ .bool ⇒ .bool ⇒ mapTy x y ⇒ set (.prod x y)) :=
  (ref₂ s x y).term (congrArg (fun m => .bool ⇒ .bool ⇒ .bool ⇒ m ⇒ set (.prod x y)) (subst_map ..))

def range (s : Symbol w .range) (x y : Ty n) :
    Term w.frag Γ (.bool ⇒ .bool ⇒ mapTy x y ⇒ set y) :=
  (ref₂ s x y).term (congrArg (fun m => .bool ⇒ .bool ⇒ m ⇒ set y) (subst_map ..))

def image (s : Symbol w .map) (x y : Ty n) :
    Term w.frag Γ (.bool ⇒ (y ⇒ y) ⇒ mapTy x y ⇒ mapTy x y) :=
  (ref₂ s x y).term (congrArg₂ (fun m m' => .bool ⇒ (y ⇒ y) ⇒ m ⇒ m') (subst_map ..) (subst_map ..))

def member (s : Symbol w .member) (x : Ty n) : Term w.frag Γ (.bool ⇒ x ⇒ set x ⇒ .bool) :=
  (ref₂ s x x).term rfl

def size (s : Symbol w .size) (x : Ty n) : Term w.frag Γ (.bool ⇒ set x ⇒ .nat) :=
  (ref₂ s x x).term rfl

/-- A result also carries the checked term. Every parent must reconstruct
its complete syntax from these children. -/
structure Read {a : Ty 0} {α : Type} (encode : α → i.val a) where
  term : Closed w a
  out : α
  law : i.v term = encode out

abbrev Finite (V : Type) := Finmap (fun _ : Nat => V)
abbrev Table (a : Ty 0) := Read i (a := mapTy .nat a) (Map.read (K := Nat) (V := i.val a))
abbrev Atom (a : Ty 0) := Read i (a := a) id

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
