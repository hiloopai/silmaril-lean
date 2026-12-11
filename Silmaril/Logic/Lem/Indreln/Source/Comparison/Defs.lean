module

public import Silmaril.Logic.Lem.Directives.Linker.Agreement
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Logical.Thms
public import Silmaril.Logic.Lem.Indreln.Transport.Thms

/-! # Comparing reconstructed rules with an independently typed block

The symbol comparison may decline even on equal symbols. A positive result
identifies the entire indexed syntax, including all type arguments.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Comparison

open Core
variable {F G : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}

deriving instance DecidableEq for Telescope

structure Profile where
  params : Nat
  members : Nat
  sig : Signature params members
deriving DecidableEq

abbrev profile (_ : Block F σ) : Profile := ⟨n, m, σ⟩

def reindex {i j : Profile} (h : i = j) (b : Block F i.sig) : Block F j.sig :=
  h ▸ b

variable (cmp : F.SymbolEq)

def atom? : (x y : Atom F σ Γ) → Option (PLift (x = y))
  | ⟨i, as⟩, ⟨j, bs⟩ =>
    if h : i = j then
      let args : ∀ k, Term F Γ ((σ j).types k) := h ▸ as
      let check k := Directives.Linker.sameSyntaxWith cmp (args k).erase (bs k).erase
      if ok : ∀ k, (check k).isSome then
        have e : args = bs := funext fun k => Term.erase_injective ((check k).get (ok k)).down
        some ⟨by cases h; exact congrArg (Atom.mk _) e⟩
      else none
    else none

def premise? : (x y : Premise F σ Γ) → Option (PLift (x = y))
  | .test t, .test u => do
    let ⟨h⟩ ← Directives.Linker.sameSyntaxWith cmp t.erase u.erase
    return ⟨by rw [Term.erase_injective h]⟩
  | .call a, .call b => (atom? cmp a b).map fun h => ⟨by rw [h.down]⟩
  | .both a b, .both c e => do
    let ⟨l⟩ ← premise? a c
    let ⟨r⟩ ← premise? b e
    return ⟨by rw [l, r]⟩
  | .either a b, .either c e => do
    let ⟨l⟩ ← premise? a c
    let ⟨r⟩ ← premise? b e
    return ⟨by rw [l, r]⟩
  | _, _ => none

def rule? : (x y : Rule F σ) → Option (PLift (x = y))
  | ⟨name, ls, p, a⟩, ⟨label, locals, q, b⟩ => do
    if e : name = label then
      if h : ls = locals then
        let ⟨hp⟩ ← premise? cmp (h ▸ p) q
        let ⟨ha⟩ ← atom? cmp (h ▸ a) b
        return ⟨by cases h; cases hp; cases ha; cases e; rfl⟩
      else none
    else none

def rules? : (xs ys : List (Rule F σ)) → Option (PLift (xs = ys))
  | [], [] => some ⟨rfl⟩
  | x :: xs, y :: ys => do
    let ⟨h⟩ ← rule? cmp x y
    let ⟨t⟩ ← rules? xs ys
    return ⟨by rw [h, t]⟩
  | _, _ => none

def block? (x y : Block F σ) : Option (PLift (x = y)) := do
  if h : ∀ i, x.names i = y.names i then
    let ⟨rs⟩ ← rules? cmp x.rules y.rules
    return ⟨by cases x; cases y; cases funext h; cases rs; rfl⟩
  else none

open Elaboration (World Scope Publication)

variable {t : Surface.Target} {w : World} {s : Scope} {dcl : Surface.Decl} {pub : Publication}

/-- The reference uses its own symbol identities. The checked equality
says which exact batch the job compiler recovered *before* installation. -/
structure Reconstructed (t : Surface.Target) (w : World) (s : Scope) (dcl : Surface.Decl)
    (pub : Publication) (f : Hom F w.frag) (B : Block F σ) where
  batch : Adapter.Batch t w s dcl pub
  checked : Adapter.checkBatch t w s dcl pub = .ok batch
  header : profile batch.group.linked.block = profile B
  block_eq : reindex header batch.group.linked.block = B.map f

def reconstruct? (t : Surface.Target) (w : World) (s : Scope) (dcl : Surface.Decl)
    (pub : Publication) (f : Hom F w.frag) (B : Block F σ) :
    Option (Reconstructed t w s dcl pub f B) :=
  match checked : Adapter.checkBatch t w s dcl pub with
  | .error _ => none
  | .ok b =>
    if h : profile b.group.linked.block = profile B then
      (block? w.symbolEq (reindex h b.group.linked.block) (B.map f)).map
        fun e => ⟨b, checked, h, e.down⟩
    else none

/-- Embed the reconstructed relation constants (omitting auxiliaries). -/
def predicates {rs rules} (b : Linked (Adapter.environment s) w s rs rules) :
    Hom (declarations b.sig) (Adapter.fragment b)
  | _, .rel i => .rel i

def rename {i j : Profile} (h : i = j) : Hom (declarations j.sig) (declarations i.sig) :=
  h ▸ Hom.id (declarations i.sig)

variable {f : Hom F w.frag} {B : Block F σ} (c : Reconstructed t w s dcl pub f B)

/-- Change earlier identities and map every reference predicate into its
installation slot. No injectivity of the earlier map is required. -/
def Reconstructed.hom : Hom (F.sum (declarations σ)) (w.frag.sum (Adapter.fragment c.batch.group.linked)) :=
  fun ty => Sum.map (f ty) (((rename c.header).comp (predicates c.batch.group.linked)) ty)

/-- The actual typed block, with only its telescope indices transported. -/
def Reconstructed.block : Block w.frag σ := reindex c.header c.batch.group.linked.block

def Reconstructed.world {D : TypeModel} (Q : Adapter.Full D) (plain : ¬ generates c.batch.group.members) :
    World := w.install (Adapter.fullPackage Q c.batch.group.linked plain c.batch.advertised)

end Silmaril.Logic.Lem.Indreln.Source.Comparison
