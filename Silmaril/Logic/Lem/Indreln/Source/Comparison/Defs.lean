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

instance : DecidableEq (Telescope n)
  | ⟨d, Γ⟩, ⟨k, Δ⟩ =>
    if h : d = k then by
      subst k
      exact decidable_of_iff (Γ = Δ) (by simp)
    else isFalse fun eq => h (congrArg Telescope.arity eq)

structure Profile where
  params : Nat
  members : Nat
  sig : Signature params members

instance : DecidableEq Profile
  | ⟨n, m, x⟩, ⟨k, l, y⟩ =>
    if pn : n = k then
      if mn : m = l then by
        subst k; subst l
        exact decidable_of_iff (x = y) (by simp)
      else isFalse fun eq => mn (congrArg Profile.members eq)
    else isFalse fun eq => pn (congrArg Profile.params eq)

abbrev profile (_ : Block F σ) : Profile := ⟨n, m, σ⟩

def reindex {i j : Profile} (h : i = j) (b : Block F i.sig) : Block F j.sig :=
  h ▸ b

variable (cmp : F.SymbolEq) {τ : Signature n m} {Δ : Ctx n d} (hs : σ = τ)

-- Reduce only casts of finite indices while checking terms. The two
-- equal functions that supply their contexts need not reduce to one another.
def atomHEq? (hg : Γ = Δ) : (x : Atom F σ Γ) → (y : Atom F τ Δ) → Option (PLift (HEq x y))
  | ⟨i, as⟩, ⟨j, bs⟩ =>
    if h : i = j then
      have width : (τ j).arity = (σ i).arity := by rw [hs, h]
      let check k := Directives.Linker.sameSyntaxWith cmp (as (Fin.cast width k)).erase (bs k).erase
      if ok : ∀ k, (check k).isSome then
        some ⟨by
          cases hs; cases hg; cases h
          have eq : as = bs := funext fun k => Term.erase_injective ((check k).get (ok k)).down
          rw [eq]⟩
      else none
    else none

def premiseHEq? (hg : Γ = Δ) : (x : Premise F σ Γ) → (y : Premise F τ Δ) → Option (PLift (HEq x y))
  | .test t, .test u => do
    let ⟨h⟩ ← Directives.Linker.sameSyntaxWith cmp t.erase u.erase
    return ⟨by cases hs; cases hg; rw [Term.erase_injective h]⟩
  | .call a, .call b => (atomHEq? cmp hs hg a b).map fun h => ⟨by cases hs; cases hg; rw [eq_of_heq h.down]⟩
  | .both a b, .both c e => do
    let ⟨l⟩ ← premiseHEq? hg a c
    let ⟨r⟩ ← premiseHEq? hg b e
    return ⟨by cases hs; cases hg; rw [eq_of_heq l, eq_of_heq r]⟩
  | .either a b, .either c e => do
    let ⟨l⟩ ← premiseHEq? hg a c
    let ⟨r⟩ ← premiseHEq? hg b e
    return ⟨by cases hs; cases hg; rw [eq_of_heq l, eq_of_heq r]⟩
  | _, _ => none

def ruleHEq? : (x : Rule F σ) → (y : Rule F τ) → Option (PLift (HEq x y))
  | ⟨name, ⟨d, ls⟩, p, a⟩, ⟨label, ⟨k, locals⟩, q, b⟩ =>
    if e : name = label then
      if len : d = k then by
        cases len
        exact if h : ls = locals then do
          let ⟨hp⟩ ← premiseHEq? cmp hs h p q
          let ⟨ha⟩ ← atomHEq? cmp hs h a b
          return ⟨by cases hs; cases h; cases hp; cases ha; cases e; rfl⟩
        else none
      else none
    else none

def rulesHEq? : (xs : List (Rule F σ)) → (ys : List (Rule F τ)) → Option (PLift (HEq xs ys))
  | [], [] => some ⟨by cases hs; rfl⟩
  | x :: xs, y :: ys => do
    let ⟨h⟩ ← ruleHEq? cmp hs x y
    let ⟨t⟩ ← rulesHEq? xs ys
    return ⟨by cases hs; rw [eq_of_heq h, eq_of_heq t]⟩
  | _, _ => none

def blockHEq? (x : Block F σ) (y : Block F τ) : Option (PLift (HEq x y)) := do
  if h : ∀ i, x.names i = y.names i then
    let ⟨rs⟩ ← rulesHEq? cmp hs x.rules y.rules
    return ⟨by cases hs; cases x; cases y; cases funext h; cases rs; rfl⟩
  else none

def atom? (x y : Atom F σ Γ) : Option (PLift (x = y)) :=
  (atomHEq? cmp rfl rfl x y).map fun h => ⟨eq_of_heq h.down⟩

def premise? (x y : Premise F σ Γ) : Option (PLift (x = y)) :=
  (premiseHEq? cmp rfl rfl x y).map fun h => ⟨eq_of_heq h.down⟩

def rule? (x y : Rule F σ) : Option (PLift (x = y)) :=
  (ruleHEq? cmp rfl x y).map fun h => ⟨eq_of_heq h.down⟩

def rules? (xs ys : List (Rule F σ)) : Option (PLift (xs = ys)) :=
  (rulesHEq? cmp rfl xs ys).map fun h => ⟨eq_of_heq h.down⟩

def block? (x y : Block F σ) : Option (PLift (x = y)) :=
  (blockHEq? cmp rfl x y).map fun h => ⟨eq_of_heq h.down⟩

/-- Align the two counts. Transport by the equality of entire signatures
only in the resulting proof, after comparing the complete rule bodies. -/
def indexed? {i j : Profile} (e : i = j) (x : Block F i.sig) (y : Block F j.sig) :
    Option (PLift (reindex e x = y)) := by
  obtain ⟨n, m, s⟩ := i
  obtain ⟨k, l, t⟩ := j
  have pn : n = k := congrArg Profile.params e
  have mn : m = l := congrArg Profile.members e
  cases pn; cases mn
  have st : s = t := eq_of_heq (Profile.mk.inj e).2.2
  exact (blockHEq? cmp st x y).map fun z => ⟨by cases st; exact eq_of_heq z.down⟩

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
      (indexed? w.symbolEq h b.group.linked.block (B.map f)).map
        fun e => ⟨b, checked, h, e.down⟩
    else none

/-- Embed the reconstructed relation constants (omitting auxiliaries). -/
def predicates {rs rules} (b : Linked (Adapter.environment s) w s rs rules) :
    Hom (declarations b.sig) (Adapter.fragment b)
  | _, .rel i => .rel i

def rename {i j : Profile} (h : i = j) : Hom (declarations j.sig) (declarations i.sig) :=
  fun _ x => match x with
  | .rel k =>
    let l := Fin.cast (congrArg Profile.members h.symm) k
    have sc : (⟨i.params, predicateTypes i.sig l⟩ : Scheme) = ⟨j.params, predicateTypes j.sig k⟩ := by
      cases h; rfl
    sc ▸ (Symbol.rel (σ := i.sig) l)

theorem rename_eq {i j : Profile} (h : i = j) :
    rename h = (h ▸ Hom.id (declarations i.sig)) := by
  cases h; funext ty x; cases x; rfl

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
