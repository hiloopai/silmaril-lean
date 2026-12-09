module

public import Silmaril.Machine.RegisterLayout.Thms

/-!
# Register declarations with varying identifiers and type codes

The identifier type of a context consists of its declared cells. A total lookup gives
each such identifier exactly one code. For a sparse finite declaration table, use
`ofLayout` with the subtype of declared names. Aliases that overlap a cell belong
in views of that cell (see `RegisterLayout.view`).
-/

@[expose] public section

namespace Silmaril.Machine.TypedRegister

/-- A register declaration, independently of any interpretation of its type. -/
structure Descriptor (Id Code : Type*) where
  name : Id
  code : Code

/-- The graph of this lookup is the set of declarations in the context. -/
structure Context (Id Code : Type*) where
  code : Id → Code

variable {I J K A B C : Type*}

/-- The unique descriptor for a declared name. -/
def Context.descriptor (Γ : Context I A) (i : I) : Descriptor I A :=
  ⟨i, Γ.code i⟩

/-- Each cell holds a value of the type assigned by the context. -/
abbrev Context.State (Γ : Context I A) (V : A → Type*) := (i : I) → V (Γ.code i)

/-- Rename identifiers and translate type codes consistently. This may identify cells. -/
structure Map (Γ : Context I A) (Δ : Context J B) where
  idMap : I → J
  codeMap : A → B
  typed : ∀ i, Δ.code (idMap i) = codeMap (Γ.code i)

namespace Map

variable {Γ : Context I A} {Δ : Context J B} {Θ : Context K C}

protected def id (Γ : Context I A) : Map Γ Γ := ⟨id, id, fun _ => rfl⟩

/-- Apply `f` first, then `g`. -/
def comp (f : Map Γ Δ) (g : Map Δ Θ) : Map Γ Θ :=
  ⟨g.idMap ∘ f.idMap, g.codeMap ∘ f.codeMap,
    fun i => (g.typed _).trans (congrArg g.codeMap (f.typed i))⟩

def descriptor (f : Map Γ Δ) (d : Descriptor I A) : Descriptor J B :=
  ⟨f.idMap d.name, f.codeMap d.code⟩

/-- Embedding of storage cells. No injectivity of the translation on type codes is needed. -/
def IsEmbedding (f : Map Γ Δ) : Prop := Function.Injective f.idMap

/-- Read target cells as source cells with the reindexed value family. To observe a
different source representation `U`, supply conversions `V (f.codeMap a) → U a`
separately. No inverse or conversion is implicit here. -/
def project (f : Map Γ Δ) {V : B → Type*} (s : Δ.State V) : Γ.State (V ∘ f.codeMap) :=
  fun i => cast (congrArg V (f.typed i)) (s (f.idMap i))

end Map

/-- Select cells by name, retaining their type codes. -/
def Context.select (Γ : Context I A) (P : I → Prop) : Context {i // P i} A :=
  ⟨fun i => Γ.code i.val⟩

def Context.inclusion (Γ : Context I A) (P : I → Prop) : Map (Γ.select P) Γ :=
  ⟨Subtype.val, id, fun _ => rfl⟩

def Context.widen (Γ : Context I A) {P Q : I → Prop} (h : ∀ i, P i → Q i) :
    Map (Γ.select P) (Γ.select Q) :=
  ⟨fun i => ⟨i.val, h i.val i.property⟩, id, fun _ => rfl⟩

/-- Reuse the existing finite layout's declared names, kinds and dependent state. -/
def ofLayout [DecidableEq I] (m : Finmap (fun _ : I => A)) : Context (RegisterLayout.Reg m) A :=
  ⟨RegisterLayout.kind m⟩

def ofRename [DecidableEq I] {m n : Finmap (fun _ : I => A)}
    (f : RegisterLayout.Rename m n) : Map (ofLayout m) (ofLayout n) :=
  ⟨f.toFun, id, f.kind_eq⟩

end Silmaril.Machine.TypedRegister
