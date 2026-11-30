module

public import Init.Data.List.Find
public import Mathlib.Basic.Rel
public import Mathlib.CategoryTheory.Functor.Basic
public import Silmaril.Semantics.Function.Defs
public import Silmaril.Semantics.Operational.Policy.Defs

/-! Signature-indexed syntax, finite interfaces, and the evidence required to lift a
syntactic translation to finite observations. -/

@[expose] public section

namespace Silmaril.Semantics.ModuleTranslation

open CategoryTheory

universe u v w x y z

/-- A syntax at each signature in a fixed vocabulary. The signature type may come from an IR. -/
structure BodyFamily (Sig : Type u) where
  body : Sig → Type v

namespace BodyFamily

instance {Sig : Type u} : CoeFun (BodyFamily.{u,v} Sig) (fun _ => Sig → Type v) :=
  ⟨BodyFamily.body⟩

variable {Sig : Type u}

instance : Category (BodyFamily.{u,v} Sig) where
  Hom B C := ∀ s, SetRel (B s) (C s)
  id _ := fun _ => SetRel.id
  comp r q := fun s => (r s).comp (q s)
  id_comp r := funext fun s => SetRel.id_comp (r s)
  comp_id r := funext fun s => SetRel.comp_id (r s)
  assoc r q p := funext fun s => SetRel.comp_assoc (r s) (q s) (p s)

instance {B C : BodyFamily.{u,v} Sig} : CompleteLattice (B ⟶ C) :=
  inferInstanceAs (CompleteLattice (∀ s, SetRel (B s) (C s)))

/-- Renaming or weakening of syntax supplied by the client, at unchanged signatures. -/
def graph {B C : BodyFamily.{u,v} Sig} (f : ∀ s, B s → C s) : B ⟶ C :=
  fun s => (f s).graph

/-- Compatibility of a translation with source and target renaming or weakening.
Each translated pair remains related after both body maps. -/
def Respects {B C B' C' : BodyFamily.{u,v} Sig}
    (r : B ⟶ C) (r' : B' ⟶ C') (f : ∀ s, B s → B' s) (g : ∀ s, C s → C' s) : Prop :=
  r ≫ graph g ≤ graph f ≫ r'

/-- Restrict a body family and its relations along the underlying map of signatures. -/
def reindex {Sig' : Type w} (f : Sig → Sig') :
    BodyFamily.{w,v} Sig' ⥤ BodyFamily.{u,v} Sig where
  obj B := ⟨fun s => B (f s)⟩
  map r := fun s => r (f s)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Keep the alternatives distinct at each signature. -/
def tagged (B C : BodyFamily.{u,v} Sig) : BodyFamily.{u,v} Sig :=
  ⟨fun s => B s ⊕ C s⟩

def inl (B C : BodyFamily.{u,v} Sig) : B ⟶ tagged B C :=
  graph fun _ => Sum.inl

def inr (B C : BodyFamily.{u,v} Sig) : C ⟶ tagged B C :=
  graph fun _ => Sum.inr

def desc {B C D : BodyFamily.{u,v} Sig} (r : B ⟶ D) (q : C ⟶ D) : tagged B C ⟶ D :=
  fun s => {pair | Sum.elim (fun b => (b, pair.2) ∈ r s) (fun c => (c, pair.2) ∈ q s) pair.1}

def taggedMap {B C B' C' : BodyFamily.{u,v} Sig} (r : B ⟶ B') (q : C ⟶ C') :
    tagged B C ⟶ tagged B' C' :=
  desc (r ≫ inl B' C') (q ≫ inr B' C')

end BodyFamily

/-- The named function metadata carried at a definition or import. -/
structure Declaration (Sig : Type u) (ABI Contract : Type w) where
  symbol : String
  signature : Sig
  abi : ABI
  contract : Contract
  deriving DecidableEq

/-- A fixed interface includes the entire declaration inventory, including private
definitions. Type and state names have separate namespaces in this profile. -/
structure Interface (Ty : Type x) (Sig : Type u) (ABI Contract : Type w) where
  types : List (String × Ty)
  state : List (String × Ty)
  imports : List (Declaration Sig ABI Contract)
  definitions : List (Declaration Sig ABI Contract)

namespace Interface

variable {Ty : Type x} {Sig : Type u} {ABI Contract : Type w}

def WellFormed (I : Interface Ty Sig ABI Contract) : Prop :=
  (I.types.map Prod.fst).Nodup ∧ (I.state.map Prod.fst).Nodup ∧
  ((I.imports ++ I.definitions).map Declaration.symbol).Nodup

instance (I : Interface Ty Sig ABI Contract) : Decidable I.WellFormed := by
  unfold WellFormed
  infer_instance

abbrev Def (I : Interface Ty Sig ABI Contract) := Fin I.definitions.length
abbrev Import (I : Interface Ty Sig ABI Contract) := Fin I.imports.length
abbrev Node (I : Interface Ty Sig ABI Contract) := I.Def ⊕ I.Import

def signature (I : Interface Ty Sig ABI Contract) (f : I.Def) : Sig :=
  I.definitions[f].signature

def findDef? (I : Interface Ty Sig ABI Contract) (symbol : String) : Option I.Def :=
  I.definitions.findFinIdx? (fun d => d.symbol == symbol)

end Interface

variable {Ty : Type x} {Sig : Type u} {ABI Contract : Type w}
variable {I J : Interface Ty Sig ABI Contract}

/-- The index selects the declaration, hence its symbol and the only signature admitted
for its body. Well-formed interfaces give each name at most one declaration. -/
structure Module (I : Interface Ty Sig ABI Contract) (B : BodyFamily.{u,v} Sig) where
  body : ∀ f : I.Def, B (I.signature f)

/-- Look up a definition by name, retaining its slot and signature. -/
def Module.findBody? {B : BodyFamily.{u,v} Sig} (m : Module I B) (symbol : String) :
    Option ((f : I.Def) × B (I.signature f)) :=
  (I.findDef? symbol).map fun f => ⟨f, m.body f⟩

/-- Pointwise syntactic translation of a whole module at one fixed interface. -/
def Module.rel {B C : BodyFamily.{u,v} Sig} (r : B ⟶ C) (I : Interface Ty Sig ABI Contract) :
    SetRel (Module I B) (Module I C) :=
  {pair | ∀ f, (pair.1.body f, pair.2.body f) ∈ r (I.signature f)}

/-- The finite profile checks a proposed selection of target rows. Omitting a
source row is permitted when it falls outside the checked reachability set. -/
structure Alignment (I J : Interface Ty Sig ABI Contract) where
  rename : String ↪ String
  definition : I.Def → Option J.Def
  imported : I.Import → Option J.Import
  refines : Contract → Contract → Prop

/-- The refinement arguments are in required, provided order. A contract model
must justify this test for its call admissions and guarantees. -/
def Alignment.compatible (a : Alignment I J) (source target : Declaration Sig ABI Contract) : Prop :=
  a.rename source.symbol = target.symbol ∧ source.abi = target.abi ∧
  a.refines source.contract target.contract

/-- At a reached definition, check the selected name, signature, ABI, contract,
and the two bodies. At a reached import, check the selected declaration. -/
def Alignment.CheckAt {B C : BodyFamily.{u,v} Sig} (a : Alignment I J) (r : B ⟶ C)
    (source : Module I B) (target : Module J C) : I.Node → Prop
  | .inl f => (a.definition f).elim False fun g =>
      a.compatible I.definitions[f] J.definitions[g] ∧
      ∃ h : I.signature f = J.signature g,
        (cast (congrArg (fun s => B s) h) (source.body f), target.body g) ∈ r (J.signature g)
  | .inr i => (a.imported i).elim False fun j =>
      a.compatible I.imports[i] J.imports[j] ∧ I.imports[i].signature = J.imports[j].signature

/-- Reflect a single proposed row match when the caller supplies decidable contract
and body tests. Graph coverage and semantic proof rules are independent inputs. -/
def Alignment.decideCheckAt {B C : BodyFamily.{u,v} Sig} [DecidableEq Sig] [DecidableEq ABI]
    (a : Alignment I J) (r : B ⟶ C) (source : Module I B) (target : Module J C)
    (contractDec : ∀ x y, Decidable (a.refines x y))
    (bodyDec : ∀ s (b : B s) (c : C s), Decidable ((b, c) ∈ r s))
    (n : I.Node) : Decidable (a.CheckAt r source target n) := by
  let decideSelected {A : Type} (p : A → Prop) (test : ∀ a, Decidable (p a)) :
      (selected : Option A) → Decidable (selected.elim False p)
    | none => isFalse id
    | some a => test a
  have compatibility (s t : Declaration Sig ABI Contract) : Decidable (a.compatible s t) := by
    unfold Alignment.compatible
    haveI := contractDec s.contract t.contract
    infer_instance
  cases n with
  | inl f =>
      let bodyOK (g : J.Def) (h : I.signature f = J.signature g) :=
        (cast (congrArg (fun s => B s) h) (source.body f), target.body g) ∈ r (J.signature g)
      let rowOK (g : J.Def) := a.compatible I.definitions[f] J.definitions[g] ∧ ∃ h, bodyOK g h
      change Decidable ((a.definition f).elim False rowOK)
      refine decideSelected rowOK (fun g => ?_) (a.definition f)
      haveI := compatibility I.definitions[f] J.definitions[g]
      haveI : Decidable (∃ h, bodyOK g h) :=
        if h : I.signature f = J.signature g then
          letI : Decidable (bodyOK g h) := bodyDec _ _ _
          decidable_of_iff (bodyOK g h) ⟨fun ok => ⟨h, ok⟩, fun ⟨_, ok⟩ => ok⟩
        else isFalse (fun ⟨eq, _⟩ => h eq)
      unfold rowOK
      infer_instance
  | inr i =>
      let rowOK (j : J.Import) :=
        a.compatible I.imports[i] J.imports[j] ∧ I.imports[i].signature = J.imports[j].signature
      change Decidable ((a.imported i).elim False rowOK)
      refine decideSelected rowOK (fun j => ?_) (a.imported i)
      haveI := compatibility I.imports[i] J.imports[j]
      unfold rowOK
      infer_instance

/-- Reachability is exact for the supplied graph. Execution coverage of that graph is
a separate obligation. This profile holds type and state declarations fixed. -/
structure Alignment.Checked {B C : BodyFamily.{u,v} Sig} (a : Alignment I J) (r : B ⟶ C)
    (source : Module I B) (target : Module J C) (g : Graph.RelGraph I.Node)
    (root : I.Def) (seen : Set I.Node) : Prop where
  sourceWellFormed : I.WellFormed
  targetWellFormed : J.WellFormed
  types : I.types = J.types
  state : I.state = J.state
  reach : Function.ReachCertificate g (.inl root) seen
  rows : ∀ n ∈ seen, a.CheckAt r source target n

/-- A linker supplies a relation for each possible witness, for example a resolution
and collective placement. Its source and result may have different interfaces. -/
abbrev LinkSpec (Witness Left Right Result : Type*) := Witness → SetRel (Left × Right) Result

/-- Forgetting the resolution and placement retains existence of an admissible witness. -/
def LinkSpec.rel {W A B C : Type*} (spec : LinkSpec W A B C) : SetRel (A × B) C :=
  {pair | ∃ witness, (pair.1, pair.2) ∈ spec witness}

open Operational

/-- The semantic adapter supplies a state interpretation, coverage by the chosen graph,
and local proof rules at every related state whose active row passes its syntactic checks.
The observation model is shared. Import observations, if used, are interpreted here. -/
structure Execution {B C : BodyFamily.{u,v} Sig} {S : Type y} {T : Type z} {Obs : Type*}
    (a : Alignment I J) (r : B ⟶ C) (source : Module I B) (target : Module J C)
    (src : HasOpSem (Module I B) S Obs) (dst : HasOpSem (Module J C) T Obs)
    (g : Graph.RelGraph I.Node) (root : I.Def) where
  active : S → I.Node
  related : S → T → Prop
  entry : ∀ ⦃s⦄, src.initial source s → active s = .inl root ∧
    ∃ t, dst.initial target t ∧ related s t
  covers : ∀ ⦃s s'⦄, src.semantics.step s s' → Relation.ReflTransGen g.edge (active s) (active s')
  step : ∀ ⦃s t s'⦄, a.CheckAt r source target (active s) →
    related s t → src.semantics.step s s' →
    ∃ t', dst.semantics.toOpSem.Reach t t' ∧ related s' t'
  observe : ∀ ⦃s t o⦄, a.CheckAt r source target (active s) →
    related s t → src.semantics.observe s o → dst.semantics.toOpSem.May t o
  ub : ∀ ⦃s t⦄, a.CheckAt r source target (active s) →
    related s t → src.semantics.ub s → dst.semantics.UBReachable t

end Silmaril.Semantics.ModuleTranslation
