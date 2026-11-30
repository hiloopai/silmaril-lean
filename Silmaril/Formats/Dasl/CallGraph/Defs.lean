module

public import Batteries.Data.List.Basic
public import Silmaril.Formats.Dasl.Encode.Thms
public import Silmaril.Formats.Dasl.Wire.Canonical.Defs

/-! The inline `silmaril/call-graph/v1` object. The checked decoder validates the schema,
ordering and references. Semantic coverage is a separate judgment. -/

@[expose] public section

namespace Silmaril.Formats.Dasl.CallGraph

structure Provenance where
  artifactSha256 : String
  modelId : String
  scopeId : String
  deriving DecidableEq, Repr

structure Node where
  id : String
  label : String
  deriving DecidableEq, Repr

inductive Kind where
  | call | tail | «import» | unknown
  deriving DecidableEq, Repr

inductive TargetMode where
  | finite | open
  deriving DecidableEq, Repr

structure Site where
  caller : String
  id : String
  kind : Kind
  mode : TargetMode
  targets : List String
  deriving DecidableEq, Repr

structure Graph where
  provenance : Provenance
  nodes : List Node
  sites : List Site
  deriving DecidableEq, Repr

def Site.key (site : Site) : String × String := (site.caller, site.id)

def keyLT (left right : String × String) : Prop :=
  left.1 < right.1 ∨ (left.1 = right.1 ∧ left.2 < right.2)

instance : DecidableRel keyLT := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∧ _))

def Provenance.validDigest (p : Provenance) : Prop :=
  p.artifactSha256.length = 64 ∧ p.artifactSha256.toList.all
    (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) = true

instance (p : Provenance) : Decidable p.validDigest :=
  inferInstanceAs (Decidable (_ ∧ _))

def Graph.nodeIds (g : Graph) : List String := g.nodes.map Node.id

def Site.WF (site : Site) (nodeIds : List String) : Prop :=
  site.caller ∈ nodeIds ∧ site.targets.IsChain (· < ·) ∧
    ∀ target ∈ site.targets, target ∈ nodeIds

instance (site : Site) (nodeIds : List String) : Decidable (site.WF nodeIds) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Graph.WF (g : Graph) : Prop :=
  g.provenance.validDigest ∧ g.nodeIds.IsChain (· < ·) ∧
    (g.sites.map Site.key).IsChain keyLT ∧ ∀ site ∈ g.sites, site.WF g.nodeIds

instance (g : Graph) : Decidable g.WF := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

abbrev CheckedGraph := {g : Graph // g.WF}

def Graph.check (g : Graph) : Bool := decide g.WF

def Graph.checked? (g : Graph) : Option CheckedGraph :=
  if h : g.WF then some ⟨g, h⟩ else none

def version : String := "silmaril/call-graph/v1"

namespace Shape

variable {Ref Name : Type}

def provenance : Encode.TotalCodec Provenance (Tree Ref Name) where
  encode p := Encode.list.encode [.string p.artifactSha256, .string p.modelId, .string p.scopeId]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string digest, .string model, .string scope] => some ⟨digest, model, scope⟩
    | _ => none
  recovers _ := rfl

def node : Encode.TotalCodec Node (Tree Ref Name) where
  encode n := Encode.list.encode [.string n.id, .string n.label]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string id, .string label] => some ⟨id, label⟩
    | _ => none
  recovers _ := rfl

def kind : Encode.TotalCodec Kind (Tree Ref Name) where
  encode
    | .call => .string "call"
    | .tail => .string "tail"
    | .import => .string "import"
    | .unknown => .string "unknown"
  decode?
    | .string "call" => some .call
    | .string "tail" => some .tail
    | .string "import" => some .import
    | .string "unknown" => some .unknown
    | _ => none
  recovers k := by cases k <;> rfl

def mode : Encode.TotalCodec TargetMode (Tree Ref Name) where
  encode
    | .finite => .string "finite"
    | .open => .string "open"
  decode?
    | .string "finite" => some .finite
    | .string "open" => some .open
    | _ => none
  recovers m := by cases m <;> rfl

def site : Encode.TotalCodec Site (Tree Ref Name) where
  encode s := Encode.list.encode
    [.string s.caller, .string s.id, kind.encode s.kind, mode.encode s.mode,
      (Encode.listOf Encode.text).encode s.targets]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string caller, .string id, kindTag, modeTag, targets] =>
      return ⟨caller, id, ← kind.decode? kindTag, ← mode.decode? modeTag,
        ← (Encode.listOf Encode.text).decode? targets⟩
    | _ => none
  recovers := by
    rintro ⟨caller, id, k, m, targets⟩
    simp [Encode.TotalCodec.recovers]

def graph : Encode.TotalCodec Graph (Tree Ref Name) where
  encode g := Encode.list.encode [.string version, Encode.list.encode
    [provenance.encode g.provenance, (Encode.listOf node).encode g.nodes,
      (Encode.listOf site).encode g.sites]]
  decode? tree := do
    let [.string tag, body] ← Encode.list.decode? tree | none
    if tag ≠ version then none else
      match ← Encode.list.decode? body with
      | [p, nodes, sites] =>
        return ⟨← provenance.decode? p, ← (Encode.listOf node).decode? nodes,
          ← (Encode.listOf site).decode? sites⟩
      | _ => none
  recovers := by
    rintro ⟨p, nodes, sites⟩
    simp [Encode.TotalCodec.recovers]

end Shape

def toDasl {Ref Name : Type} (g : CheckedGraph) : Tree Ref Name :=
  Shape.graph.encode g.val

def fromDasl? {Ref Name : Type} (tree : Tree Ref Name) : Option CheckedGraph := do
  let g ← Shape.graph.decode? tree
  g.checked?

def wireEncode? (g : CheckedGraph) : Option ByteArray := Wire.renderBounded? (toDasl g)

def wireDecode? (bytes : ByteArray) : Option CheckedGraph := (Wire.parse? bytes).bind fromDasl?

end Silmaril.Formats.Dasl.CallGraph
