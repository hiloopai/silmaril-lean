module

public import Silmaril.Logic.Lem.Library.Numbers.Words
public import Silmaril.Logic.Lem.Library.Strings.Defs
public import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! # Scoped installation of Lem number primitives -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers
open Core Elaboration

/-- A fixed interpretation. A separate catalogue can add mathematical,
noncomputable carriers without making the integer linker noncomputable. -/
structure Catalogue (D : TypeModel) where
  target : Surface.Target
  opaqueNames : List String
  operations : List (Op D)

def catalogue (p : Profile) (base : TypeModel) : Catalogue (types base) :=
  ⟨p.target, FixedTypes.heads.map TypeCtor.name,
    Strings.operations (FixedTypes.extend base) p ++
    integral p (FixedTypes.extend base) ++ extra p (FixedTypes.extend base) ++ words p base⟩

variable {D : TypeModel}

def Catalogue.lookup (C : Catalogue D) (k : Key) : Option (Op D) :=
  C.operations.find? fun e => e.key == k

/-- Only catalogue members occur in the unnamed basis. -/
inductive Symbol (C : Catalogue D) : Scheme → Type where
  | op (e : Op D) (h : e ∈ C.operations) : Symbol C e.scheme

def Catalogue.fragment (C : Catalogue D) : Fragment := ⟨Symbol C⟩

private theorem unique_op {C : Catalogue D} {e f : Op D}
    (a : e ∈ C.operations) (b : f ∈ C.operations) (key : e.key = f.key)
    (one : (C.operations.filter (fun o => decide (o.key = e.key))).length = 1) : e = f := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp one
  have hit {y : Op D} (m : y ∈ C.operations) (h : y.key = e.key) : y = x :=
    List.mem_singleton.mp (hx ▸ List.mem_filter.mpr ⟨m, decide_eq_true h⟩)
  exact (hit a rfl).trans (hit b key.symm).symm

/-- Compare keys only when that key occurs once in this catalogue.
Values can contain functions or noncomputable real operations. -/
def Symbol.same? {C : Catalogue D} :
    {s t : Scheme} → (x : Symbol C s) → (y : Symbol C t) → Option (PLift (HEq x y))
  | _, _, .op e a, .op f b =>
    if h : e.key = f.key ∧ (C.operations.filter (fun o => decide (o.key = e.key))).length = 1 then
      some ⟨by cases unique_op a b h.1 h.2; rfl⟩
    else none

def Catalogue.symbolEq (C : Catalogue D) : C.fragment.SymbolEq := fun _ x y =>
  (Symbol.same? x y).map fun h => ⟨eq_of_heq h.down⟩

def Catalogue.model (C : Catalogue D) : @Model D C.fragment
  | _, .op e _, δ => e.run δ

def Catalogue.observations (C : Catalogue D) : Observe C.model
  | _, .op e _ => e.known.observation

def Op.body {C : Catalogue D} (e : Op D) (h : e ∈ C.operations) : Body C.fragment e.scheme :=
  (Ref.mk e.scheme (.op e h : Symbol C _) Ty.param).term e.ty.subst_id

theorem Op.eval {C : Catalogue D} (e : Op D) (h : e ∈ C.operations) (δ : TyEnv 0) :
    letI := D
    (e.body h).value C.model δ = e.run δ :=
  letI := D
  eq_of_heq ((Ref.mk (F := C.fragment) e.scheme (.op e h) Ty.param).eval_term e.ty.subst_id C.model δ _)

def Op.Realized (e : Op D) (v : Frame) : Prop :=
  ∃ (hd : v.types = D) (c : v.frag.Const e.scheme),
    v.lookup e.key = some ⟨e.scheme, c⟩ ∧ ∀ δ, v.runtimeAt hd _ c δ = e.run δ

theorem Op.realize {C : Catalogue D} {w : World} {hd : w.types = D}
    (i : @Pattern.Includes D _ _ (w.runtimeAt hd) C.model) (e : Op D) (h : e ∈ C.operations) :
    e.Realized (w.extend e.key e.scheme ((e.body h).map i.hom)).frame := by
  cases hd; let _ := w.types
  refine ⟨rfl, Sum.inr Single.fresh, ite_eq_left rfl, fun δ => ?_⟩
  exact (i.eval δ (e.body h) _).trans (e.eval h δ)

inductive Specifies (C : Catalogue D) (s : Scope) (e : Op D) : Surface.DeclNode → Prop
  | intro {x ty sig} : C.lookup (s.key x.val) = some e → s.key x.val = e.key →
      s.available e.name = true → SpecifiesIn s.visible ty sig → sig.scheme = e.scheme →
      Specifies C s e (.spec x none ty)

inductive Declaration (C : Catalogue D) (w : Frame) (s : Scope) :
    Surface.DeclNode → Publication → Frame → Prop where
  | symbol {e node v} : Specifies C s e node → w.lookup e.key = none →
      e.Realized v → Declaration C w s node e.publication v
  | opaqueType {x} : s.path = ["Num"] → x.val ∈ C.opaqueNames →
      Declaration C w s (.types [⟨x, [], none, .opaque⟩]) {types := [Scalar.head s.path x.val]} w
  | imports {ts} : (C.target == .hol) = true → s.path = ["Num_extra"] → selected C.target ts = true →
      Declaration C w s (.backendModules .openImport ts ["ASCIInumbersTheory"]) Adapter.importSite w

namespace Catalogue
variable (C : Catalogue D)

def rules : Rules where
  target := C.target
  basis T := {Basis.observed C.model C.observations T with
    symbolEq := (Basis.onWith C.model C.symbolEq T).symbolEq}
  declaration w s d p v := Declaration C w s d.val p v

/-- The general directives adapter retains target representations. Text
inside a replacement is never used to authorize a value. -/
def proposal (s : Scope) (d : Surface.DeclNode) : Option Publication := do
  match d with
  | .spec x .. => return (← C.lookup (s.key x.val)).publication
  | .types [⟨x, [], none, .opaque⟩] =>
    guard (s.path == ["Num"] && C.opaqueNames.contains x.val)
    return {types := [Scalar.head s.path x.val]}
  | .backendModules .openImport ts ["ASCIInumbersTheory"] =>
    guard (C.target == .hol && s.path == ["Num_extra"] && selected C.target ts)
    return Adapter.importSite
  | _ => none

def install {r : Rules} (inc : C.rules.Included r)
    (w : World) (hr : w.rules = some r) (hd : w.types = D)
    (i : @Pattern.Includes D _ _ (w.runtimeAt hd) C.model)
    (s : Scope) (d : Surface.Decl) (p : Publication) : Check (Installation w s d p) :=
  match d with
  | ⟨span, .spec x none ty⟩ =>
    (signatureIn s.visible (1 + (span.stop.offset - span.start.offset)) ty).bind fun ⟨sig, hs⟩ =>
    match found : C.lookup (s.key x.val) with
    | none => reject span "unknown number operation"
    | some e =>
      letI := Adapter.sameScheme
      if ok : s.key x.val = e.key ∧ sig.scheme = e.scheme ∧ s.available e.name = true ∧ p = e.publication then
        match fresh : w.lookup e.key with
        | some _ => reject span "duplicate number operation"
        | none =>
          let mem := List.mem_of_find?_eq_some found
          let u := (e.body mem).map i.hom
          let v := w.extend e.key e.scheme u
          have law : Declaration C w.frame s (.spec x none ty) p v.frame :=
            ok.2.2.2.symm ▸ .symbol (.intro found ok.1 ok.2.2.1 hs ok.2.1) fresh (e.realize i mem)
          .ok ⟨v, .add w e.key e.scheme u fresh, r, hr, inc.2.2.1 _ _ _ _ _ law⟩
      else reject span "incorrect numeric specification"
  | ⟨span, .types [⟨x, [], none, .opaque⟩]⟩ =>
    if ok : s.path = ["Num"] ∧ x.val ∈ C.opaqueNames ∧ p = {types := [Scalar.head s.path x.val]} then
      .ok ⟨w, .id w, r, hr, inc.2.2.1 _ _ _ _ _ (ok.2.2.symm ▸ .opaqueType ok.1 ok.2.1)⟩
    else reject span "incorrect numeric type"
  | ⟨span, .backendModules .openImport ts ["ASCIInumbersTheory"]⟩ =>
    if ok : (C.target == .hol) = true ∧ s.path = ["Num_extra"] ∧ selected C.target ts = true ∧
        p = Adapter.importSite then
      if (s.exports.symbols.sources.lookup (s.key "backend imports")).isSome then
        reject span "duplicate number theory import"
      else .ok ⟨w, .id w, r, hr, inc.2.2.1 _ _ _ _ _ (ok.2.2.2.symm ▸ .imports ok.1 ok.2.1 ok.2.2.1)⟩
    else reject span "incorrect number theory import"
  | d => reject d.span "expected a monomorphic number specification"

def adapter : Elaboration.Adapter C.rules D := fun _ c => {
  plan _ s d := (C.proposal s d.val).map Except.ok
  install w hr hd s d p _ :=
    if C.proposal s d.val == some p then
      let i := includeThrough (w.includes hr hd) (includeThrough c.primitives (Basis.onSelf C.model))
      some (C.install c.rules w hr hd i s d p)
    else none }

end Catalogue

abbrev rules (p : Profile) (base : TypeModel) := (catalogue p base).rules

def adapter (p : Profile) (base : TypeModel) : Elaboration.Adapter (rules p base) (types base) :=
  (catalogue p base).adapter

def adapterAt (p : Profile) (h : Realizes D) : Elaboration.Adapter (rules p D) D :=
  cast (congrArg (Elaboration.Adapter (rules p D)) h.eq_types) (adapter p D)

/-- Apply any closed Core observation to the actual installed symbol. -/
def Op.observe {v : Frame} {e : Op D} (c : v.frag.Const e.scheme)
    (test : Term v.frag Fin.elim0 (.arr e.ty .bool)) : ClosedBool v.frag :=
  .app test ((Ref.mk e.scheme c Ty.param).term e.ty.subst_id)

end Silmaril.Logic.Lem.Library.Numbers
