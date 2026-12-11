module

public import Silmaril.Logic.Lem.Directives.Linker.Plan
public import Silmaril.Logic.Lem.Directives.Linker.Defs
public import Silmaril.Logic.Lem.Library.Adapter.Source

/-! # The HOL ordering representation in Basic_classes.lem

An optional interpretation by the existing nominal datatype. The three
tokens name existing nullary constructors. No external theory is assumed.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.OrderingTokens
open Core Elaboration

def head : TypeCtor := ⟨["Basic_classes"], "ordering", 0, 0⟩
def key : Key := head.modulePath ++ [head.name]
/-- Use the constructor scheme's size anchor and parameter vector so
an installed replacement specializes under a nominal binder. -/
abbrev sig : Signature := ⟨[], .named head Datatype.Adapter.anchor Ty.param⟩

def name : Ordering → String
  | .lt => "LT"
  | .eq => "EQ"
  | .gt => "GT"

def token : Ordering → String
  | .lt => "LESS"
  | .eq => "EQUAL"
  | .gt => "GREATER"

def constructorKey (o : Ordering) : Key := head.modulePath ++ [name o]

/-- Exact nullary variant, including order. Ignore positions and whitespace. -/
def schema : Surface.DeclNode → Bool
  | .types [⟨x, [], _, .variant cs⟩] =>
    x.val == head.name && cs.map (fun (y, args) => (y.val, args.length)) ==
      [("LT", 0), ("EQ", 0), ("GT", 0)]
  | _ => false

/-- Check the declaration and all three references in the enclosing namespace.
A visible value with the same spelling cannot serve as a constructor. -/
def Declared (ns : Namespace) : Prop :=
  ns.typeAt [head.name] = some head ∧ (annotations ns key).any schema ∧
    ∀ o ∈ [Ordering.lt, .eq, .gt], ns.constructorAt [name o] = some (constructorKey o)

instance (ns : Namespace) : Decidable (Declared ns) := by unfold Declared; infer_instance

inductive TypeSite (t : Surface.Target) (s : Scope) : Surface.DeclNode → Prop where
  | mk {p l} : (t == .hol) → Declared s.visible → s.visible.typeAt (components p) = some head →
      TypeIn s.visible [] (appliedSource p []) sig.result →
      TypeSite t s (.directive (.typeRep .hol p [] ⟨l, .backend "ordering" []⟩))

inductive ValueSite (t : Surface.Target) (s : Scope) : Surface.DeclNode → Ordering → Prop where
  | mk {p l o} : (t == .hol) → Declared s.visible →
      Address s.visible .function p (constructorKey o) →
      s.visible.constructorAt (components p) = some (constructorKey o) →
      locked t s.visible p (constructorKey o) = false →
      ValueSite t s (.directive (.termRep .hol .function p [] (.replacement ⟨l, .backend (token o)⟩))) o

variable {F : Fragment}

def ref (c : F.Const sig.scheme) : Ref F 0 := ⟨sig.scheme, c, Ty.param⟩

theorem ref_type (c : F.Const sig.scheme) : (ref c).type = sig.result := rfl

def body (c : F.Const sig.scheme) : Body F sig.scheme := (ref c).term (ref_type c)

/-- The entire interpretation is a reference to the specified constructor.
Its value is fixed even if the subject of a directive is changed. -/
inductive Meaning (t : Surface.Target) (w : Frame) (ns : Namespace) :
    (ps ls : List String) → (Γ : Ctx ps.length ls.length) → Surface.ExprNode →
    (a : Ty ps.length) → Term w.frag Γ a → Prop where
  | ctor (o : Ordering) (c : w.frag.Const sig.scheme) : (t == .hol) → Declared ns →
      w.lookup (constructorKey o) = some ⟨sig.scheme, c⟩ →
      Meaning t w ns [] [] Fin.elim0 (.backend (token o)) sig.result (body c)

def rules (t : Surface.Target) : Rules where
  target := t
  expression := Meaning t
  declaration w s d p v := TypeSite t s d.val ∧ p = annotateKey key ∧ v = w
  declarationStep w s d p v cs := Installs t w s d p v cs ∧
    ∃ (o : Ordering) (c : w.frag.Const sig.scheme), ValueSite t s d.val o ∧
      w.lookup (constructorKey o) = some ⟨sig.scheme, c⟩ ∧ p = annotateKey (constructorKey o) ∧ v = w

theorem accounts {t node} (mark : isTemplate t node) : Accounts t (rules t) node :=
  ⟨fun h => by cases h.1; contradiction, fun h => h.1⟩

theorem body_value {D : TypeModel} (M : @Model D F) (c : F.Const sig.scheme) :
    @Term.value _ D F _ M (body c) = M sig.scheme c := by
  funext δ
  have h := (ref c).eval_term (ref_type c) M δ (Γ := Fin.elim0) (ρ := fun i : Fin 0 => i.elim0)
  exact eq_of_heq (h.trans (congr_arg_heq (M sig.scheme c) (funext fun i => i.elim0)))

inductive Offer (t : Surface.Target) (s : Scope) : Surface.DeclNode → Key → Type where
  | ty {node} : TypeSite t s node → Offer t s node key
  | val {node} (o : Ordering) (l : Surface.Span) : ValueSite t s node o →
      Plans t s node (.template (constructorKey o) none 0 ⟨l, .backend (token o)⟩) →
      Offer t s node (constructorKey o)

def recognize (text : String) : Option {o // text = token o} :=
  if h : text = token .lt then some ⟨.lt, h⟩
  else if h : text = token .eq then some ⟨.eq, h⟩
  else if h : text = token .gt then some ⟨.gt, h⟩
  else none

def propose (t : Surface.Target) (s : Scope) :
    (node : Surface.DeclNode) → Option (Check (Σ k, Offer t s node k))
  | .directive (.typeRep .hol p [] ⟨l, .backend text []⟩) => do
    if h : text = "ordering" then
      return do
        let ⟨a, ha⟩ ← lowerTypeIn s.visible [] (4 * l.stop.offset + 1) ⟨l, appliedSource p []⟩
        if ok : (t == .hol) ∧ Declared s.visible ∧ s.visible.typeAt (components p) = some head ∧ a = (sig.result : Ty 0) then
          return ⟨key, .ty (h.symm ▸ .mk ok.1 ok.2.1 ok.2.2.1 (ok.2.2.2 ▸ ha))⟩
        else reject l "HOL ordering requires Basic_classes.ordering = LT | EQ | GT"
    else none
  | .directive (.termRep .hol .function p [] (.replacement ⟨l, .backend text⟩)) => do
    let ⟨o, h⟩ ← recognize text
    return do
      let k := constructorKey o
      let ⟨j, addr⟩ ← address s.visible .function p
      if ok : (t == .hol) ∧ Declared s.visible ∧ j = k ∧ s.visible.constructorAt (components p) = some k then
        if free : locked t s.visible p k = false then
          have atKey : Address s.visible .function p k := ok.2.2.1 ▸ addr
          let site := ValueSite.mk (l := l) ok.1 ok.2.1 atKey ok.2.2.2 free
          let plan := TemplateAt.replacement (xs := []) (e := ⟨l, .backend (token o)⟩) ok.1 atKey List.nodup_nil free
          return ⟨k, h.symm ▸ .val o l site (.template plan)⟩
        else reject l "duplicate ordering representation"
      else reject l s!"HOL {text} requires the Basic_classes.{name o} constructor"
  | _ => none

variable {w : World} {t : Surface.Target} {s : Scope} {d : Surface.Decl} {D : TypeModel} {r : Rules}

def symbol (w : World) (o : Ordering) :
    Option {c : w.frag.Const sig.scheme // w.lookup (constructorKey o) = some ⟨sig.scheme, c⟩} :=
  letI := Library.Adapter.sameScheme
  match h : w.lookup (constructorKey o) with
  | some ⟨a, c⟩ =>
    if eq : a = sig.scheme then some ⟨eq ▸ c, by cases eq; rfl⟩ else none
  | none => none

def install (i : Component (rules t) r D) (hr : w.rules = some r) :
    {k : Key} → Offer t s d.val k → Check (CheckedInstallation w s d (annotateKey k))
  | _, .ty site => .ok ⟨w, .id w, r, hr, .inl (i.rules.2.2.1 _ _ _ _ _ ⟨site, rfl, rfl⟩)⟩
  | _, .val o l site plan => do
    let some ⟨c, hc⟩ := symbol w o | reject l "missing or mistyped ordering constructor"
    have justified : (t == .hol) ∧ Declared s.visible := by
      generalize d.val = node at site
      cases site with | mk h g _ _ _ => exact ⟨h, g⟩
    let b := body c
    let rhs : Surface.Expr := ⟨l, .backend (token o)⟩
    let child := premise w.frame s sig rhs b
    have ok : Meaning t w.frame s.visible [] [] Fin.elim0 rhs.val sig.result b :=
      Meaning.ctor (w := w.frame) o c justified.1 justified.2 hc
    let checked : Checked w s.visible [] [] Fin.elim0 rhs.val sig.result :=
      Checked.adapt b hr (i.rules.2.1 w.frame s.visible [] [] Fin.elim0 rhs.val sig.result b ok)
    have lower : DeclPremise.Lowered (w := w) child := by
      have h := checked.lowers
      change Lowers w s.visible [] [] Fin.elim0 rhs.val sig.result (b.map (Hom.id _)).erase at h
      rw [Term.map_id] at h; exact h
    let den : Denotes w.frame w.frame (constructorKey o) sig b := ⟨rfl, c, hc, (body_value w.runtime c).symm⟩
    let saved : SavedBody w.runtime w.lookup (constructorKey o) :=
      ⟨sig.scheme, c, hc, b, congrFun (body_value w.runtime c).symm⟩
    have job : (rules t).declarationStep w.frame s d (annotateKey (constructorKey o)) w.frame [child] :=
      ⟨Installs.replace (w := w.frame) (sig := sig) b plan (Nat.zero_le _) den, o, c, site, hc, rfl, rfl⟩
    return Installation.step (.replace w _ saved) hr [child] (i.declarationStep _ _ _ _ _ _ job)
      (by intro z hz; cases List.mem_singleton.mp hz; exact lower)

/-- Compose before the generic directive adapter. Quotations outside
these four declaration sites are deliberately left to other components. -/
def adapter (t : Surface.Target) (D : TypeModel) : Adapter (rules t) D := fun _ i => {
  plan t s d := (propose t s d.val).map (·.map fun p => annotateKey p.1)
  installStep _ hr _ s d p _ :=
    (propose t s d.val).map fun result => result.bind fun ⟨k, offer⟩ =>
      if eq : annotateKey k = p then (install i hr offer).map fun x => eq ▸ x
      else reject d.span "incorrect ordering publication" }

end Silmaril.Logic.Lem.Directives.Linker.OrderingTokens
