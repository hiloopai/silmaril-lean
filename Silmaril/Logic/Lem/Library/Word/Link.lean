module

public import Silmaril.Logic.Lem.Library.Word.Source

/-! # Conservative installation in the ordinary Lem linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word
open Core Elaboration

variable (b : Backend) (P : Profile) (D : TypeModel)

def Symbol.Realized (e : Symbol) (f : Frame) : Prop :=
  ∃ (hd : f.types = P.types D) (c : f.frag.Const e.scheme),
    f.lookup e.key = some ⟨e.scheme, c⟩ ∧ ∀ δ, f.runtimeAt hd _ c δ = e.meaning b P D δ

/-- Metadata and opaque types never extend the runtime. -/
inductive Declaration (w : Frame) (s : Scope) (d : Surface.Decl) : Publication → Frame → Prop where
  | symbol {e v} : Origin b.target s e d.val → w.lookup e.key = none →
      e.Realized b P D v → Declaration w s d e.publication v
  | inactive {o sig} : b.target = .hol → Origin .isabelle s (.compat32 o) d.val →
      sig.scheme = (Symbol.compat32 o).scheme →
      Declaration w s d (Unavailable.specPub (Symbol.compat32 o).name none sig) w
  | site {p check} : site? b.target P s d.val = some (p, check) → p.values = [] →
      (∀ e ∈ check, (w.lookup e.key).map Sigma.fst = some e.scheme) → Declaration w s d p w

/-- Compare operation identities even when the supplied scheme was reindexed. -/
def Primitive.same? : {a c : Scheme} → (x : Primitive a) → (y : Primitive c) → Option (PLift (HEq x y))
  | _, _, .symbol x, .symbol y => if eq : x = y then some ⟨by cases eq; rfl⟩ else none

def symbolEq : fragment.SymbolEq := fun _ x y =>
  (Primitive.same? x y).map fun e => ⟨eq_of_heq e.down⟩

theorem symbolEq_iff (s : Scheme) (x y : Primitive s) : (symbolEq s x y).isSome ↔ x = y := by
  constructor
  · exact fun h => ((symbolEq s x y).get h).down
  · rintro rfl; cases x; simp [symbolEq, Primitive.same?]

def rules : Rules where
  target := b.target
  basis := Basis.onWith (model b P D) symbolEq
  declaration := Declaration b P D

variable {b P D}

private theorem runtime_extend (w : World) {T : TypeModel} (h : w.types = T)
    (k : Key) (s : Scheme) (u : Body w.frag s) :
    (w.extend k s u).runtimeAt h = @Definitions.extend T _ _ (define u) (w.runtimeAt h) := by
  cases h; rfl

theorem Symbol.realize {w : World} {hd : w.types = P.types D}
    (i : @Pattern.Includes (P.types D) _ _ (w.runtimeAt hd) (model b P D)) (e : Symbol) :
    letI := P.types D
    e.Realized b P D (w.extend e.key e.scheme (e.body.map i.hom)).frame := by
  let _ := P.types D
  refine ⟨hd, Sum.inr Single.fresh, ite_eq_left rfl, fun δ => ?_⟩
  exact (congrFun (congrFun (congrFun (runtime_extend w hd e.key _ _) _) _) δ).trans
    ((i.eval δ e.body _).trans (e.eval b P D δ))

/-- Put the carrier equality in the refinement on each symbol. Casting
the entire inclusion would hide its homomorphism from kernel reduction. -/
def inputs {T r} (kept : P.types D = T) (c : Component (rules b P D) r T)
    {w : World} (hr : w.rules = some r) (hd : w.types = T) :
    @Pattern.Includes (P.types D) _ _ (w.runtimeAt (hd.trans kept.symm)) (model b P D) :=
  letI := T
  let hom : Hom fragment w.frag := fun sc x => (c.includes hr hd).hom sc ⟨x, kept⟩
  @Pattern.Includes.mk (P.types D) _ _ _ _ hom (by
    subst T
    exact (includeThrough (c.includes hr hd) (Basis.onSelf (model b P D))).agrees)

def installOn {T r} (kept : P.types D = T) (c : Component (rules b P D) r T) (w : World)
    (hr : w.rules = some r) (hd : w.types = T) (s : Scope) (d : Surface.Decl)
    (p : Publication) : Check (Installation w s d p) :=
  letI := P.types D
  if p.unavailable.any (fun (x, _, _) => inactiveKey b.target (s.key x)) then do
    let some (_, _, sig) := p.unavailable | reject d.span "expected a type-only specification"
    let .ok ⟨.compat32 o, src⟩ := checkSpec .isabelle s d | reject d.span "expected a compatibility operation"
    let e := Symbol.compat32 o
    letI := Adapter.sameScheme
    unless w.vacant e.key do reject d.span "occupied compatibility key"
    if ok : (b.target == .hol) = true ∧ sig.scheme = e.scheme ∧ p = Unavailable.specPub e.name none sig then
      have law : Declaration b P D w.frame s d p w.frame :=
        ok.2.2.symm ▸ .inactive (by cases b <;> first | rfl | cases ok.1) src ok.2.1
      return ⟨w, .id w, r, hr, c.rules.2.2.1 _ _ _ _ _ law⟩
    else reject d.span "incorrect unavailable compatibility signature"
  else if (d.val matches .spec ..) && p.unavailable.isNone then
    (checkSpec b.target s d).bind fun ⟨e, origin⟩ =>
    if pub : p = e.publication then
      match fresh : w.lookup e.key with
      | some _ => reject d.span "duplicate word external"
      | none =>
        let i := inputs kept c hr hd
        let u := e.body.map i.hom
        let v := w.extend e.key e.scheme u
        have law : Declaration b P D w.frame s d p v.frame :=
          pub.symm ▸ .symbol origin fresh (e.realize i)
        .ok ⟨v, .add w e.key e.scheme u fresh, r, hr, c.rules.2.2.1 _ _ _ _ _ law⟩
    else reject d.span "wrong word publication"
  else
    match found : site? b.target P s d.val with
    | some (q, check) =>
      if p.unavailable.any (fun (x, _, _) => !w.vacant (s.key x)) then
        reject d.span "conflicting unavailable word specification"
      else if p.metadata.any (fun k => (s.exports.symbols.sources.lookup (s.key k)).isSome) then
        reject d.span "duplicate word metadata"
      else if ok : p = q ∧ p.values = [] ∧
          ∀ e ∈ check, (w.lookup e.key).map Sigma.fst = some e.scheme then
        have law : Declaration b P D w.frame s d p w.frame :=
          .site (ok.1.symm ▸ found) ok.2.1 ok.2.2
        .ok ⟨w, .id _, r, hr, c.rules.2.2.1 _ _ _ _ _ law⟩
      else reject d.span "unexpected word site or scheme"
    | none => reject d.span "unrecognized word metadata"

def install {r} (c : Component (rules b P D) r (P.types D)) (w : World)
    (hr : w.rules = some r) (hd : w.types = P.types D) (s : Scope) (d : Surface.Decl)
    (p : Publication) : Check (Installation w s d p) :=
  installOn rfl c w hr hd s d p

def adapterOn {T} (b : Backend) (kept : P.types D = T) :
    Elaboration.Adapter (rules b P D) T := fun _ c => {
  plan := fun t => Word.plan t P
  install := fun w hr hd s d p _ =>
    if proposal b.target P s d == some p then some (installOn kept c w hr hd s d p) else none
}

def adapter (b : Backend) (P : Profile) (D : TypeModel) :
    Elaboration.Adapter (rules b P D) (P.types D) :=
  adapterOn b rfl

theorem adapterOn_eq {T} (kept : P.types D = T) :
    adapterOn b kept = cast (congrArg (Elaboration.Adapter (rules b P D)) kept) (adapter b P D) := by
  cases kept; rfl

end Silmaril.Logic.Lem.Library.Word
