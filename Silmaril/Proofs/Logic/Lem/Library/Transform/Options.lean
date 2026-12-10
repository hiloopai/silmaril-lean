module

public import Silmaril.Logic.Lem.Library.Transform.Options.Defs
import all Silmaril.Logic.Lem.Library.Transform.Options.Defs

/-! # The two checks of a polymorphic Transform binding

The fresh declaration generalizes the identifier, then checks it again
against that scheme. Read the actual pre-installation world and scope.
The two singleton substitutions are propositionally equal.
-/

namespace Silmaril.Logic.Lem.Library.Transform.Options.Proofs
open Core Shallow Elaboration
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)
set_option maxRecDepth 40000

private structure Site where
  w : World
  ns : Namespace
  path : Surface.Path

private def walk {w v : World} {jobs} : Code w jobs v → List Site
  | .install (w := W) (s := s) (d := d) _ _ rest =>
    match d.val with
    | .value (.transform .all b) =>
      match b.body.val with
      | .ident p => ⟨W, s.visible, p⟩ :: walk rest
      | _ => walk rest
    | _ => walk rest
  | .done _ => []
  | .defn _ _ _ _ rest => walk rest
  | .claim _ rest => walk rest

private def sites {target reg w fs out v} : Files target reg w fs out v → List Site
  | .nil .. => []
  | .cons f more => walk f.code ++ sites more

private def aliasSite (i : Fin 2) := (sites (linked t on).development.files)[i.val]'(by
  have h : (sites (linked t on).development.files).length = 2 := by rcases on with rfl | rfl <;> lem_rfl
  rw [h]; exact i.isLt)

private abbrev param := ["#0"]

private def EntryAt (a : Ty 1) (u : Site) :=
  {c : u.w.frag.Const ⟨1, a⟩ // ∃ k, u.ns.Resolves (components u.path) k ∧
    u.w.lookup k = some ⟨⟨1, a⟩, c⟩}

private def readEntry (a : Ty 1) (u : Site) : Option (EntryAt a u) := do
  let ⟨k, hk⟩ ← (u.ns.resolve u.path.root.span (components u.path)).toOption
  match h : u.w.lookup k with
  | none => none
  | some ⟨s, c⟩ =>
    if eq : s = ⟨1, a⟩ then some ⟨eq ▸ c, k, hk, by cases eq; exact h⟩ else none

private def readArgs (a : Ty 1) := (arguments ⟨1, a⟩ (a.subst σ) default).toOption
private def checked {u : Site} {a : Ty 1} (c : EntryAt a u)
    (arg : Fin 1 → Ty 1) :
    Checked u.w u.ns param [] Fin.elim0 (.ident u.path) (a.subst arg) := by
  let r : Ref u.w.frag 1 := ⟨⟨1, a⟩, c.val, arg⟩
  exact ⟨.global r, Lowers.global (w := u.w) (ps := param) (ls := []) (Γ := Fin.elim0) r rfl
    c.property.choose_spec.1 c.property.choose_spec.2⟩

private def interpreted {u : Site} {a : Ty 1} (c : EntryAt a u)
    (f : {g : Fin 1 → Ty 1 // a.subst g = a.subst σ}) (δ : TyEnv 1) (D : TypeModel)
    (h : u.w.types = D) : @Val 1 D δ (a.subst σ) :=
  letI := D
  let e : Checked u.w u.ns param [] Fin.elim0 (.ident u.path) (a.subst σ) :=
    f.property ▸ checked c f.val
  e.term.value (u.w.runtimeAt h) δ

private def nothingEntry := (readEntry nullary.body (aliasSite t on 0)).get
  (by rcases on with rfl | rfl <;> lem_rfl)
private def justEntry := (readEntry unary.body (aliasSite t on 1)).get
  (by rcases on with rfl | rfl <;> lem_rfl)
private def noneArgs := (readArgs nullary.body).get (by lem_rfl)
private def someArgs := (readArgs unary.body).get (by lem_rfl)
private abbrev D := (linked t on).prepared.types
private theorem noneTypes : (aliasSite t on 0).w.types = D t on := by rcases on with rfl | rfl <;> lem_rfl
private theorem someTypes : (aliasSite t on 1).w.types = D t on := by rcases on with rfl | rfl <;> lem_rfl

private theorem none_raw (δ : TyEnv 1) :
    (noneRef t on).apply δ = interpreted (nothingEntry t on) noneArgs δ _ (noneTypes t on) := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem some_raw (δ : TyEnv 1) :
    (someRef t on).apply δ = interpreted (justEntry t on) someArgs δ _ (someTypes t on) := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem trans_val {target reg w fs path a b} {d : Build target reg w fs}
    (u : Value d path ⟨1, a⟩) (h : a = b) (δ : TyEnv 1) :
    HEq ((transport u h).apply δ) (u.apply δ) := by cases h; rfl

private theorem agrees {u : Site} {a : Ty 1} (c : EntryAt a u)
    (f : {g : Fin 1 → Ty 1 // a.subst g = a.subst σ}) (δ : TyEnv 1) (D : TypeModel)
    (h : u.w.types = D) (z : f.val 0 = .param 0) :
    HEq (interpreted c f δ D h) (u.w.runtimeAt h ⟨1, a⟩ c.val δ) := by
  have e : f = ⟨σ, rfl⟩ := Subtype.ext <| funext fun i => by cases Fin.eq_zero i; exact z
  subst f
  let _ := D
  change HEq (cast _ (u.w.runtimeAt h ⟨1, a⟩ c.val (fun i => (σ i).denote δ))) _
  exact (cast_heq _ _).trans (by rw [param_eq]; rfl)

private theorem none_at (δ : TyEnv 1) :
    (aliasSite t on 0).w.runtimeAt (noneTypes t on) nullary (nothingEntry t on).val δ = (nothing t on).apply δ := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem some_at (δ : TyEnv 1) :
    (aliasSite t on 1).w.runtimeAt (someTypes t on) unary (justEntry t on).val δ = (just t on).apply δ := by
  rcases on with rfl | rfl <;> lem_rfl

public theorem none_eq (δ : TyEnv 1) : (noneValue t on).apply δ = (nothing t on).apply δ := by
  apply eq_of_heq
  apply (trans_val (noneRef t on) (body_eq nullary.body) δ).trans
  rw [none_raw, ← none_at]
  exact agrees (nothingEntry t on) noneArgs δ _ _ (by lem_rfl)

public theorem some_eq (δ : TyEnv 1) : (someValue t on).apply δ = (just t on).apply δ := by
  apply eq_of_heq
  apply (trans_val (someRef t on) (body_eq unary.body) δ).trans
  rw [some_raw, ← some_at]
  exact agrees (justEntry t on) someArgs δ _ _ (by lem_rfl)

/-! The other family in this batch is the type abbreviation. Check the
header and all the fields of the Maybe allocation before identifying
its tagged injections with the existing structural option view. -/

namespace Native
open Structural

def family := (linked t on).prepared.groups.families[1]'(by rcases on with rfl | rfl <;> decide +kernel)
def prior := (family t on).schema.header.old
theorem header_eq : (family t on).schema.header = Maybe.header (prior t on) := by
  rcases on with rfl | rfl <;> lem_rfl

def actual : Datatype.Group (Maybe.header (prior t on)) := header_eq t on ▸ (family t on).schema.group

theorem actual_eq : actual t on = Maybe.group (prior t on) :=
  Source.shape_injective (by rcases on with rfl | rfl <;> lem_rfl)

theorem law : (actual t on).Realizes (linked t on).prepared.types :=
  (Source.reheader (header_eq t on)).mpr ((linked t on).prepared.groups.realizes _ (List.getElem_mem ..))

def raw (δ : TyEnv 1) (j : Fin 2) :=
  (law t on).evalOp (H := Maybe.header (prior t on)) (G := actual t on)
    (ν := Datatype.Adapter.anchor) (i := 0) (c := Source.tag (actual_eq t on) 0 j) δ .ctor

attribute [local irreducible] linked family actual
private theorem none_raw (δ : TyEnv 1) : HEq ((nothing t on).apply δ) (raw t on δ 0) := by
  rcases on with rfl | rfl
  · lem_show HEq (raw .hol (.inl rfl) δ 0) (raw .hol (.inl rfl) δ 0); rfl
  · lem_show HEq (raw .isabelle (.inr rfl) δ 0) (raw .isabelle (.inr rfl) δ 0); rfl

private theorem some_raw (δ : TyEnv 1) : HEq ((just t on).apply δ) (raw t on δ 1) := by
  rcases on with rfl | rfl
  · lem_show HEq (raw .hol (.inl rfl) δ 1) (raw .hol (.inl rfl) δ 1); rfl
  · lem_show HEq (raw .isabelle (.inr rfl) δ 1) (raw .isabelle (.inr rfl) δ 1); rfl

open Datatype
variable {old : List TypeCtor} {D : TypeModel}

private def ctor (ν : Sizes 0) (δ : TyEnv 1) (h : (Maybe.group old).Realizes D) (j : Fin 2) :=
  h.evalOp (H := Maybe.header old) (G := Maybe.group old) (ν := ν) (i := 0) (c := j) δ .ctor

private theorem matchCtor {G : Datatype.Group (Maybe.header old)} (e : G = Maybe.group old)
    (h : G.Realizes D) (δ : TyEnv 1) (j : Fin 2) :
    HEq (h.evalOp (H := Maybe.header old) (G := G) (ν := Datatype.Adapter.anchor) (i := 0)
      (c := Source.tag e 0 j) δ .ctor) (ctor Datatype.Adapter.anchor δ (e ▸ h) j) := by
  cases e; rfl

private theorem view (ν : Sizes 0) (δ : TyEnv 1) (h : (Maybe.group old).Realizes D) :
    ∃ f : Option (δ 0).carrier ≃ @Val 1 D δ ((Maybe.header old).self ν 0),
      f none = ctor ν δ h 0 ∧ ∀ x, f (some x) = (ctor ν δ h 1) x := by
  have e : ν = Fin.elim0 := Subsingleton.elim _ _
  subst ν
  refine ⟨(Maybe.view h δ).symm, rfl, ?_⟩
  intro x
  exact congrArg (h.make Fin.elim0 δ 0 (1 : Fin 2)) (funext fun i => by cases Fin.eq_zero i; rfl)

public theorem represents (δ : TyEnv 1) :
    ∃ e : Option (δ 0).carrier ≃ @Val _ (linked t on).prepared.types δ nullary.body,
      e none = (noneValue t on).apply δ ∧ ∀ x, e (some x) = (someValue t on).apply δ x := by
  obtain ⟨f, n, s⟩ := view Datatype.Adapter.anchor δ ((actual_eq t on) ▸ law t on)
  have a := (none_raw t on δ).trans (matchCtor (actual_eq t on) (law t on) δ 0)
  have b := (some_raw t on δ).trans (matchCtor (actual_eq t on) (law t on) δ 1)
  rw [none_eq, some_eq]
  exact ⟨f, n.trans (eq_of_heq a).symm, fun x => (s x).trans (congrFun (eq_of_heq b).symm x)⟩

end Native
end Silmaril.Logic.Lem.Library.Transform.Options.Proofs
