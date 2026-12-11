module

public import Silmaril.Logic.Lem.Library.Word.FromNumbers.Defs
import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Thms
import all Silmaril.Logic.Lem.Library.Word.FromNumbers.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.Repr

public section
namespace Silmaril.Logic.Lem.Library.Word.FromNumbers.Proofs
open Shallow Elaboration Core
set_option maxRecDepth 60000

private noncomputable def inputs (b : Backend) :=
  success (Standard.linkFiles b.target client.val (profile := Mixed.options b.target)) (by cases b <;> lem_rfl)

private noncomputable def linked (b : Backend) :
    {d // Standard.linkSources b.target sources (profile := Mixed.options b.target) = .ok d} :=
  ⟨⟨(inputs b).val.1, client.val, client.property, (inputs b).val.2⟩, by
    unfold Standard.linkSources
    split
    · rename_i _ he; cases he.symm.trans client.property
    · rename_i _ he; cases Except.ok.inj (he.symm.trans client.property)
      conv_lhs => rw [(inputs b).property]
      rfl⟩

private def widen : Scheme := ⟨0, Scalar.natural.arr Scalar.integer⟩
private def numKey := ["Num", "integerFromNatural"]

private abbrev Handle {t} (d : Standard.Linked t sources) (k : Key) (s : Scheme) :=
  {x : Shallow.Value d.development k s // x.key = k}

private def get? {t} (d : Standard.Linked t sources) (k : Key) (s : Scheme) : Option (Handle d k s) := do
  let x ← Shallow.value? d.development k s
  if h : x.key = k then some ⟨x,h⟩ else none

private structure Exports {t} (d : Standard.Linked t sources) where
  i : Handle d fromInt integer
  n : Handle d fromNat natural
  f : Handle d Symbol.fromInt.key Symbol.fromInt.scheme
  a : Handle d numKey widen

private def exports? {t} (d : Standard.Linked t sources) : Option (Exports d) := do
  return ⟨← get? d fromInt integer, ← get? d fromNat natural,
    ← get? d Symbol.fromInt.key Symbol.fromInt.scheme, ← get? d numKey widen⟩

private noncomputable def handles (b : Backend) :=
  (exports? (linked b).val).get (by cases b <;> lem_rfl)

private def boxed {α : Type} (v : α) : (A : Type) × A := ⟨α,v⟩

variable {t} {d : Standard.Linked t sources}

private def IntegerBody (x : Exports d) (δ : TyEnv 1) : Prop :=
  boxed (x.i.val.apply δ) = boxed (fun (_ : Nat × Bool) => x.f.val.apply δ)

private def NaturalBody (x : Exports d) (δ : TyEnv 1) : Prop :=
  boxed (x.n.val.apply δ) =
    boxed (fun (_ : Nat × Bool) (n : @Val _ d.prepared.types δ Scalar.natural) =>
      x.f.val.apply δ (x.a.val.apply Fin.elim0 n))

-- Compare with the applied symbol before transporting it to the
-- mathematical word model. A unary substitution is always constant.
private theorem code_int (b : Backend) (A : HOL.Pointed) :
    IntegerBody (handles b) (fun _ => A) := by cases b <;> unfold IntegerBody <;> lem_rfl

private theorem code_nat (A : HOL.Pointed) :
    NaturalBody (handles .isabelle) (fun _ => A) := by unfold NaturalBody; lem_rfl

private def NumBody (x : Exports d) : Prop :=
  boxed (x.a.val.apply Fin.elim0) = boxed Int.ofNat

private theorem num : NumBody (handles .isabelle) := by unfold NumBody; lem_rfl

private theorem jobInt (b : Backend) : Agreement.supplied (linked b).val .fromInt = true := by
  cases b <;> lem_rfl

private theorem jobNat (j) : Agreement.supplied (linked (.hol j)).val (.sized .fromNatural) = true := by lem_rfl

private theorem same (b) : Standard.wordProfile (linked b).val.prepared.size = Mixed.selected.profile := by
  rw [Configuration.prepare_selection (Standard.linkSources_prepared (linked b).property)]
  rfl

private theorem across {w : World} {D E : TypeModel} (h : w.types = D) (g : w.types = E)
    {s} (c : w.frag.Const s) (δ : TyEnv s.arity) :
    HEq (w.runtimeAt h s c δ) (w.runtimeAt g s c δ) := by cases h; cases g; rfl

private theorem meaning (e : Symbol) (x : Handle d e.key e.scheme)
    (sz : Standard.wordProfile d.prepared.size = Mixed.selected.profile)
    (job : Agreement.supplied d e) (δ : TyEnv e.scheme.arity) :
    HEq (x.val.apply δ) (e.meaning d.prepared.backend Mixed.selected.profile d.prepared.types δ) := by
  have h := Agreement.realized job
  rw [sz] at h
  obtain ⟨hd,c,hc,hv⟩ := h
  have eq := Option.some.inj (x.val.found.symm.trans ((congrArg d.development.world.lookup x.property).trans hc))
  cases eq_of_heq (Sigma.mk.inj eq).2
  rw [← hv]
  exact across _ hd _ _

private theorem target {k s} (v : Handle d k s) {A : TyEnv s.arity → Type} (f : ∀ δ, A δ)
    (eq : ∀ δ, HEq (v.val.apply δ) (f δ)) : Interprets d k s f := by
  refine ⟨v.val,v.val.find,v.property,?_⟩
  intro δ
  let _ := d.prepared.types
  let a := d.development
  let r : Ref a.world.frag s.arity := ⟨s,v.val.symbol,Ty.param⟩
  have ev : HEq (r.eval (a.world.runtimeAt a.files.extension.types_eq) δ) (v.val.apply δ) := cast_heq _ _
  refine ⟨eq δ, ?_, ?_⟩
  · intro V; rw [HOL4.FromLem.Family.read_eq]; exact ev.trans (eq δ)
  · erw [ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, Equiv.symm_apply_apply]
    exact ev.trans (eq δ)

private theorem constant {A B : Type} {a : A} {b : B} (h : HEq a b) :
    HEq (fun (_ : Nat × Bool) => a) (fun (_ : Nat × Bool) => b) := by cases h; rfl

private theorem compose {N I W : Type} {w : Nat} (g : N → I) (f : I → W)
    (n : N = Nat) (i : I = Int) (z : W = BitVec w)
    (hg : HEq g Int.ofNat) (hf : HEq f (fun a : Int => BitVec.ofInt w a)) :
    HEq (fun (_ : Nat × Bool) a => f (g a)) (fun (_ : Nat × Bool) (a : Nat) => BitVec.ofNat w a) := by
  cases n
  cases i
  cases z
  rw [eq_of_heq hg, eq_of_heq hf]
  rfl

private theorem unary (δ : TyEnv 1) : δ = fun _ => δ 0 :=
  funext fun i => congrArg δ (Fin.eq_zero i)

private theorem int_eq (x : Exports d)
    (sz : Standard.wordProfile d.prepared.size = Mixed.selected.profile)
    (job : Agreement.supplied d .fromInt)
    (code : ∀ A, IntegerBody x (fun _ => A)) : Interprets d fromInt integer ofInt := by
  apply target x.i
  intro δ
  have q : IntegerBody x δ := by rw [unary δ]; exact code _
  exact (Sigma.mk.inj q).2.trans (constant (meaning .fromInt x.f sz job δ))

private theorem isa_nat (x : Exports d)
    (sz : Standard.wordProfile d.prepared.size = Mixed.selected.profile)
    (job : Agreement.supplied d .fromInt)
    (num : NumBody x) (code : ∀ A, NaturalBody x (fun _ => A)) : Interprets d fromNat natural ofNat := by
  apply target x.n
  intro δ
  have q : NaturalBody x δ := by rw [unary δ]; exact code _
  apply (Sigma.mk.inj q).2.trans
  have h := d.prepared.machine
  rw [sz] at h
  have n : @Val _ d.prepared.types δ Scalar.natural = Nat := by rw [← h.eq_types]; rfl
  have i : @Val _ d.prepared.types δ Scalar.integer = Int := by rw [← h.eq_types]; rfl
  have z : @Val _ d.prepared.types δ (mword (.param (0 : Fin 1))) = BitVec (dimindex.width (δ (0 : Fin 1))) := by
    rw [← h.eq_types]; rfl
  exact compose _ _ n i z (Sigma.mk.inj num).2 (meaning .fromInt x.f sz job δ)

theorem standard (b : Backend) :
    ∃ d : Standard.Linked b.target sources,
      Standard.linkSources b.target sources (profile := Mixed.options b.target) = .ok d ∧
      Interprets d fromInt integer ofInt ∧ Interprets d fromNat natural ofNat := by
  refine ⟨(linked b).val, (linked b).property, int_eq (handles b) (same b) (jobInt b) (code_int b), ?_⟩
  cases b with
  | hol j =>
    exact target (handles (.hol j)).n ofNat (meaning (.sized .fromNatural) (handles (.hol j)).n (same _) (jobNat j))
  | isabelle => exact isa_nat (handles .isabelle) (same _) (jobInt _) num code_nat

theorem unique {k s} {A : TyEnv s.arity → Type} {u v : ∀ δ, A δ}
    (h : Interprets d k s u) (i : Interprets d k s v) : u = v := by
  obtain ⟨x, hx, _, eq⟩ := h
  obtain ⟨y, hy, _, same⟩ := i
  cases Option.some.inj (hx.symm.trans hy)
  exact funext fun δ => eq_of_heq ((eq δ).1.symm.trans (same δ).1)

open CrossTarget

private theorem compatible :
    (CrossTarget.compare (linked Clients.hol).val (linked .isabelle).val false).isOk = true := by lem_rfl

theorem joint : ∃ d : CrossTarget.Linked sources,
    CrossTarget.linkSources sources (profile := Mixed.options) = .ok d ∧
      d.hol.prepared.layouts = d.isa.prepared.layouts := by
  let d : CrossTarget.Linked sources := ⟨_,_,(compare_iff _ _ false).mp compatible⟩
  refine ⟨d, (CrossTarget.linkSources_iff d _ _).mpr ⟨(linked Clients.hol).property, (linked .isabelle).property⟩, ?_⟩
  lem_rfl

theorem meanings {b : Backend} {u : Standard.Linked b.target sources}
    (ok : Standard.linkSources b.target sources (profile := Mixed.options b.target) = .ok u) :
    Interprets u fromInt integer ofInt ∧ Interprets u fromNat natural ofNat := by
  obtain ⟨v, hv, prop⟩ := standard b
  cases Except.ok.inj (ok.symm.trans hv)
  exact prop

variable {d : CrossTarget.Linked sources} (ok : CrossTarget.linkSources sources (profile := Mixed.options) = .ok d)

private theorem binding {k s} {A : TyEnv s.arity → Type} {f : ∀ δ, A δ}
    (ok : k = fromInt ∨ k = fromNat ∨ Agreement.keys d k)
    (h : Interprets d.hol k s f) (i : Interprets d.isa k s f) :
    ∃ x : (fragment d).Const s, x.key = k := by
  obtain ⟨a, _, ha, _⟩ := h
  obtain ⟨b, _, hb, _⟩ := i
  exact ⟨⟨_,ok, a.symbol, b.symbol, (congrArg _ ha.symm).trans a.found,
    (congrArg _ hb.symm).trans b.found⟩, rfl⟩

include ok in
theorem bindings :
    (∃ i : (fragment d).Const integer, i.key = fromInt) ∧
    (∃ n : (fragment d).Const natural, n.key = fromNat) := by
  obtain ⟨h,i⟩ := CrossTarget.runs ok
  obtain ⟨a,b⟩ := meanings (b := Clients.hol) h
  obtain ⟨c,e⟩ := meanings (b := .isabelle) i
  exact ⟨binding (.inl rfl) a c, binding (.inr (.inl rfl)) b e⟩

private theorem lookup {u : Standard.Linked t sources}
    {k q} {A : TyEnv q.arity → Type} {f : ∀ δ, A δ} (h : Interprets u k q f) :
    ∃ x : (world u).frag.Const q, (world u).lookup k = some ⟨q,x⟩ ∧
      ∀ δ, HEq ((world u).runtimeAt u.development.files.extension.types_eq q x δ) (f δ) := by
  obtain ⟨a, _, key, hv⟩ := h
  exact ⟨a.symbol, (congrArg _ key.symm).trans a.found, fun δ => (hv δ).1⟩

private theorem match_value {D : TypeModel} (hu : (world d.hol).types = D) (hv : (world d.isa).types = D)
    {k q} {A : TyEnv q.arity → Type} {f : ∀ δ, A δ}
    (h : Interprets d.hol k q f) (i : Interprets d.isa k q f)
    {s} (c : (fragment d).Const s) (key : c.key = k) (δ : TyEnv s.arity) :
    (world d.hol).runtimeAt hu s c.hol δ = (world d.isa).runtimeAt hv s c.isa δ := by
  rcases c with ⟨k,_,_,_,l,r⟩
  cases key
  obtain ⟨a,ka,ha⟩ := lookup h
  obtain ⟨b,kb,hb⟩ := lookup i
  cases Option.some.inj (l.symm.trans ka)
  cases Option.some.inj (r.symm.trans kb)
  exact eq_of_heq ((across hu _ _ _).trans ((ha δ).trans ((hb δ).symm.trans (across _ hv _ _))))

include ok in
private theorem agree {D : TypeModel} (hu : (world d.hol).types = D) (hv : (world d.isa).types = D)
    (s) (c : (fragment d).Const s) (δ : TyEnv s.arity) :
    (world d.hol).runtimeAt hu s c.hol δ = (world d.isa).runtimeAt hv s c.isa δ := by
  obtain ⟨h,i⟩ := CrossTarget.runs ok
  obtain ⟨a,b⟩ := meanings (b := Clients.hol) h
  obtain ⟨u,v⟩ := meanings (b := .isabelle) i
  rcases c.allowed with e | e | e
  · exact match_value hu hv a u c e δ
  · exact match_value hu hv b v c e δ
  · exact Agreement.value d hu hv (Agreement.size_eq d ok) s ⟨c.key,e,c.hol,c.isa,c.left,c.right⟩ δ

include ok in
private theorem types_eq : (world d.hol).types = (world d.isa).types := by
  obtain ⟨a,r,eq⟩ := joint
  cases Except.ok.inj (ok.symm.trans r)
  exact d.types_eq ok eq

include ok in
theorem reduct :
    (Development.runtime (world d.hol)).reduct (toHOL : Hom (fragment d) _) =
      (Development.runtime (world d.isa)).reduct toIsa :=
  Agreement.reduct_of_values d rfl (types_eq ok).symm (agree ok rfl (types_eq ok).symm)

include ok in
theorem entails (ps : Set (Sentence (fragment d))) (q : Sentence (fragment d))
    (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj d.hol.signature).Entails
      (HOL4.FromLem.Family.sentence V '' (Sentence.map toHOL '' ps)) (HOL4.FromLem.Family.sentence V (q.map toHOL)) ↔
    (Development.isabelle.I.obj d.isa.signature).Entails
      (ToIsabelle.translate '' (Sentence.map toIsa '' ps)) (ToIsabelle.translate (q.map toIsa)) :=
  d.entails_agree rfl (types_eq ok).symm toHOL toIsa (agree ok rfl (types_eq ok).symm) ps q V

end Silmaril.Logic.Lem.Library.Word.FromNumbers.Proofs
