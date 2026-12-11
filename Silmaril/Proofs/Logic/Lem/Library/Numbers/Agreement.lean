module

public import Silmaril.Logic.Lem.Library.Numbers.Agreement.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Fields.Thms
public import Silmaril.Logic.Lem.Standard.Thms
import all Silmaril.Logic.Lem.Standard.Carriers
import all Init.Data.Repr
import all Init.Data.String.Defs

/-! # Comparing numerical tables and recovering both installed meanings -/

namespace Silmaril.Logic.Lem.Library.Numbers.Agreement.Proofs
open Core Elaboration CrossTarget
open Standard (holNumbers)

private theorem quotient : holNumbers.quotient = Profile.isabelle.quotient := by
  funext x y
  by_cases h : y = 0 <;> simp [Profile.quotient, holNumbers, h]

private theorem remainder : holNumbers.remainder = Profile.isabelle.remainder := by
  funext x y
  by_cases h : y = 0 <;> simp [Profile.remainder, holNumbers, h]

private theorem divide : Rational.divide holNumbers (0 : Rat) = Rational.divide .isabelle () := by
  funext x y
  by_cases h : y = 0 <;> simp [Rational.divide, holNumbers, h]

private theorem integral_eq (b : TypeModel) : integral holNumbers b = integral .isabelle b := by
  unfold integral
  rw [quotient, remainder]

private theorem rational_eq (b : TypeModel) :
    Rational.operations holNumbers (0 : Rat) b = Rational.operations .isabelle () b := by
  unfold Rational.operations
  rw [divide]

private theorem retained_append {D} (a b : List (Op D)) :
    retained (a ++ b) = retained a ++ retained b := List.filter_append ..

public theorem shared (D : TypeModel) :
    retained (Rational.catalogue holNumbers (0 : Rat) D).operations =
      retained (Rational.catalogue .isabelle () D).operations := by
  simp only [Rational.catalogue, catalogue, retained_append, rational_eq, integral_eq]
  rfl

public theorem real (D : TypeModel) :
    retained (Standard.realOperations .hol D) = retained (Standard.realOperations .isabelle D) := by
  rfl

private theorem retained_map {D E} (h : D = E) (ops : List (Op D)) :
    retained (ops.map (Standard.numberAt h)) = (retained ops).map (Standard.numberAt h) := by
  cases h
  have e : Standard.numberAt (rfl : D = D) = id := funext (Standard.numberAt_eq rfl)
  simp [e]

private theorem tables {A B : TypeModel} (eq : A = B)
    (ha : Rational.types (Standard.realBase A) = Rational.types A)
    (hb : Rational.types (Standard.realBase B) = Rational.types B)
    (x : Option (Standard.RealModel .hol)) (y : Option (Standard.RealModel .isabelle))
    (on : x.isSome = y.isSome) :
    HEq (retained ((Rational.catalogue holNumbers (0 : Rat) A).operations ++
        ((x.map (fun m => (m A).val)).getD []).map (Standard.numberAt ha)))
      (retained ((Rational.catalogue .isabelle () B).operations ++
        ((y.map (fun m => (m B).val)).getD []).map (Standard.numberAt hb))) := by
  cases eq
  apply heq_of_eq
  rw [retained_append, retained_append, shared]
  cases x <;> cases y
  · rfl
  · cases on
  · cases on
  · rename_i m n
    simp only [Option.map_some, Option.getD_some, retained_map, (m A).property, (n A).property, real]

public theorem prepared (a : Standard.Prepared .hol) (b : Standard.Prepared .isabelle)
    (eq : a.types = b.types) (on : a.reals?.isSome = b.reals?.isSome) :
    HEq (retained a.numbers.operations) (retained b.numbers.operations) :=
  tables eq _ _ _ _ on

private theorem find {D} (xs : List (Op D)) (k : Key) (yes : common k) :
    (retained xs).find? (fun e => e.key == k) = xs.find? (fun e => e.key == k) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    by_cases he : e.key = k
    · simp [retained, he, yes]
    · by_cases ok : common e.key <;> simpa [retained, ok, he] using ih

private theorem same {D E} {l : Catalogue D} {r : Catalogue E} (eq : D = E)
    (hr : HEq (retained l.operations) (retained r.operations))
    {k x y} (yes : common k) (hx : l.lookup k = some x) (hy : r.lookup k = some y) : HEq x y := by
  cases eq
  unfold Catalogue.lookup at hx hy
  rw [← find _ k yes, eq_of_heq hr, find _ k yes, hy] at hx
  exact heq_of_eq (Option.some.inj hx.symm)

private theorem site {t ss} (b : Standard.Linked t ss) {k} (h : provided b k) :
    ∃ s l x ty, s.key x.val = k ∧
      Job.install s ⟨l, .spec x none ty⟩ {values := [x.val]} ∈ jobs b := by
  obtain ⟨j, mem, hit⟩ := List.any_eq_true.mp h
  unfold installs at hit
  split at hit
  · rename_i s l x ty p
    obtain ⟨localKey, pub⟩ := of_decide_eq_true hit
    exact ⟨s, l, x, ty, localKey, pub ▸ mem⟩
  · cases hit

private theorem installed {t ss} (b : Standard.Linked t ss) {k} (h : provided b k)
    (has : (b.prepared.numbers.lookup k).isSome) :
    ∃ e, b.prepared.numbers.lookup k = some e ∧ e.key = k ∧ e.Realized (world b).frame := by
  obtain ⟨e, found⟩ := Option.isSome_iff_exists.mp has
  have mk := List.find?_some found
  have key : e.key = k := eq_of_beq mk
  obtain ⟨s, l, x, ty, localKey, mem⟩ := site b h
  have name := congrArg (fun k : Key => k.getLastD "") (key.trans localKey.symm)
  simp [Scope.key, Op.key] at name
  rw [← name] at mem
  exact ⟨e, found, key, (b.number mem (localKey.symm ▸ found)).2⟩

public theorem holOnly_spec {ss manual} (d : Linked ss manual) {k} (h : holOnly d k) :
    ∃ e, d.hol.prepared.numbers.lookup k = some e ∧ e.key = k ∧ e.Realized (world d.hol).frame ∧
      Sites.unavailable .isabelle k = some e.ty ∧
      (k, ⟨[], e.ty⟩) ∈ d.isa.development.exports.unavailable := by
  unfold holOnly at h
  cases found : d.hol.prepared.numbers.lookup k with
  | none => simp [found] at h
  | some op =>
    simp only [found, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨e, hit, key, value⟩ := installed d.hol h.1 (by simp [found])
    cases Option.some.inj (found.symm.trans hit)
    exact ⟨op, rfl, key, value, h.2⟩

private theorem scalar {t ss} (b : Standard.Linked t ss) (o : Scalar.External) (h : provided b o.key) :
    (Adapter.Symbol.scalar o).Realized b.prepared.types (world b).frame := by
  obtain ⟨s, l, x, ty, key, job⟩ := site b h
  have name : (Adapter.Symbol.scalar o).name = x.val := by
    change o.key.getLastD "" = _
    simp [← key, Scope.key]
  rw [← name] at job key
  exact (b.external (e := .scalar o) job key).2

private def equation (o : Scalar.External) (n : String) (base : TypeModel) : Op (Scalar.types base) :=
  ⟨"Num", n, o.ty, o.meaning base Fin.elim0⟩

private theorem scalar_eq (o : Scalar.External) {n} (key : o.key = ["Num", n]) {base v}
    (h : (Adapter.Symbol.scalar o).Realized base v) : (equation o n base).Realized v := by
  obtain ⟨hd, c, found, law⟩ := h
  refine ⟨hd, c, ?_, fun δ => ?_⟩
  · exact (congrArg v.lookup key.symm).trans found
  · cases show δ = Fin.elim0 from funext fun i => i.elim0
    exact law _

private theorem cast_both {D E} (hd : D = E) (e : Op D) {a b}
    (l : e.Realized a) (r : e.Realized b) :
    ∃ f : Op E, f.key = e.key ∧ f.Realized a ∧ f.Realized b := by
  cases hd
  exact ⟨e, rfl, l, r⟩

private theorem num {k} (yes : common k) : ∃ n, k = ["Num", n] := by
  unfold common at yes
  split at yes
  · exact ⟨_, rfl⟩
  · cases yes

private theorem transfer {D E} (h : D = E) {x : Op D} {y : Op E} (matchOp : HEq x y)
    {v} (installed : y.Realized v) : x.Realized v := by
  cases h
  cases eq_of_heq matchOp
  exact installed

variable {ss tt : Sources} (hol : Standard.Linked .hol ss) (isa : Standard.Linked .isabelle tt)
  (eq : hol.prepared.types = isa.prepared.types)
  (on : hol.prepared.reals?.isSome = isa.prepared.reals?.isSome)

include eq on in
public theorem both {k} (h : admitted hol isa k) :
    ∃ e : Op (Rational.types hol.prepared.types), e.key = k ∧
      e.Realized (world hol).frame ∧ e.Realized (world isa).frame := by
  simp only [admitted, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨yes, l⟩, r⟩, scalarHit | ⟨a, b⟩⟩ := h
  · obtain ⟨o, _, matchKey⟩ := List.any_eq_true.mp scalarHit
    have key : o.key = k := eq_of_beq matchKey
    obtain ⟨n, rfl⟩ := num yes
    have x := scalar hol o (key.symm ▸ l)
    have y := scalar isa o (key.symm ▸ r)
    rw [← eq] at y
    have hd := hol.prepared.scalars.eq_types.trans hol.prepared.rationals.eq_types.symm
    exact cast_both hd (equation o n hol.prepared.types) (scalar_eq o key x) (scalar_eq o key y)
  · obtain ⟨x, hx, key, left⟩ := installed hol l a
    obtain ⟨y, hy, _, right⟩ := installed isa r b
    have he := congrArg Rational.types eq
    exact ⟨x, key, left, transfer he (same he (prepared _ _ eq on) yes hx hy) right⟩

include eq on in
public theorem binding {k} (hk : admitted hol isa k) :
    ∃ s, ∃ c : (fragment hol isa).Const s, c.key = k := by
  obtain ⟨e, rfl, ⟨_, a, h, _⟩, ⟨_, b, i, _⟩⟩ := both hol isa eq on hk
  exact ⟨e.scheme, ⟨e.key, hk, a, b, h, i⟩, rfl⟩

private theorem agree {D} {u v : World} (hu : u.types = D) (hv : v.types = D) {s : Scheme}
    (a : u.frag.Const s) (b : v.frag.Const s) (e : Op D)
    (left : u.lookup e.key = some ⟨s, a⟩) (right : v.lookup e.key = some ⟨s, b⟩)
    (l : e.Realized u.frame) (r : e.Realized v.frame) (δ : TyEnv s.arity) :
    u.runtimeAt hu s a δ = v.runtimeAt hv s b δ := by
  obtain ⟨_, x, lx, vx⟩ := l
  obtain ⟨_, y, ly, vy⟩ := r
  obtain ⟨rfl, he⟩ := Sigma.mk.inj (Option.some.inj (left.symm.trans lx))
  cases eq_of_heq he
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (right.symm.trans ly))).2
  exact (vx δ).trans (vy δ).symm

include eq on in
public theorem value (s) (x : (fragment hol isa).Const s) (δ : TyEnv s.arity) :
    (world hol).runtimeAt (hol.development.files.extension.types_eq.trans hol.prepared.rationals.eq_types.symm) s x.hol δ =
    (world isa).runtimeAt (isa.development.files.extension.types_eq.trans (eq.symm.trans hol.prepared.rationals.eq_types.symm)) s x.isa δ := by
  obtain ⟨e, key, l, r⟩ := both hol isa eq on x.allowed
  exact agree _ _ x.hol x.isa e (key.symm ▸ x.left) (key.symm ▸ x.right) l r δ

private theorem runtime {u : World} {D} (h : u.types = D) :
    Development.runtime u = ⟨D, u.runtimeAt h⟩ := by cases h; rfl

include eq on in
public theorem reduct :
    (Development.runtime (world hol)).reduct (toHOL : Hom (fragment hol isa) _) =
      (Development.runtime (world isa)).reduct toIsa := by
  let h := hol.development.files.extension.types_eq.trans hol.prepared.rationals.eq_types.symm
  let i := isa.development.files.extension.types_eq.trans (eq.symm.trans hol.prepared.rationals.eq_types.symm)
  rw [runtime (u := world hol) h, runtime (u := world isa) i]
  exact congrArg (Interpretation.mk _) (funext fun s => funext fun x => funext (value hol isa eq on s x))

private theorem pinned {F} (S : Development.Signature) (M : Interpretation S.frag)
    (singleton : S.contract.admitted = {M}) (f : Hom F S.frag)
    (ps : Set (Sentence F)) (q : Sentence F) :
    (Development.plain.room S).Entails (Sentence.map f '' ps) (q.map f) ↔
      ((∀ p ∈ ps, p.holds (M.reduct f)) → q.holds (M.reduct f)) := by
  change (∀ N : ↥S.contract.admitted, (∀ p ∈ Sentence.map f '' ps, p.holds N.val) →
    (q.map f).holds N.val) ↔ _
  rw [singleton]
  simp [Sentence.holds_map]

include eq on in
public theorem entails (ps : Set (Sentence (fragment hol isa))) (q : Sentence (fragment hol isa))
    (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj hol.signature).Entails
        (HOL4.FromLem.Family.sentence V '' (Sentence.map toHOL '' ps)) (HOL4.FromLem.Family.sentence V (q.map toHOL)) ↔
      (Development.isabelle.I.obj isa.signature).Entails
        (ToIsabelle.translate '' (Sentence.map toIsa '' ps)) (ToIsabelle.translate (q.map toIsa)) := by
  have h := pinned hol.signature (Development.runtime (world hol))
    (Development.adapted_models hol.development) toHOL ps q
  have i := pinned isa.signature (Development.runtime (world isa))
    (Development.adapted_models isa.development) toIsa ps q
  have same := congrArg (fun M => (∀ p ∈ ps, p.holds M) → q.holds M) (reduct hol isa eq on)
  exact (Development.hol4_entails hol.signature _ _ V).symm.trans <|
    (h.trans same.to_iff).trans (i.symm.trans (Development.isabelle_entails isa.signature _ _))

end Silmaril.Logic.Lem.Library.Numbers.Agreement.Proofs
