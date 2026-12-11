module

public import Silmaril.Logic.Lem.Datatype.Indexed.Fold.Thms
public import Silmaril.Logic.Lem.Datatype.Operators.Transport

/-! # Representing simultaneous indexed datatypes in a target

External fields use the original carrier convention. At a recursive
position the label computes the child's own numeric and pointed type
arguments. No closure of the group at a single assignment is required.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Coordinates

open Core
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} (L : Labels G heads) (D : TypeModel)

abbrev Member : Results heads := fun i q => L.Value D (.member i) q

abbrev Args (R : Results heads) (i : H.Index) (q : Instance (heads i)) (c : G.Tag i) :=
  (j : G.Slot i c) → R.at (L.form i c j) ((L.slot i c j).context D q)

/-- A candidate exhaustive decomposition. Alone this need not exclude infinite values. -/
abbrev View (R : Results heads) :=
  ∀ i q, R i q ≃ Σ c, Args L D R i q c

/-- Expose pairs, lists and earlier wrappers between consecutive nodes. The member case
retains the payload at the newly computed context. -/
def unpack : (s : Form H) → (q : Context heads s) → L.Value D s q ≃ (Member L D).at s q
  | .atom a, q => L.atomEquiv D a q
  | .member _, _ => Equiv.refl _
  | .prod a b, q => (L.pairEquiv D q.1 q.2).trans ((unpack a q.1).prodCongr (unpack b q.2))
  | .list a, q => (L.manyEquiv D (a := a) q).trans (List.equivSigmaTuple.symm.trans (unpack a q).listEquivOfEquiv)
  | .power d a, q => (L.powerEquiv D d (a := a) q).trans (Equiv.piCongrRight fun _ => unpack a q)
  | .wrap w a, q => (L.wrapEquiv D w (a := a) q).trans (Positive.Polynomial.Layer.congr (unpack a q))

/-- Canonical target. The finite shape and its typed payload come from
the indexed allocation, independently of any formulas or runtime slots. -/
def out : View L D (Member L D) :=
  fun i q => (L.nodeEquiv D i q).trans (Equiv.sigmaCongrRight fun c =>
    Equiv.piCongrRight fun j => unpack L D (L.form i c j) ((L.slot i c j).context D q))

/-- The member equivalences need only the earlier wrappers to be
realized. The new members may use independent target carriers. -/
structure Maps (R : Results heads) where
  ready : L.Ready D
  member : ∀ i q, Carrier D (heads i) q ≃ R i q

variable {D L} {R : Results heads}

instance : CoeFun (Maps L D R) (fun _ => ∀ i q, Carrier D (heads i) q ≃ R i q) := ⟨Maps.member⟩

def carrier (h : L.Realizes D) : Maps L D (Member L D) :=
  ⟨h.ready, fun i q => Equiv.cast (h.carrier i q.1 q.2)⟩

variable (e : Maps L D R) {p : TypeCtor} (q : Instance p)

/-- Map every recursive occurrence in a field, respecting its edge label. -/
def field : {s : Field H} → (a : Label heads p s) → a.Ready D →
    Val q.2 (a.template.erase q.1) ≃ R.at a.form (a.context D q)
  | _, .atom _, _ => Equiv.refl _
  | _, .child i ws ts, _ => e i ((Label.child i ws ts).context D q)
  | _, .prod a b, r => (field a r.1).prodCongr (field b r.2)
  | _, .list a, r => (field a r).listEquivOfEquiv
  | _, .power d a, r => (d.equiv D q.1 q.2).symm.arrowCongr (field a r)
  | _, .wrap w _ ws a, r => (Label.unpack q w ws a r.1).trans (Positive.Polynomial.Layer.congr (field a r.2))

variable (L) (i : H.Index) (q : Instance (heads i)) (c : G.Tag i)

def args : Curried.Args q.2 (L.args i q.1 c) ≃ Args L D R i q c :=
  Equiv.piCongrRight fun j => field e q (L.slot i c j) (e.ready i c j)

universe u

def callable {r : Ty (heads i).arity} {Y : Type u} (y : Val q.2 r ≃ Y) :
    Val q.2 (Ty.arrows (L.args i q.1 c) r) ≃ (Args L D R i q c → Y) :=
  (uncurried q.2 _ r).trans ((args L e i q c).arrowCongr y)

variable {L}

def ctor (v : View L D R) : L.Branches D R :=
  fun k t a xs => (v k t).symm ⟨a, xs⟩

def cases (v : View L D R) (k : H.Index) (t : Instance (heads k))
    {Y : Type u} (b : ∀ a, Args L D R k t a → Y) (x : R k t) : Y :=
  let z := v k t x
  b z.1 z.2

/-- A single simultaneous homomorphism law at all member instances. -/
def Preserves (h : L.Realizes D) (b : L.Branches D R) (m : Maps L D R) : Prop :=
  ∀ i q c xs, m i q (h.make i q c xs) = b i q c (args L m i q c xs)

/-- The unique candidate representation in a constructor algebra. -/
def fold (b : L.Branches D R) (k : H.Index) (t : Instance (heads k)) (x : Member L D k t) : R k t :=
  b.algebra.fold x

/-- Reindex the view into Core's carrier convention. -/
def decomposition (v : View L D R) (m : Maps L D R) (k : H.Index) (t : Instance (heads k)) :
    Carrier D (heads k) t ≃ Σ a, Curried.Args t.2 (L.args k t.1 a) :=
  (m k t).trans ((v k t).trans (Equiv.sigmaCongrRight (args L m k t)).symm)

def model (v : View L D R) (m : Maps L D R) : Model L.fragment
  | _, .op k a ν o, δ => Method.fromOut δ _ (L.args k ν) (decomposition v m k (ν, δ)) a o

end Silmaril.Logic.Lem.Datatype.Indexed.Coordinates
