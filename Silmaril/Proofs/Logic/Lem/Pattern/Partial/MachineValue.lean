module

public import Silmaril.Logic.Lem.Pattern.Partial.MachineValue.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.MachineValue.Proofs
open Core Elaboration Datatype.Adapter Library.Scalar Library.Numbers.FixedTypes
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

-- Package a single branch of an allocated variant. The existence of
-- another tag will witness actual misses of the linked selectors.
private structure Unary (α β : Type) where
  ctor : α → β
  test : β → Bool
  select : β → α
  outside : ∃ x, test x ≠ true
  law (x y) : x = ctor y ↔ test x = true ∧ select x = y

private def one {D : TypeModel} {n k : Nat} (δ : TyEnv n) (ts : Fin k → Ty n) (b : Ty n)
    (make : Curried.Args δ ts → Val δ b) (test : Val δ b → Bool) (select : Val δ b → Curried.Args δ ts)
    (outside : ∃ x, test x ≠ true) (spec : ∀ x ys, x = make ys ↔ test x = true ∧ select x = ys) (arity : k = 1) :
    Unary (Val δ (Datatype.Payload.type ts)) (Val δ b) := by
  subst k
  refine ⟨Curried.curry δ ts b make, test, fun x => select x 0, outside, fun x y => ?_⟩
  let ys : Curried.Args δ ts := consArg y (fun i => i.elim0)
  exact (spec x ys).trans (and_congr_right fun _ =>
    ⟨fun e => congrFun e 0, fun e => funext fun i => by rw [show i = 0 by omega]; exact e⟩)

private theorem other {D : TypeModel} {H : Datatype.Header} {G : Datatype.Group H}
    (h : Interpretation G D) (i : H.Index) (ν : Datatype.Sizes (h.head i).numArity)
    (δ : TyEnv (h.head i).arity) (c d : G.Tag i) (ne : d ≠ c) : ∃ x, h.test i ν δ c x ≠ true := by
  let ys := fun j => ((h.fields i ν d j).denote δ).point
  let x := h.make i ν δ d ys
  have hd := ((h.match_iff i ν δ d x ys).mp rfl).1
  exact ⟨x, fun hc => ne ((of_decide_eq_true hd).symm.trans (of_decide_eq_true hc))⟩

private def read? (p : Prepared) (key : Key) (a b : Ty 0) :
    Option (Unary (@Val _ p.types Fin.elim0 a) (@Val _ p.types Fin.elim0 b)) :=
  letI := p.types
  do
  let ⟨g, i, c⟩ ← p.lookupCtor rfl key
  let arg ← arguments? (g.law.head i) b
  let ts := g.law.fields i arg.sizes c
  let src := Datatype.Payload.type ts
  let d ← (List.finRange (g.group.body i).count).find? (· != c)
  if k : (g.group.layout i c).arity = 1 ∧ d ≠ c then
    if h : src.subst arg.args = a then
      let δ := fun j => (arg.args j).denote Fin.elim0
      let u := one δ ts (g.law.self i arg.sizes) (g.law.make i arg.sizes δ c)
        (g.law.test i arg.sizes δ c) (g.law.select i arg.sizes δ c)
        (other g.law i arg.sizes δ c d k.2) (g.law.match_iff i arg.sizes δ c) k.1
      have ha : Val δ src = Val Fin.elim0 a :=
        (congrArg HOL.Pointed.carrier (src.denote_subst _ _).symm).trans (congrArg (Val Fin.elim0) h)
      have hb : Val δ (g.law.self i arg.sizes) = Val Fin.elim0 b := congrArg (Val Fin.elim0) arg.eq
      return cast (congrArg₂ Unary ha hb) u
  none

noncomputable section
attribute [local irreducible] plan linked

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

private def cst : Ty 0 := atom ["MachineDefValue"] "cst"
private def inner := (read? (plan t ok).groups ["MachineDefValue", "Concrete"] int32 cst).get
  (by rcases ok with rfl | rfl <;> lem_rfl)
private def outer := (read? (plan t ok).groups ["MachineDefValue", "Rigid"] cst vTy).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

private def hit (x : V t ok) : Bool :=
  if (outer t ok).test x then if (inner t ok).test ((outer t ok).select x) then true else false else false
private def payload (x : V t ok) : W t ok := (inner t ok).select ((outer t ok).select x)

-- Kernel conversion identifies the actual rows of the two linked functions.
private theorem build (x : W t ok) : concrete t ok x = (outer t ok).ctor ((inner t ok).ctor x) := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem unop_code (f : W t ok → W t ok) (x : V t ok) :
    unop t ok f x = if hit t ok x then concrete t ok (f (payload t ok x)) else point t ok := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem binop_code (A : HOL.Pointed) (k : A.carrier) (f : W t ok → W t ok → W t ok) (x y : V t ok) :
    binop t ok A k f x y = if (if hit t ok x then hit t ok y else false) then
      concrete t ok (f (payload t ok x) (payload t ok y)) else point t ok := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem exactRow (x : V t ok) (i : W t ok) :
    x = concrete t ok i ↔ hit t ok x = true ∧ payload t ok x = i := by
  rw [build, (outer t ok).law, (inner t ok).law]
  by_cases h : (outer t ok).test x = true <;> simp [hit, payload, h]

private theorem selected (i : W t ok) :
    hit t ok (concrete t ok i) = true ∧ payload t ok (concrete t ok i) = i :=
  (exactRow t ok _ _).mp rfl

private theorem missed {x : V t ok} (h : x ∉ Set.range (concrete t ok)) : hit t ok x ≠ true :=
  fun hx => h ⟨_, ((exactRow t ok _ _).mpr ⟨hx, rfl⟩).symm⟩

theorem misses_exist :
    ∃ x y, x ≠ y ∧ x ∉ Set.range (concrete t ok) ∧ y ∉ Set.range (concrete t ok) := by
  obtain ⟨x, hx⟩ := (outer t ok).outside
  obtain ⟨z, hz⟩ := (inner t ok).outside
  have rigid := ((outer t ok).law _ z).mp rfl
  refine ⟨x, (outer t ok).ctor z, fun e => hx (e.symm ▸ rigid.1), ?_, ?_⟩
  · rintro ⟨i, rfl⟩
    exact hx (((outer t ok).law _ _).mp (build t ok i)).1
  · rintro ⟨i, e⟩
    have hc := ((outer t ok).law _ _).mp (e.symm.trans (build t ok i))
    exact hz (((inner t ok).law _ i).mp (rigid.2.symm.trans hc.2)).1

theorem concrete_injective : Function.Injective (concrete t ok) :=
  Function.LeftInverse.injective (fun i => (selected t ok i).2)

theorem unop_concrete (op : W t ok → W t ok) (i : W t ok) :
    unop t ok op (concrete t ok i) = concrete t ok (op i) := by
  rw [unop_code, ite_eq_left (selected t ok i).1, (selected t ok i).2]

theorem unop_miss (op : W t ok → W t ok) (x : V t ok) (h : x ∉ Set.range (concrete t ok)) :
    unop t ok op x = point t ok := by rw [unop_code, ite_eq_right (missed t ok h)]

section
variable (A : HOL.Pointed) (k : A.carrier) (op : W t ok → W t ok → W t ok)

theorem binop_concrete (i j : W t ok) :
    binop t ok A k op (concrete t ok i) (concrete t ok j) = concrete t ok (op i j) := by
  rw [binop_code, ite_eq_left (selected t ok i).1, ite_eq_left (selected t ok j).1, (selected t ok i).2, (selected t ok j).2]

theorem binop_miss (x y : V t ok) (h : x ∉ Set.range (concrete t ok) ∨ y ∉ Set.range (concrete t ok)) :
    binop t ok A k op x y = point t ok := by
  rw [binop_code]
  rcases h with hx | hy
  · simp [missed t ok hx]
  · by_cases hx : hit t ok x = true <;> simp [hx, missed t ok hy]

end

-- The two tests inspect complementary tags of the same allocated value.
private def flex := (read? (plan t ok).groups ["MachineDefValue", "Flexible"] .nat vTy).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

private def tag? (p : Prepared) (key : Key) (b : Ty 0) :
    Option (@Val _ p.types Fin.elim0 b → Fin 2) :=
  letI := p.types
  do
  let ⟨g, i, _⟩ ← p.lookupCtor rfl key
  let arg ← arguments? (g.law.head i) b
  if k : (g.group.body i).count = 2 then
    let δ := fun j => (arg.args j).denote Fin.elim0
    have hb : Val δ (g.law.self i arg.sizes) = Val Fin.elim0 b := congrArg (Val Fin.elim0) arg.eq
    return fun x => Fin.cast k (g.law.tag i arg.sizes δ (cast hb.symm x))
  none

private def tag := (tag? (plan t ok).groups ["MachineDefValue", "Rigid"] vTy).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

private theorem outer_test (x : V t ok) : (outer t ok).test x = decide (tag t ok x = 0) := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem flex_test (x : V t ok) : (flex t ok).test x = decide (tag t ok x = 1) := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem opposite (x : V t ok) : (outer t ok).test x = !(flex t ok).test x := by
  rw [outer_test, flex_test]
  generalize tag t ok x = i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

private theorem flex_ctor (i : Nat) : flexible t ok i = (flex t ok).ctor i := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem det_code (x : V t ok) : isDetermined t ok x =
    if (if (outer t ok).test x then true else false) then true
    else if (if (flex t ok).test x then true else false) then false else true := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem det_test (x : V t ok) : isDetermined t ok x = (outer t ok).test x := by
  rw [det_code, opposite]
  cases (flex t ok).test x <;> rfl

theorem determined_iff (x : V t ok) : isDetermined t ok x = true ↔ x ∉ Set.range (flexible t ok) := by
  have h : x ∈ Set.range (flexible t ok) ↔ (flex t ok).test x = true := by
    constructor
    · rintro ⟨i, e⟩
      exact (((flex t ok).law x i).mp (e.symm.trans (flex_ctor t ok i))).1
    · intro hx
      exact ⟨_, (flex_ctor t ok _).trans (((flex t ok).law x _).mpr ⟨hx, rfl⟩).symm⟩
  rw [det_test, opposite, h]
  cases (flex t ok).test x <;> simp

theorem flexible_injective : Function.Injective (flexible t ok) :=
  Function.LeftInverse.injective (fun i => (((flex t ok).law _ _).mp (flex_ctor t ok i)).2)

theorem concrete_determined (i : W t ok) : isDetermined t ok (concrete t ok i) = true :=
  (det_test t ok _).trans (((outer t ok).law _ _).mp (build t ok i)).1

-- The Map catalogue encodes the table entry in the matched Maybe family.
open Library.Structural
private def found := ((plan t ok).groups.families.attach.find? (fun g => g.val.first == ["Maybe", "maybe"])).get
  (by rcases ok with rfl | rfl <;> lem_rfl)
private def family := (found t ok).val
private def old := (family t ok).schema.header.old
private theorem header_eq : (family t ok).schema.header = Maybe.header (old t ok) := by
  rcases ok with rfl | rfl <;> lem_rfl
private def raw : Datatype.Group (Maybe.header (old t ok)) := header_eq t ok ▸ (family t ok).schema.group
private theorem shape : raw t ok = Maybe.group (old t ok) :=
  Source.shape_injective (by rcases ok with rfl | rfl <;> lem_rfl)
private theorem orig : (raw t ok).Realizes (plan t ok).types :=
  (Source.reheader (header_eq t ok)).mpr ((plan t ok).groups.realizes _ (found t ok).property)
private theorem law : (Maybe.group (old t ok)).Realizes (plan t ok).types := shape t ok ▸ orig t ok
private def args : TyEnv 1 := fun _ => @Ty.denote _ (plan t ok).types Fin.elim0 vTy

private def guarded (x miss : V t ok) (o : Option (V t ok)) : V t ok :=
  if o.isSome then
    let y := Maybe.pack (law t ok) (args t ok) o
    if (if Source.test (orig t ok) (shape t ok) Fin.elim0 (args t ok) 0 (1 : Fin 2) y then true else false) then
      Source.project (orig t ok) (shape t ok) Fin.elim0 (args t ok) 0 (1 : Fin 2) y (0 : Fin 1)
    else miss
  else x

private theorem guarded_eq (x miss : V t ok) (o : Option (V t ok)) :
    guarded t ok x miss o = o.getD x := by
  unfold guarded
  cases o with
  | none => rfl
  | some y =>
    simp only [Option.isSome_some, ite_true, Option.getD_some]
    erw [Source.test_eq, Source.project_eq]
    unfold Maybe.pack
    erw [(law t ok).test_make, (law t ok).select_make]
    rfl

variable (m : Nat → Option (V t ok))

private theorem sub_code (x : V t ok) : substVar t ok m x =
    if (if (outer t ok).test x then true else false) then x
    else if (if (flex t ok).test x then true else false) then
      guarded t ok x (point t ok) (m ((flex t ok).select x)) else x := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem subst_determined (x : V t ok) (h : isDetermined t ok x = true) : substVar t ok m x = x := by
  rw [sub_code, ← det_test, h]
  rfl

theorem subst_flexible (i : Nat) :
    substVar t ok m (flexible t ok i) = (m i).getD (flexible t ok i) := by
  have h := ((flex t ok).law _ _).mp (flex_ctor t ok i)
  rw [sub_code, opposite, h.1, h.2, guarded_eq]
  rfl

end
end Silmaril.Logic.Lem.Pattern.Partial.MachineValue.Proofs
