module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Signature

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Proofs
open Core Arithmetic
open HOL4.FromLem.Word (ops families wordTy indexTy cartTy)

variable {O : HOL4.TypeOps} {B : Scalars O} {H : HOL4.Families O} {S : HOL4.Signature (ops O)}

private theorem types {a b} (s : Shape a) (t : Shape b) (h : s.ty B = t.ty B) :
    (⟨a,s⟩ : Σ c, Shape c) = ⟨b,t⟩ := by
  induction s generalizing b with
  | arr x y hx hy =>
    cases t <;> try {cases h}
    next u v =>
      obtain ⟨h₁,h₂⟩ := HOL4.Fam.arr.inj h
      cases hx u h₁; cases hy v h₂; rfl
  | _ => cases t <;> first | rfl | cases h | simp [Shape.ty] at h

private theorem inputs {a s} {u : Closed F a} (c : Code u s) :
    ∀ r ∈ c.inputs, r.1 ∈ Lem.ToHOL.refs u := by
  induction c with
  | eq => simp [Code.inputs]
  | input => simp [Code.inputs, Lem.ToHOL.refs]
  | app f x hf hx =>
    intro r hr
    rcases List.mem_append.mp hr with left | right
    · exact List.mem_append_left _ (hf _ left)
    · exact List.mem_append_right _ (hx _ right)

private def Select (B : Scalars O) (c : HOL4.Instance (ops O) 0) (r : Input) : Prop :=
  (table false).find [c.key.thy,c.key.name] r.1.type = some r.1 ∧ r.2.ty B = c.type

private theorem unique {c : HOL4.Instance (ops O) 0} {r t : Input}
    (h : Select B c r) (g : Select B c t) : r = t := by
  obtain ⟨x,s⟩ := r
  obtain ⟨y,u⟩ := t
  obtain ⟨e,z⟩ := Sigma.mk.inj (types s u (h.2.trans g.2.symm))
  have eq := (h.1.symm.trans (congrArg ((table false).find [c.key.thy,c.key.name]) e)).trans g.1
  have same : x = y := Option.some.inj eq
  subst y
  cases eq_of_heq z; rfl

variable (A : Carriers B H)

private noncomputable def supply (c : HOL4.Instance (ops O) 0) : HOL4.Value (families H) c.type := by
  classical
  exact if h : ∃ r, Select B c r then
    cast (congrArg (HOL4.Value (families H)) h.choose_spec.2) (h.choose.2.encode A (eval (.global h.choose.1)))
  else @HOL.defaultValue _ (families H).toHOL c.type.lower

@[instance_reducible] private noncomputable def interpretation : Meaning H :=
  letI := (families H).toHOL
  { denote := fun | .const c, _, h => h.symm ▸ supply A c }

private theorem supplied {c : HOL4.Instance (ops O) 0} {r : Input} (hit : Select B c r) :
    HEq (supply A c) (r.2.encode A (eval (.global r.1))) := by
  have ok : ∃ t, Select B c t := ⟨r,hit⟩
  have eq : ok.choose = r := unique ok.choose_spec hit
  unfold supply
  rw [dite_eq_left ok]
  subst r
  exact cast_heq _ _

private theorem declared {r} (x : Declaration B S r)
    (h : (table false).find ((table false).name r.1) r.1.type = some r.1) :
    x.Law A (interpretation A) := by
  have value := supplied A (c := x.const) (r := r) ⟨x.name ▸ h,x.type.symm⟩
  have casted {a b : HOL4.Ty (ops O) 0} (t : HOL4.Term S [] a) (e : a = b) :
      HEq ((e ▸ t : HOL4.Term S [] b).closed ((kernel (interpretation A)).restrict S))
        (t.closed ((kernel (interpretation A)).restrict S)) := by cases e; rfl
  exact eq_of_heq ((casted (.const x.const x.visible) x.type).trans value)

public theorem models : ∃ m : Meaning H, ∀ {xs} (x : Resolved B S xs), x.agrees A m :=
  ⟨interpretation A,fun x r h => declared A (x.imports r h)
    ((Standard.VerifiedTargets.Emitted.read_exact x.decoded).2.2 r.1 (inputs x.code r h))⟩

variable {P : HOL4.Signature (ops O)}

private def valueOf (m : Meaning H) (c : HOL4.Instance (ops O) 0) : HOL4.Value (families H) c.type :=
  @HOL.TermModel.denote _ _ _ m (.const c) _ rfl

private theorem law_iff {r} (x : Declaration B S r) {m n : Meaning H}
    (e : valueOf m x.const = valueOf n x.const) (A : Carriers B H) :
    x.Law A m ↔ x.Law A n := by
  have casted {a b : HOL4.Ty (ops O) 0} (t : HOL4.Term S [] a) (h : a = b)
      (he : t.closed ((kernel m).restrict S) = t.closed ((kernel n).restrict S)) :
      (h ▸ t : HOL4.Term S [] b).closed ((kernel m).restrict S) =
        (h ▸ t : HOL4.Term S [] b).closed ((kernel n).restrict S) := by cases h; exact he
  unfold Declaration.Law Declaration.term
  rw [casted (.const x.const x.visible) x.type e]; rfl

private theorem value_parent {m n : Meaning H}
    (e : (kernel m).restrict P = (kernel n).restrict P)
    {c : HOL4.Instance (ops O) 0} (vis : c.visible P) :
    valueOf m c = valueOf n c := by
  let t := (HOL4.Term.const c vis : HOL4.Term P [] c.type)
  exact eq_of_heq ((congrArg (fun M => HEq (t.closed ((kernel m).restrict P)) (t.closed M)) e).mp .rfl)

variable (P) (m n : Meaning H)

@[instance_reducible] private noncomputable def keep : Meaning H := by
  classical
  letI := (families H).toHOL
  exact { denote := fun
    | .const c, t, h =>
      @HOL.TermModel.denote _ _ _ (if c.visible P then m else n) (.const c) t h }

private theorem restrict_keep : (kernel (keep P m n)).restrict P = (kernel m).restrict P := by
  classical
  unfold HOL4.KernelModel.restrict
  congr 1
  funext q s h σ
  let c : HOL4.Instance (ops O) 0 := ⟨q,s,σ⟩
  change valueOf (if c.visible P then m else n) c = valueOf m c
  rw [ite_eq_left (show c.visible P from h)]

variable {m n P}
public theorem extend_iff (A : Carriers B H) (m : Meaning H) (P : HOL4.Signature (ops O))
    {ι : Type} {xs : ι → Standard.VerifiedTargets.Emitted.Fields} (x : (j : ι) → Resolved B S (xs j)) :
    (∃ n, (kernel n).restrict P = (kernel m).restrict P ∧ ∀ j, (x j).agrees A n) ↔
      ∀ j, (x j).compatible A m P := by
  classical
  constructor
  · rintro ⟨n,hp,hx⟩ j r h hv
    exact (law_iff _ (value_parent hp hv) A).mp (hx j r h)
  · intro ok
    obtain ⟨n,hn⟩ := models (S := S) A
    refine ⟨keep P m n,restrict_keep P m n,fun j r h => ?_⟩
    let u := (x j).imports r h
    by_cases vis : u.const.visible P
    · exact (law_iff _ (value_parent (restrict_keep P m n) vis) A).mpr (ok j r h vis)
    · have e : valueOf (keep P m n) u.const = valueOf n u.const := by
        change valueOf (if u.const.visible P then m else n) u.const = _
        rw [ite_eq_right vis]
      exact (law_iff u e A).mpr (hn (x j) r h)

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Proofs
