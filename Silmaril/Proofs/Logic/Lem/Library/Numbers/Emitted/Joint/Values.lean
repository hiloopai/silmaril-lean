module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Defs
import Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.Repr

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Proofs
open Core Standard.VerifiedTargets.Emitted
open scoped Shallow
set_option maxRecDepth 8192

section
private local instance : TypeModel := Native.D

private theorem selected {G I} (M : Model G) (r : Ref G 0)
    (h : I.find (I.name r) r.type = some r) :
    lookup I M (I.name r) r.type = some (letI := Native.D; r.eval M Fin.elim0) := by
  unfold lookup
  rw [h]
  simp

public theorem discrete_value {isa} (r : Ref Arithmetic.F 0)
    (hit : (Arithmetic.table isa).find ((Arithmetic.table isa).name r) r.type = some r) :
    value? isa ((Arithmetic.table isa).name r) r.type = some (letI := Native.D; r.eval Arithmetic.model Fin.elim0) := by
  rw [value?, selected Arithmetic.model r hit]; rfl

public theorem projection_value (isa : Bool) :
    ∀ r ∈ (Native.table isa).instances,
      value? isa ((Native.table isa).name r) r.type = some (letI := Native.D; r.eval (Native.model isa 0) Fin.elim0) := by
  cases isa <;> simp only [Native.table,Native.ops,Bool.false_eq_true,↓reduceIte,List.cons_append,
    List.nil_append,List.map_cons,List.map_nil,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals repeat' apply And.intro
  all_goals lem_rfl

public theorem real_value (isa : Bool) :
    ∀ r ∈ (Reals.table isa).instances,
      value? isa ((Reals.table isa).name r) r.type = some (letI := Native.D; r.eval (Reals.model isa) Fin.elim0) := by
  cases isa <;> simp only [Reals.table,Reals.symbols,Arithmetic.tests,Bool.false_eq_true,↓reduceIte,List.cons_append,
    List.nil_append,List.map_cons,List.map_nil,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals repeat' apply And.intro
  all_goals lem_rfl

variable {isa : Bool} {a : Ty 0}

public theorem symbol_unique {s t : Ref F 0} (h : name s = name t) (g : s.type = t.type) : s = t := by
  obtain ⟨_,⟨⟨p,x⟩⟩,σ⟩ := s
  obtain ⟨_,⟨⟨q,y⟩⟩,τ⟩ := t
  change p = q at h
  change x.subst σ = y.subst τ at g
  rw [Reals.closed_type, Reals.closed_type] at g
  subst q; subst y
  cases (show σ = τ from Subsingleton.elim _ _); rfl

private theorem renamed (d : Reader) (r : Ref d.frag 0) :
    name (r.map (d.place isa)) = (d.imports isa).name r := by
  cases d
  · rcases r with ⟨_,⟨⟨_⟩⟩|⟨⟨_⟩⟩,_⟩ <;> rfl
  · rcases r with ⟨_,⟨_⟩,_⟩; rfl
  · rcases r with ⟨_,⟨_⟩,_⟩; rfl

private theorem identified (d : Reader) (r : Ref d.frag 0)
    (hit : (d.imports isa).find ((d.imports isa).name r) r.type = some r) :
    value? isa (name (r.map (d.place isa))) r.type = some (r.eval (d.original isa) Fin.elim0) := by
  rw [renamed]
  have hr := List.mem_of_mem_filter ((((d.imports isa).find_iff _ _).mp hit).symm ▸ List.mem_singleton_self r)
  cases d
  · exact discrete_value r hit
  · exact real_value isa r hr
  · exact projection_value isa r hr

public theorem read_value (p : Row) :
    p.value? isa a = (read (p.reader.imports isa) (p.fields.take 4) a p.fields).map
      (fun t => letI := Native.D; t.value (p.reader.original isa) Fin.elim0) := by
  unfold Row.value? Row.term?
  cases e : read (p.reader.imports isa) (p.fields.take 4) a p.fields with
  | none => rfl
  | some v =>
    let f := p.reader.place isa
    let I : ImportsTable _ := ⟨(p.reader.imports isa).name,Lem.ToHOL.refs v⟩
    let J : ImportsTable F := ⟨name,I.instances.map (Ref.map f)⟩
    let c : I.Placement J := ⟨f,fun _ h => List.mem_map_of_mem h,fun r _ => renamed p.reader r⟩
    have eq : c.Agrees (p.reader.original isa) (model isa) := by
      intro r h
      have w := identified p.reader r ((read_exact e).2.2 r h)
      rw [model,Ground.eval_ofRead]
      exact congrArg (fun z : Option (V r.type) => z.getD (r.type.denote Fin.elim0).point) w
    exact congrArg some (c.value eq v (fun _ h => h))

private theorem spelling (d : Reader) {n} {Γ : Ctx 0 n} (u : Term d.frag Γ a) :
    bodyFieldsAt name (u.map (d.place isa)).erase = bodyFieldsAt (d.imports isa).name u.erase := by
  induction u with
  | global r => simp only [Term.map,Term.erase,bodyFieldsAt,renamed]; rfl
  | var | bool => rfl
  | lam _ h => simp only [Term.map,Term.erase,bodyFieldsAt,h]
  | app _ _ h k => simp only [Term.map,Term.erase,bodyFieldsAt,h,k]

public theorem fields {p : Row} {v} (e : p.term? isa a = some v) :
    p.fields = p.fields.take 4 ++ typeFields a ++ bodyFields ⟨name,[]⟩ v.erase ∧
      ∀ r ∈ Lem.ToHOL.refs v, (value? isa (name r) r.type).isSome := by
  obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp e
  refine ⟨?_,?_⟩
  · unfold bodyFields; rw [spelling]; exact (read_exact h).2.1
  · rw [Lem.ToHOL.refs_map]
    intro _ hr
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hr
    exact Option.isSome_iff_exists.mpr ⟨_,identified _ r ((read_exact h).2.2 r mem)⟩

public theorem source {t ss k p} {d : Standard.Linked t ss} (o : Compared d k p) :
    ∃ q : Shallow.NamedClaim d.development k, p.value? (t == .isabelle) .bool = some q.claim.run := by
  rw [read_value]
  cases o with
  | discrete o => exact ⟨o.named,o.observed⟩
  | real o => exact ⟨o.named,o.observed⟩
  | projection o => exact ⟨o.named,o.observed 0⟩

public theorem open_eq (c : Claim) {xs} (e : Native.readOpen c xs = some (Native.raw c)) :
    (Row.mk .projection xs).value? false openTy = some (c.test 0) := by
  have hd := (read_exact e).1
  rw [read_value]
  change (read (Native.table false) (xs.take 4) openTy xs).map _ = _
  rw [hd, ← Native.readOpen, e]
  exact congrArg some (Native.raw_eq c 0)

public theorem common_inverse (z : Rat) :
    Rational.divide Standard.holNumbers z = Rational.divide Standard.holNumbers (0 : Rat) ↔ z = 0 := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have h := congrFun (congrFun e 1) 0
  simpa only [Standard.holNumbers, Rational.hol_zero, one_mul] using h

end

variable {t ss} {d : Standard.Linked t ss} {b : Reals.Inputs d} {ps : List Row} {k : Elaboration.Key}

private theorem member {α β : Type} {R : α → β → Prop} {ks : List α} {ps : List β} {k}
    (h : List.Forall₂ R ks ps) (hk : k ∈ ks) : ∃ p ∈ ps, R k p := by
  induction h with
  | nil => cases hk
  | cons p _ ih =>
    rcases List.mem_cons.mp hk with rfl | h
    · exact ⟨_,List.mem_cons_self,p⟩
    · obtain ⟨q,hq,e⟩ := ih h
      exact ⟨q,List.mem_cons_of_mem _ hq,e⟩

public theorem check_ordered (ok : check d b ps) :
    (Batch.keys d Batch.numerical).Nodup ∧ List.Forall₂ (Compared d) (Batch.keys d Batch.numerical) ps := by
  obtain ⟨nd,v⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true nd,((compareRows d b _ ps).get v).down⟩

public theorem check_named {p} (ok : check d b ps) (hit : p ∈ ps) :
    ∃ k ∈ Batch.keys d Batch.numerical, ∃ q : Shallow.NamedClaim d.development k,
      Compared d k p ∧ p.value? (t == .isabelle) .bool = some (original q.claim) := by
  obtain ⟨k,hk,o⟩ := member (R := fun p k => Compared d k p) (check_ordered ok).2.flip hit
  obtain ⟨q,h⟩ := source o
  rw [Elaboration.Claim.run_origin] at h
  exact ⟨k,hk,q,o,h⟩

private theorem reads_label {xs c} (x : Paired d c xs) : xs[3]? = some c.label := by
  have h := ((Subject.claim x.named).fields x.read).1
  unfold Subject.header at h
  cases e : d.prepared.rules.target <;> simp only [e, Claim.key] at h <;> try contradiction
  all_goals
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    have l := congrArg (fun ys : Fields => ys[3]?) (Option.some.inj h).symm
    simpa using l

public theorem check_projection {xs c} (ok : check d b ps)
    (hit : Row.mk .projection xs ∈ ps) (label : xs[3]? = some c.label) :
    Nonempty (Paired d c xs) := by
  obtain ⟨_,_,_,h,_⟩ := check_named ok hit
  cases h with
  | @projection j _ x =>
    have e : j.label = c.label := Option.some.inj ((reads_label x).symm.trans label)
    have same : j = c := by cases j <;> cases c <;> simp_all [Claim.label]
    subst j
    exact ⟨x⟩

public theorem covers (ok : check d b ps) {q : Elaboration.Claim d.development.world}
    (hq : q ∈ d.development.claims) (num : Batch.numerical q.key) :
    d.development.claim? q.key = some q ∧ ∃ p ∈ ps, Compared d q.key p := by
  obtain ⟨nd,h⟩ := check_ordered ok
  have keys : q.key ∈ Batch.keys d Batch.numerical :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem hq,num⟩
  exact ⟨Batch.lookup_unique nd hq num,member h keys⟩

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Proofs
