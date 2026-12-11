module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Order
import Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs
import all Init.Data.Repr

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic.Proofs

open Core Elaboration
open Indreln.Binders (global)
open scoped Shallow
open Standard.VerifiedTargets

variable {t ss} {d : Standard.Linked t ss} {k : Domain} {alt : Bool}
  (r : Scalar.Comparison)

private theorem changeTypes {w : World} {A B : TypeModel} (e : w.types = A) (f : w.types = B)
    {a} (u : Closed w.frag a) :
    HEq (@Term.value _ A _ _ (w.runtimeAt e) u Fin.elim0)
      (@Term.value _ B _ _ (w.runtimeAt f) u Fin.elim0) := by
  cases e; cases f; rfl

private theorem scalar (o : Scalar.External) (sym : d.development.world.frag.Const o.scheme)
    (found : d.development.world.lookup o.key = some ⟨_, sym⟩) (job : Agreement.provided d o.key) :
    HEq (Source.eval d (global sym)) (o.meaning d.prepared.types Fin.elim0) := by
  obtain ⟨hd, c, hc, hv⟩ := Agreement.scalar d o job
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (found.symm.trans hc))).2
  let _ := Scalar.types d.prepared.types
  let M := d.development.world.runtimeAt hd
  have hr := (Ref.mk o.scheme sym Ty.param).eval_term (o.ty.subst_id) M Fin.elim0 (Γ := Fin.elim0) (fun i => i.elim0)
  have h (δ : TyEnv 0) : HEq (o.meaning d.prepared.types δ) (o.meaning d.prepared.types Fin.elim0) := by
    cases show δ = Fin.elim0 from funext fun i => i.elim0; rfl
  exact (changeTypes (Source.types d) hd (global sym)).trans (hr.trans ((heq_of_eq (hv _)).trans (h _)))

private abbrev numeric (d : Standard.Linked t ss) (k : Domain) (alt : Bool) (r : Scalar.Comparison) :
    Op (Source.D d) :=
  ⟨"Num", k.prefix alt ++ r.suffix, comparison (srcTy k alt),
    fun x y => k.test r ((Kind.num k).view alt d.prepared.types x) ((Kind.num k).view alt d.prepared.types y)⟩

private theorem lookup (on : t = .hol ∨ t = .isabelle)
    (cat : k = .rationals ∨ k = .int32 ∨ k = .int64) :
    let op := numeric d k alt (sourceDirection t k r).1
    d.prepared.numbers.lookup op.key = some op := by
  rcases on with rfl | rfl <;> rcases cat with rfl | rfl | rfl <;> cases r <;> cases alt <;> lem_rfl

private theorem primitive (on : t = .hol ∨ t = .isabelle)
    (cat : k = .rationals ∨ k = .int32 ∨ k = .int64) (m : Method d k alt r) :
    Source.eval d (global m.sym) = (numeric d k alt (sourceDirection t k r).1).value := by
  let o := numeric d k alt (sourceDirection t k r).1
  obtain ⟨_, c, hc, hv⟩ := Agreement.installed d m.job (lookup r on cat)
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (m.found.symm.trans hc))).2
  let _ := Source.D d
  let M := d.development.world.runtimeAt (Source.types d)
  have hr := (Ref.mk o.scheme m.sym Ty.param).eval_term o.ty.subst_id M Fin.elim0 (Γ := Fin.elim0) (fun i => i.elim0)
  have h (δ) : HEq (o.run δ) o.value := by
    unfold Op.run atEnv; exact cast_heq _ _
  exact eq_of_heq (hr.trans ((heq_of_eq (hv _)).trans (h _)))

private theorem wordGT {n} (x y : BitVec n) :
    Scalar.Comparison.gt.eval y.toInt x.toInt = Scalar.Comparison.lt.eval x.toInt y.toInt := by rfl
private theorem wordGE {n} (x y : BitVec n) :
    Scalar.Comparison.ge.eval y.toInt x.toInt = Scalar.Comparison.le.eval x.toInt y.toInt := by rfl

private theorem gt (x y : (Kind.num k).carrier) : k.test .gt y x = k.test .lt x y := by
  cases k <;> first | exact wordGT x y | rfl
private theorem ge (x y : (Kind.num k).carrier) : k.test .ge y x = k.test .le x y := by
  cases k <;> first | exact wordGE x y | rfl
private theorem flip (isa : Bool) (x y : (Kind.num k).carrier) :
    k.test r (if (direction isa r).2 then y else x) (if (direction isa r).2 then x else y) =
      k.test (direction isa r).1 x y := by
  cases isa <;> cases r <;> first | rfl | exact gt x y | exact ge x y

private theorem catalogued (on : t = .hol ∨ t = .isabelle)
    (cat : k = .rationals ∨ k = .int32 ∨ k = .int64) (m : Method d k alt r) :
    Source.eval d m.term = (numeric d k alt r).value := by
  have h := primitive r on cat m
  unfold Method.term
  rw [apply_ite (Source.eval d)]
  change (if (sourceDirection t k r).2 then fun x y => Source.eval d (global m.sym) y x
    else Source.eval d (global m.sym)) = _
  rw [h]
  unfold sourceDirection
  cases k.fixed
  · rfl
  · cases (t == .isabelle) <;> cases r <;> first | rfl |
      exact funext fun x => funext fun y => (gt (k := k) _ _).symm |
      exact funext fun x => funext fun y => (ge (k := k) _ _).symm

private theorem symbol (on : t = .hol ∨ t = .isabelle) (m : Method d k alt r) :
    Source.eval d m.term = (numeric d k alt r).value := by
  cases k
  · cases alt
    · exact eq_of_heq (scalar (.comparison .nat r) m.sym m.found m.job)
    · exact eq_of_heq (scalar (.comparison .natural r) m.sym m.found m.job)
  · cases alt
    · exact eq_of_heq (scalar (.comparison .integer r) m.sym m.found m.job)
    · exact eq_of_heq (scalar (.comparison .int r) m.sym m.found m.job)
  · exact catalogued r on (.inl rfl) m
  · exact catalogued r on (.inr (.inl rfl)) m
  · exact catalogued r on (.inr (.inr rfl)) m

private theorem data {w : World} {T} (h : w.types = T) (hw : w.rules.isSome) :
    @Model.reduct T _ _ w.data (w.runtimeAt h) = @Data.model T := by
  cases h; exact w.dataLaw hw

public theorem selected (on : t = .hol ∨ t = .isabelle) (L : Dictionary d k alt) :
    Source.eval d (L.op r) =
      fun x y => k.test r ((Kind.num k).view alt d.prepared.types x) ((Kind.num k).view alt d.prepared.types y) := by
  let _ := Source.D d
  have hw : d.development.world.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  have h := Classes.Dictionary.project_pack _ Fin.elim0 (fun i => i.elim0) _ (data (Source.types d) hw)
    L.fields (position r).succ
  have e : L.fields (position r).succ = (L.methods r).term := by cases r <;> rfl
  rw [e] at h
  exact h.trans (symbol r on (L.methods r))

public theorem matches_eval {a} {u v : Closed d.development.world.frag a}
    (ok : (matches? (d := d) u v).isSome) : Source.eval d u = Source.eval d v := by
  let w := d.development.world
  let _ := w.types
  have hh := congrFun (((matches? (d := d) u v).get ok).down w.types w.runtime) Fin.elim0
  have oe (x : Closed w.frag a) := unfold_eval d.development.files.extension
    (Development.adaptedModel d.development).property (retain t) x Fin.elim0 (fun i => i.elim0)
  have raw := ((oe u).symm.trans hh).trans (oe v)
  exact eq_of_heq ((changeTypes (Source.types d) rfl u).trans ((heq_of_eq raw).trans (changeTypes rfl (Source.types d) v)))

private theorem negate (neg : Bool) (u : Closed d.development.world.frag .bool) :
    Source.eval d (sourceNeg (d := d) neg u) = Bool.xor neg (Source.eval d u) := by
  let _ := Source.D d
  have hw : d.development.world.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  have h := Term.eval_map d.development.world.data (d.development.world.runtimeAt (Source.types d))
    Fin.elim0 (Data.cond (Γ := Fin.elim0) .bool) (fun i => i.elim0)
  rw [data (Source.types d) hw] at h
  let x : Bool := Source.eval d u
  cases neg
  · change x = Bool.xor false x
    cases x <;> rfl
  · change Source.eval d ((Data.cond .bool).map d.development.world.data) x false true = Bool.xor true x
    change Source.eval d ((Data.cond .bool).map d.development.world.data) = _ at h
    rw [h]
    cases x <;> rfl

private theorem native_neg (n : Bool) (v : Closed F .bool) :
    eval (nativeNeg n v) = Bool.xor n (eval v) := by
  let b : Bool := eval v
  cases n
  · change b = Bool.xor false b; cases b <;> rfl
  · change Bool.not b = Bool.xor true b; cases b <;> rfl

private theorem native_test {v : Closed F .bool} (a : Operands (Kind.num k).ty v)
    (h : a.op = head (.test k r)) :
    eval v = k.test r (eval a.lhs) (eval a.rhs) := by
  have e := congrArg (@eval .bool) a.form
  change eval v = eval a.op (eval a.lhs) (eval a.rhs) at e
  rw [h] at e
  cases k <;> exact e

public theorem ordered {key q u} (s : Ordered (key := key) d q u) : eval u = q.claim.run := by
  have raw : q.claim.run = Source.eval d q.claim.term :=
    eq_of_heq (changeTypes rfl (Source.types d) q.claim.term)
  let _ := Source.D d
  have he := (Directives.Linker.eval_beta (d.development.world.runtimeAt (Source.types d))
    Fin.elim0 (fun i => i.elim0) q.claim.term).symm
  rw [s.split] at he
  have h := (raw.trans he).trans (negate s.neg s.src)
  rw [s.operands.form] at h
  change q.claim.run = Bool.xor s.neg
    (Source.eval d s.operands.op (Source.eval d s.operands.lhs) (Source.eval d s.operands.rhs)) at h
  rw [matches_eval s.source, selected s.test s.on] at h
  dsimp only at h
  rw [s.left, s.right, apply_ite (@eval _), apply_ite (@eval _)] at h
  erw [flip s.test (t == .isabelle) (k := s.kind)] at h
  have e := ((congrArg (@eval .bool) s.wrapper).trans (native_neg s.neg s.body)).trans
    (congrArg (Bool.xor s.neg) (native_test _ s.args s.op))
  exact e.trans h.symm

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic.Proofs
