module

public import Silmaril.Logic.Lem.Standard.Denotation.Defs
public import Silmaril.Logic.Lem.Development.Coverage.Thms
import Silmaril.Logic.Lem.Classes.Interpretation.Thms
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Admission
import Silmaril.Logic.HOLLight.Semantics.TypeSubstitution

namespace Silmaril.Logic.Lem.Standard.Denotation.Proofs
open Core Elaboration CrossTarget.Scheduled Indreln.Binders

variable {t : Surface.Target} {ss : Sources} {d : CrossTarget.Spine t ss}
  {k : Key} {a : Origin d k} {x : Input a}

public theorem inserted {w : World} {B : Classes.Backend w.frag} {q : Classes.Qualified}
    {src : Body (Classes.source w.frag) q.plain} {u : Term w.frag q.ctx q.plain.body}
    (ins : Classes.Adapter.Inserts B q src u) (hd : B.data = w.data)
    (M : Interpretation w.frag) (data : HasData w M)
    (δ : TyEnv q.plain.arity) (ds : @Env _ _ M.types δ (q.domains Ty.param)) (y : @Val _ M.types δ q.plain.body) :
    letI := M.types
    Classes.Denotes M.terms B.instances δ (q.arguments ds) src (fun i => i.elim0) y ↔
      y = u.eval M.terms δ (extend (fun i => i.elim0) ds) := by
  let _ := M.types
  let ρ : Env δ q.ctx := extend (fun i => i.elim0) ds
  have empty : (outer Fin.elim0 (q.domains Ty.param)).pull ρ = (fun i => i.elim0) :=
    funext fun i => i.elim0
  have h := ins.2.eval_iff (M := M.terms) (hd.symm ▸ data) ρ y
  rw [empty] at h
  exact h

public theorem reading {fuel} (r : Reading x a.site.before a.site.rules a.site.types fuel) :
    ∃ src : RHS x r.mixed, ∀ (M : Interpretation a.site.before.frag), HasData a.site.before M →
      letI := M.types
      ∀ δ ds v, src.denotes M.terms δ ds v ↔
        v = Curried.uncurry δ (a.q.domains Ty.param) a.q.plain.body (r.term.value M.terms δ) ds := by
  obtain ⟨m, term, h⟩ := r
  cases h with
  | direct h _ =>
    obtain ⟨B, src, u, data, table, _, adm, insertion, body⟩ := h
    refine ⟨.direct B src table adm, fun M hm δ ds v => ?_⟩
    let _ := M.types
    have law := inserted insertion data M hm δ ds v
    have eq := congrArg (fun b : Body _ a.q.lower =>
      Curried.uncurry δ (a.q.domains Ty.param) a.q.plain.body (b.value M.terms δ) ds) body
    have hv := (Classes.eval_abstractArgs M.terms δ u (fun i => i.elim0) ds).symm.trans eq
    exact law.trans ⟨fun h => h.trans hv, fun h => h.trans hv.symm⟩
  | mixed h _ _ _ =>
    refine ⟨.mixed _ _ h.1 h.2, fun M _ δ ds v => ?_⟩
    let _ := M.types
    exact (Classes.eval_abstractArgs M.terms δ _ _ ds).symm ▸ Iff.rfl

public theorem qualified (o : Original a) :
    ∃ r : RHS o.source o.body.mixed,
      ∀ (P : Development.InstallPolicy) C (N : (Development.linked d.development P C).Model),
        HasData d.world N.val → r.Agrees N.val := by
  obtain ⟨r, hr⟩ := reading o.body
  refine ⟨r, fun P C N data => ?_⟩
  let _ := N.val.types
  let ext := d.development.files.extension
  have eq := stored P ext C (k := k) rfl a.lookup o.survives N.property
  have value : N.val.terms _ a.final = o.body.term.value (N.val.terms.reduct a.site.through.hom) := by
    rw [eq]
    exact funext fun δ => Term.eval_map _ _ δ _ _
  have h := hr (N.val.reduct a.site.through.hom) ((data_iff _ _).mpr data)
  unfold RHS.Agrees
  rw [value]
  exact h

open Development in
public theorem expand (d : CrossTarget.Spine t ss) (P : InstallPolicy) (C : Contract (World.start d.policy d.types).frag)
    (M : (Development.Signature.mk _ C).Model) (data : HasData (World.start d.policy d.types) M.val) :
    M.val ∈ canExtend P d.development.files.extension Set.univ ↔
      ∃ N : (linked d.development P C).Model, N.val.reduct d.development.files.extension.hom = M.val ∧
        ∀ k (a : Origin d k) (o : Original a), ∃ r : RHS o.source o.body.mixed, r.Agrees N.val := by
  let e := d.development.files.extension
  have iff := canExtend_image P e C Set.univ
  rw [Set.inter_univ] at iff
  constructor
  · intro live
    obtain ⟨N, hn, eq⟩ := (Set.ext_iff.mp iff _).mpr ⟨M.property, live⟩
    refine ⟨⟨N, hn⟩, eq, fun _ _ o => ?_⟩
    obtain ⟨r, h⟩ := qualified o
    exact ⟨r, h P C ⟨N, hn⟩ ((data_iff e N).mp (eq.symm ▸ data))⟩
  · rintro ⟨N, eq, _⟩
    exact ((Set.ext_iff.mp iff _).mp ⟨N.val, N.property, eq⟩).2

variable {D : TypeModel} {n l k : Nat} {δ : TyEnv n} {η : TyEnv l}

private theorem arrows {as : Ctx n k} {bs : Ctx l k} {u : Ty n} {v : Ty l}
    (arg : ∀ i, Val δ (as i) = Val η (bs i)) (res : Val δ u = Val η v) :
    Val δ (Ty.arrows as u) = Val η (Ty.arrows bs v) := by
  induction k with
  | zero => exact res
  | succ k ih =>
    exact congrArg₂ (fun A B : Type => A → B) (arg 0) (ih (fun i => arg i.succ))

private theorem uncurry {as : Ctx n k} {bs : Ctx l k} {u : Ty n} {v : Ty l}
    (arg : ∀ i, Val δ (as i) = Val η (bs i)) (res : Val δ u = Val η v)
    {f : Val δ (Ty.arrows as u)} {g : Val η (Ty.arrows bs v)} (fg : HEq f g)
    {xs : Env δ as} {ys : Env η bs} (xy : ∀ i, HEq (xs i) (ys i)) :
    HEq (Curried.uncurry δ as u f xs) (Curried.uncurry η bs v g ys) := by
  induction k with
  | zero => exact fg
  | succ k ih =>
    exact ih (fun i => arg i.succ)
      (HOLLight.TypeSubstitution.heq_apply (arg 0) (arrows (fun i => arg i.succ) res) fg (xy 0))
      (fun i => xy i.succ)

public theorem invoke {F : Fragment} (q : Classes.Qualified) (M : Model F) (c : F.Const q.lower)
    (σ : Fin q.plain.arity → Ty n) (δ : TyEnv n) (ds : Env δ (q.domains σ)) :
    atScheme q.plain.body σ δ (q.invoke M δ c σ ds) =
      Curried.uncurry (fun i => (σ i).denote δ) (q.domains Ty.param) q.plain.body
        (M _ c (fun i => (σ i).denote δ)) (arguments q σ δ ds) := by
  apply eq_of_heq
  refine (cast_heq _ _).trans (uncurry ?_ ?_ ?_ ?_)
  · intro i
    rw [← domain_subst]
    exact congrArg HOL.Pointed.carrier (Ty.denote_subst ..)
  · exact congrArg HOL.Pointed.carrier (Ty.denote_subst ..)
  · exact (eqRec_heq _ _).trans (cast_heq _ _)
  · exact fun i => ((cast_heq _ _).trans (eqRec_heq _ _)).symm

end Silmaril.Logic.Lem.Standard.Denotation.Proofs
