module

public import Silmaril.Logic.HOL4.FromLem.Basic.Source

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Basic

open Silmaril.Logic Silmaril.Logic.Lem Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Basic Silmaril.Logic.HOL4.FromLem.Basic.Source
open Lem.Library.Basic (Op structuralSite)
open Lem.Elaboration (Job)
open scoped Lem.Shallow

/-- Tabulate substitutions on the application spine so kernel conversion
compares every actual type argument. Symbol identities are unchanged. -/
private def tabulate {F : Core.Fragment} {n d} : Core.Linked F n d → Core.Linked F n d
  | .global r => .global {r with args := (Vector.ofFn r.args).get}
  | .app f x => .app (tabulate f) (tabulate x)
  | t => t

private theorem tabulate_eq {F : Core.Fragment} {n d} (t : Core.Linked F n d) : tabulate t = t := by
  induction t with
  | global r =>
    have eq : (Vector.ofFn r.args).get = r.args := by funext i; simp [Vector.get]; rfl
    simp [tabulate, eq]
  | app f x hf hx => simp [tabulate, hf, hx]
  | _ => rfl

variable (B : (D : Core.TypeModel) → Elaboration.Basis D) {D : Core.TypeModel}
  (q : @Sugar.Full D _ (B D).reference)

private theorem erased (v : Bool) :
    tabulate (Checked.claim B q v).term.erase = tabulate (expected (Checked.eqRef B q) v).erase := by
  cases v <;> lem_rfl

theorem parsed (v : Bool) : (Checked.claim B q v).term = expected (Checked.eqRef B q) v :=
  Core.Term.erase_injective ((tabulate_eq _).symm.trans ((erased B q v).trans (tabulate_eq _)))

private def publication : Job → Option Elaboration.Publication
  | .install _ _ p => some p
  | _ => none

theorem realized : Op.structural.Realized (Checked.linked B q).development.world.frame := by
  have first : ((Checked.linked B q).development.files.jobs.map publication)[0]? = some (some structuralSite) := by
    lem_rfl
  obtain ⟨j, mem, hp⟩ := List.mem_map.mp (List.mem_of_getElem? first)
  cases j with
  | install s d p =>
    have : p = structuralSite := Option.some.inj hp
    subst p
    exact (Lem.Library.Basic.installed (Checked.linked B q).development
      (fun _ _ h => h.resolve_right fun ⟨_, bad⟩ => bad) mem).2.2
  | definition | claim => cases hp

variable {O : TypeOps} {L : Library O} (K : KernelModel O)
  (h : Product.Laws (K.restrict (Product.sig L)) (.arr .bool .bool) .bool)
  (ν : @HOL.FreeEnv _ K.families.toHOL) (v : Bool)

theorem same_true (δ : Core.TyEnv 2) (f g : (δ 0).carrier → (δ 1).carrier) :
    (Checked.same B q).apply δ f g = true ↔ f = g := by
  rw [Checked.same_eq]
  exact (realized B q).shallow (Checked.eqRef B q) (Checked.eqRef_key B q)
    (fun _ => @Core.Ty.denote _ D δ functionType) f g

theorem function_agrees (M : Model (Product.sig L)) (σ : Fin 2 → Ty O 0) :
    HEq ((functionDecl L).meaning M σ) ((Checked.same B q).apply (params M.families σ)) := by
  let A : Ty O 0 := .arr (σ 0) (σ 1)
  let δ := params M.families σ
  have e : Value M.families A = ((δ 0).carrier → (δ 1).carrier) :=
    congrArg₂ (fun (X Y : Type) => X → Y)
      (pointed_carrier M.families (σ 0)).symm (pointed_carrier M.families (σ 1)).symm
  exact (eqT_heq_iff (Δ := []) M A (@HOL.emptyBoundEnv _ M.families.toHOL)
    e ((Checked.same B q).apply δ)).2 (same_true B q δ)

theorem function_kernel_iff (σ : Fin 2 → Ty O 0) :
    letI := K.families.toHOL
    letI := K.terms
    let d := functionDecl L
    (∃ f, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (d.ref (Γ := []) σ).lower.tm
      (d.scheme.type.subst σ).lower f ∧ HEq f ((Checked.same B q).apply (params K.families σ))) ↔
        (kernelRoom O).Sat (.mk K) (d.equation σ).lower := by
  let _ := K.families.toHOL
  let d := functionDecl L
  have e := function_agrees B q ((K.restrict d.target).reduct d.inclusion) σ
  have eval := Term.eval_lower_iff (d.ref (Γ := []) σ) K ν HOL.emptyBoundEnv
  dsimp only
  apply Iff.trans _ ((sat_lower K (d.equation σ)).trans (d.equation_iff _ σ)).symm
  exact ⟨fun ⟨f, hf, he⟩ => ((eval f).mp hf).trans (eq_of_heq (he.trans e.symm)),
    fun value => ⟨_, (eval _).mpr value, e⟩⟩

include h in
private theorem transfer {r T fs} {b : Elaboration.DevelopmentWith r T fs}
    (ref : Shallow.Value b Op.structural.key Op.structural.scheme) (key : ref.key = Op.structural.key)
    (ok : Op.structural.Realized b.world.frame) :
    letI := K.families.toHOL
    letI := K.terms
    letI := b.world.types
    HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (native L v).lower.tm .boolTy true ↔
      (expected ref v).value b.world.runtime Fin.elim0 = true := by
  have lookup := (congrArg b.world.lookup key.symm).trans ref.found
  have data := b.world.dataLaw (by rw [b.files.extension.rules_eq]; rfl)
  exact pairs_kernel (n := 0) (Δ := []) (Γ := Fin.elim0) (a := .arr .bool .bool) ok lookup data
    (.lam (.var 0)) (.lam (.app (.lam (.var 0)) (.var 0))) (.bool v) (.bool true)
    Fin.elim0 (fun i => i.elim0) K h hol4%[fun x => x] hol4%[fun b => (fun z => z) b]
    (.bool v) (.bool true) ν (@HOL.emptyBoundEnv _ K.families.toHOL) (.refl _) (.refl _) (.refl _) (.refl _)

include h in
theorem linked_kernel :
    letI := K.families.toHOL
    letI := K.terms
    HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (native L v).lower.tm .boolTy (Checked.claim B q v).run := by
  let _ := K.families.toHOL; let _ := K.terms
  have t := transfer K h ν v (Checked.eqRef B q) (Checked.eqRef_key B q) (realized B q)
  have e := (Term.eval_lower_iff (native L v) K ν HOL.emptyBoundEnv true).symm.trans t
  apply (Term.eval_lower_iff (native L v) K ν HOL.emptyBoundEnv _).2
  apply Bool.eq_iff_iff.mpr
  rw [Elaboration.Claim.run, parsed]
  exact e

theorem run_value : (Checked.claim B q v).run = v := by
  let V := Family.supply 0
  let std := (V.standard (T := Core.TypeModel.unit) Fin.elim0).1
  let K := (Product.model std).toKernel
  have h : Product.Laws (K.restrict (Product.sig V.lib)) (.arr .bool .bool) .bool := by
    rw [show K.restrict _ = _ from Model.restrict_toKernel _]
    exact Product.model_laws std _ _
  let _ := K.families.toHOL; let _ := K.terms
  let env := HOL.defaultFreeEnv (Sig := Symbol V.ops)
  have nativeEq := (Term.eval_lower_iff (native V.lib v) K env HOL.emptyBoundEnv _).mp
    (linked_kernel B q K h env v)
  apply Bool.eq_iff_iff.mpr
  erw [← nativeEq, native, Term.denote_eq_iff]
  exact (h.mk_inj (fun b : Bool => b) (fun b => b) v true).trans ⟨And.right, fun e => ⟨rfl, e⟩⟩

theorem entails_iff (sep : L.Separated) :
    (kernelRoom O).Entails {(Product.equations L (.arr .bool .bool) .bool).lower}
      (native L v).lower ↔ (Checked.claim B q v).run = true := by
  let p := Product.equations L (.arr .bool .bool) .bool
  have iff (J : KernelModel O) (sat : (kernelRoom O).Sat (.mk J) p.lower) :
      (kernelRoom O).Sat (.mk J) (native L v).lower ↔ (Checked.claim B q v).run = true := by
    let _ := J.families.toHOL
    have laws := (Product.equations_iff _ _ _).1 ((sat_lower J p).1 sat)
    have e := (Term.eval_lower_iff (native L v) J _ _ _).1 (linked_kernel B q J laws HOL.defaultFreeEnv v)
    exact (sat_lower J _).trans (Iff.of_eq (congrArg (· = true) e))
  constructor
  · intro entail
    obtain ⟨N, ok⟩ := Product.consistent sep
    have sat : (kernelRoom O).Sat (.mk N.toKernel) p.lower := by
      rw [sat_lower, Model.restrict_toKernel]; exact ok _ _
    apply (iff _ sat).mp
    exact entail (.mk N.toKernel) (fun t ht => (Set.mem_singleton_iff.mp ht).symm ▸ sat)
  · intro result J hyp
    exact (iff J.as (hyp p.lower rfl)).mpr result

end Silmaril.Proofs.Logic.HOL4.FromLem.Basic
