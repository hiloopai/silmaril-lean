module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.References
public import Silmaril.Logic.Lem.Numeric.Adapter.Thms
public import Silmaril.Logic.Lem.Numeric.Shallow.Qualified
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Symbolic

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
open Reconstruction.Expression
open Core (Ref Term Model TypeModel TyEnv Val Env)
open Elaboration (Frame Namespace World)
open Classes.Adapter (numeralClass conversion)
open Adapter.Constrained (Needs)

section Dictionaries
open Classes.Reconstruction (Arguments)
variable {F : Core.Fragment} {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n}
  (r : Ref (Classes.source F) n) (eq : r.type = a)
  {bs : Classes.Bindings Γ} {rs : List (Classes.Entry F)} {ops : Core.Hom Core.Data.fragment F}

private def HasArgs (rs : List (Classes.Entry F)) (bs : Classes.Bindings Γ) :
    {a : Core.Ty n} → Term (Classes.source F) Γ a → Prop
  | _, .global u => ∃ ds : Arguments bs u.sym u.args, ∀ i, Classes.Selected rs (ds.tree i)
  | _, _ => True

private theorem hasArgs {src : Term (Classes.source F) Γ a} {t : Term F Γ a}
    (h : Classes.Translates ops rs (Classes.Adapter.keep _) bs src t) : HasArgs rs bs src := by
  cases h with
  | global _ _ _ _ xs h =>
    let tree := fun i => (h i).choose
    have bound i p (hp : p ∈ (tree i).requirements) : (bs p).isSome := by
      have hbuild := Classes.Evidence.build_iff.mpr (h i).choose_spec.2
      have yes := (Classes.Evidence.build_isSome (tree i) bs.env).mp (congrArg Option.isSome hbuild) p hp
      exact Option.isSome_map.symm.trans yes
    exact ⟨⟨tree, bound⟩, fun i => (h i).choose_spec.1⟩
  | var | bool | lam | app => trivial

theorem dictionaries {t : Term F Γ a}
    (h : Classes.Translates ops rs (Classes.Adapter.keep _) bs (r.term eq) t) :
    ∃ ds : Arguments bs r.sym r.args, ∀ i, Classes.Selected rs (ds.tree i) := by
  cases eq
  exact hasArgs h

theorem arguments_meaning (ds : Arguments bs r.sym r.args) (sel : ∀ i, Classes.Selected rs (ds.tree i))
    {T : TypeModel} (M : @Model T F) (δ : TyEnv n) (ρ : Env δ Γ) :
    Classes.Denotes M rs δ (bs.values ρ) (r.term eq) ρ (eq ▸ ds.meaning M δ ρ) := by
  cases eq
  exact ⟨ds.values M δ ρ, fun i => ⟨ds.tree i, sel i, ds.interpret_values M δ ρ i⟩, rfl⟩

end Dictionaries

variable {ns : Namespace} {w : Frame} {s : Signature} {ν : Assignment s.params.sizes.length}
  {ls : Locals s} {T : TypeModel} {X : Forms s.params.types} {p : Surface.Path}

variable (hd : w.types = Vector.types T) (ok : Satisfies s.scheme.ranges ν) (μ : Meanings (Vector.types T) X)

theorem reference {g : Global w.frag s.params.types.length s.scheme.ranges}
    (free : ls.findFinIdx? (fun x => x.1 == p.root.val) = none) (ref : Adapter.Reference w ns p g) :
    Reads w.lookup ns (w.runtimeAt hd) ok (values (ns := ns) hd ok μ) ls (.ident p) g.expr := by
  let _ := Vector.types T
  have fresh : (names ls).finIdxOf? p.root.val = none := by simp only [locals_find, free, Option.map_none]
  let r := g.atSize ν ok
  let Y := profile ns s ν (references w ns s ν X)
  let m : Meanings (Vector.types T) Y := direct ok (values (ns := ns) hd ok μ)
  let R := fun (z : Ref w.frag s.params.types.length) =>
    ∃ t : Tree w.lookup ns s.params.types Y (names ls) (context ν ls) (.ident p) z.type,
      ∀ δ ρ, t.denote (w.runtimeAt hd) δ (m δ) ρ = z.eval (w.runtimeAt hd) δ
  have target : R r.val := by
    cases ref with
    | ordinary τ name found eq =>
      rw [show r.val = _ from eq ν ok]
      exact ⟨.global _ fresh name found, fun _ _ => rfl⟩
    | @numeric k f τ σ name found valid eq =>
      rw [show r.val = _ from eq ν ok]
      have known : Instances.present w k f.profile := ⟨f.hom, found⟩
      let tag := Instances.ref (Γ := context ν ls) _ (valid ν ok) (fun i => (τ i).erase ν) fresh name known
      refine ⟨.form (.inr (.inr (.inl tag))) (fun i => i.elim0), fun δ ρ => ?_⟩
      change (Ref.mk _ ((Instances.inclusion known).val _ (.mk _ (valid ν ok))) (fun i => (τ i).erase ν)).eval (w.runtimeAt hd) δ = _
      rw [Instances.inclusion_eq found known]
      rfl
  obtain ⟨t, ht⟩ := target
  refine ⟨r.property ▸ t, fun δ ρ => ?_⟩
  rw [cast_denote, ht]
  exact eq_of_heq ((eqRec_heq _ _).trans ((cast_heq _ _).trans (r.val.eval_term r.property _ δ ρ).symm))

private theorem number {ps raw k a u} (h : Adapter.Numeral w ns ps raw k a u) :
    ∃ n : Number w ns a, ∀ (D : TypeModel) (eq : w.types = D) δ,
      n.value eq δ k = @Term.value _ D _ _ (w.runtimeAt eq) u δ := by
  cases h with
  | @mk policy base v hr m hd lib ns ps raw k a u _ conv =>
    let _ := Library.Scalar.types base
    obtain ⟨rs, installed, p, selected, law⟩ := conv.denotes (by simp [hr])
    have atPayload (δ : TyEnv ps.length) : ∃ y : Val δ (numeralClass.dict a),
        p.interpret (v.runtimeAt hd) δ (fun _ => none) = some y ∧
          u.value (v.runtimeAt hd) δ = (Classes.Dictionary.get δ y conversion : Nat → Val δ a) k :=
      law δ (fun i => i.elim0)
    let result : Number v.frame ns a := ⟨base, hd, rs, .mk v hr m conv.1.1 installed,
      conv.2.1, p, selected, fun δ => Option.isSome_iff_exists.mpr ⟨_, (atPayload δ).choose_spec.1⟩⟩
    refine ⟨result, fun D eq δ => ?_⟩
    have same : D = Library.Scalar.types base := eq.symm.trans hd
    cases same
    obtain ⟨y, chosen, output⟩ := atPayload δ
    have e : (p.interpret (v.runtimeAt hd) δ (fun _ => none)).get (result.closed δ) = y :=
      Option.some.inj ((Option.some_get _).trans chosen)
    exact (congrArg (fun d => (Classes.Dictionary.get δ d conversion : Nat → Val δ a) k) e).trans output.symm

theorem numeral {raw k a u} (h : Adapter.Lifted w ns ls raw k a u) :
    Reads w.lookup ns (w.runtimeAt hd) ok (values (ns := ns) hd ok μ) ls (.lit (.num raw k)) u := by
  let _ := Vector.types T
  obtain ⟨b, v, valid, atSizes⟩ := h.denotes hd
  obtain ⟨eq, value⟩ := atSizes ν ok
  subst b
  obtain ⟨n, hn⟩ := number valid
  exact ⟨.form (.inr (.inr (.inr (.inl (.numeral n))))) (fun i => i.elim0),
    fun δ ρ => (hn _ hd δ).trans (eq_of_heq (value δ ρ)).symm⟩

variable {v : World} {b : Adapter.Constrained.Scope v} {ds : Needs s}

theorem inserted (types : v.types = Vector.types T)
    (data : letI := Vector.types T; (v.runtimeAt types).reduct v.data = Core.Data.model)
    {a t} (free : ls.findFinIdx? (fun x => x.1 == p.root.val) = none)
    (h : Adapter.Constrained.Inserted b ds ls p a t) :
    Reads v.lookup b.visible (v.runtimeAt types) ok
      (values (ns := b.visible) (w := v.frame) types ok (Methods.value (b := b) (ds := ds) (ok := ok) (v.runtimeAt types))) ls (.ident p) t := by
  let _ := Vector.types T
  cases h with
  | @mk u ts name applied =>
    have fresh : (names ls).finIdxOf? p.root.val = none := by simp only [locals_find, free, Option.map_none]
    let r := u.atSize ν ok
    obtain ⟨args, sel⟩ := dictionaries r.val r.property (applied ν ok)
    let tag := Methods.ref (b := b) (ds := ds) (ok := ok) u args fresh name sel
    refine ⟨.form (.inr (.inr (.inr (.inr tag)))) (fun i => i.elim0), fun δ ρ => ?_⟩
    exact ((applied ν ok).eval_iff data ρ _).mp (arguments_meaning r.val r.property args sel _ δ ρ)

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
