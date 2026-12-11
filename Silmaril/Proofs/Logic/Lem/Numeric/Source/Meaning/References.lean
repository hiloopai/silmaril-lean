module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Occurrence
public import Silmaril.Logic.Lem.Numeric.Adapter.Thms
public import Silmaril.Logic.Lem.Numeric.Shallow.Qualified
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Symbolic
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Varying.Literals

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
open Reconstruction.Expression
open Core (Ref Term Model TypeModel TyEnv Val Env)
open Elaboration (Frame Namespace World)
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

open Varying (Incoming atModel)
variable (hd : w.types = Vector.types T) (ok : Satisfies s.scheme.ranges ν)
  {P : Incoming w → Prop} {μ : Incoming w → Meanings (Vector.types T) X}

theorem reference {g : Global w.frag s.params.types.length s.scheme.ranges}
    (free : ls.findFinIdx? (fun x => x.1 == p.root.val) = none) (ref : Adapter.Reference w ns p g) :
    Varying.Reads hd ns ok P μ ls (.ident p) g.expr := by
  let _ := Vector.types T
  have fresh : (names ls).finIdxOf? p.root.val = none := by simp only [locals_find, free, Option.map_none]
  let r := g.atSize ν ok
  let Y := profile ns s ν (references w ns s ν X)
  let m (M : Incoming w) : Meanings (Vector.types T) Y := direct ok (valuesAt hd M ok (μ M))
  let R := fun (z : Ref w.frag s.params.types.length) =>
    ∃ t : Tree w.lookup ns s.params.types Y (names ls) (context ν ls) (.ident p) z.type,
      ∀ M δ ρ, t.denote (atModel hd M) δ (m M δ) ρ = z.eval (atModel hd M) δ
  have target : R r.val := by
    cases ref with
    | ordinary τ name found eq =>
      rw [show r.val = _ from eq ν ok]
      exact ⟨.global _ fresh name found, fun _ _ _ => rfl⟩
    | numeric τ σ name found valid eq =>
      rw [show r.val = _ from eq ν ok]
      let tag := Varying.occurrence (Γ := context ν ls) fresh name found τ σ ν (valid ν ok)
      exact ⟨.form (.inr (.inr (.inl tag))) (fun i => i.elim0), fun M δ ρ =>
        Varying.occurrence_value fresh name found τ σ ν (valid ν ok) (atModel hd M) δ ρ⟩
  obtain ⟨t, ht⟩ := target
  refine ⟨r.property ▸ t, fun M _ _ δ ρ => ?_⟩
  rw [cast_denote, ht]
  exact eq_of_heq ((eqRec_heq _ _).trans ((cast_heq _ _).trans (r.val.eval_term r.property _ δ ρ).symm))

/-- Recover one direct method node. Other profiles can include it
without replacing the surrounding source tree or copying its proof. -/
theorem of_inserted {v : World} {b : Adapter.Constrained.Scope v} {ds : Adapter.Constrained.Slots s}
    {p a t} (free : ls.findFinIdx? (fun x => x.1 == p.root.val) = none)
    (h : Adapter.Constrained.Inserted b ds ls p a t)
    (ok : Satisfies s.scheme.ranges ν) :
    ∃ op : Methods b ds ν ok (place ν ls (.ident p) a) Fin.elim0,
      ∀ (D : Core.TypeModel) (M : @Core.Model (Vector.types D) v.frag),
        letI := Vector.types D
        M.reduct v.data = Core.Data.model → ∀ δ ρ children,
          Methods.value M δ op children (env ν δ ls ρ) = t.eval M ν ok δ ρ := by
  cases h with
  | @mk u ts name applied =>
    have fresh : (names ls).finIdxOf? p.root.val = none := by simp only [locals_find, free, Option.map_none]
    let r := u.atSize ν ok
    obtain ⟨args, sel⟩ := dictionaries r.val r.property (applied ν ok)
    let tag := Methods.ref (b := b) (ds := ds) (ok := ok) u args fresh name sel
    refine ⟨tag, fun D M data δ ρ _ => ?_⟩
    let _ := Vector.types D
    exact ((applied ν ok).eval_iff data ρ _).mp (arguments_meaning r.val r.property args sel _ δ ρ)

variable {v : World} {b : Adapter.Constrained.Scope v} {ds : Needs s}

theorem inserted (types : v.types = Vector.types T)
    {a t} (free : ls.findFinIdx? (fun x => x.1 == p.root.val) = none)
    (h : Adapter.Constrained.Inserted b ds ls p a t) :
    Varying.Reads (w := v.frame) types b.visible ok (Varying.data v.frame)
      (fun M => Methods.value (b := b) (ds := ds) (ok := ok) (atModel (w := v.frame) types M)) ls (.ident p) t := by
  obtain ⟨op, eq⟩ := of_inserted free h ok
  exact ⟨.form (.inr (.inr (.inr (.inr op)))) (fun i => i.elim0), fun M hm _ δ ρ =>
    eq T _ ((Varying.Proofs.data_at (w := v.frame) types M).mpr hm) δ ρ _⟩

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
