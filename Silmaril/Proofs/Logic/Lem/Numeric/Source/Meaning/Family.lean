module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Family
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Thms
public import Silmaril.Logic.Lem.Numeric.Shallow.Forward

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
open Reconstruction.Expression
open Core (TypeModel)
open Elaboration (Frame World Namespace)

variable {w : Frame} {ns : Namespace} {s : Signature} {ls : Locals s}
  {e : Surface.ExprNode} {a k : s.params.Ty} {ν : Assignment s.params.sizes.length}
  {T : TypeModel} {u : Expr w.frag s.scheme.ranges (ctx ls) a}

theorem of_call {ps xs Γ b} {t : Core.Term w.frag Γ b} (h : Adapter.Call w ns ps xs Γ e t) :
    ∃ tag : Instances (Instances.present w) ns ps ⟨xs, Γ, e, b⟩ Fin.elim0,
      Instances.code tag (fun i => i.elim0) = t := by
  cases h with
  | @instanceOf p x f ν ok τ free name found =>
    have present : Instances.present w x f.profile := ⟨f.hom, found⟩
    refine ⟨.ref ν ok τ free name present, ?_⟩
    simp only [Instances.code]
    rw [Instances.inclusion_eq found present]
    rfl

theorem read_using {gs : Resolution w.frag s} {X : Forms s.params.types}
    (hd : w.types = Vector.types T) (ok : Satisfies s.scheme.ranges ν) (μ : Meanings (Vector.types T) X)
    (global : ∀ p g key, gs.valid p g key → Adapter.Reference w gs.ns p g)
    (nums : ∀ ls raw n a t, gs.numeral ls raw n a t → Adapter.Lifted w gs.ns ls raw n a t)
    (use : ∀ ls p a t, ls.findFinIdx? (fun x => x.1 == p.root.val) = none → gs.inserted ls p a t →
      Reads w.lookup gs.ns (w.runtimeAt hd) ok (values (ns := gs.ns) hd ok μ) ls (.ident p) t)
    (full : ∀ q, gs.full q → Quantifiers.Faithful w.runtime q)
    (h : LowersIn gs ls e u k) :
    Reads w.lookup gs.ns (w.runtimeAt hd) ok (values (ns := gs.ns) hd ok μ) ls e u := by
  have reading := Varying.read_using (hd := hd) (ok := ok) (P := fun M => M = w.runtime)
    (μ := fun _ => μ) global nums (fun xs p a t free valid => by
      obtain ⟨r, hr⟩ := use xs p a t free valid
      exact ⟨r, fun M eq _ => by subst M; exact hr⟩) h full
  exact reading.at w.runtime rfl (Varying.runtime_payloads ν ok u)

theorem read_plain (hd : w.types = Vector.types T) (ok : Satisfies s.scheme.ranges ν)
    (h : LowersIn (Adapter.resolution w ns s) ls e u k) :
    Reads w.lookup ns (w.runtimeAt hd) ok (values (ns := ns) hd ok (fun _ => noForms)) ls e u :=
  (Varying.read_plain hd ok h).at w.runtime trivial (Varying.runtime_payloads ν ok u)

variable {rhs : Surface.Expr} {spec : Option (Namespace × Surface.Scheme)}

theorem plain (b : Adapter.Body w ns rhs spec) (hd : w.types = Vector.types T) :
    ∃ t : Plain w ns b.sig, t.source = rhs ∧
      plainValue hd t = b.sig.scheme.denote (w.runtimeAt hd) b.term := by
  let _ := Vector.types T
  rcases b.lowers with ⟨_, _, h⟩ | ⟨_, f, ref⟩
  · let trees := fun ν ok => (read_plain hd (ν := ν) ok h).choose
    refine ⟨⟨rhs, b.inhabited, trees⟩, rfl, ?_⟩
    funext ν ok δ
    exact congrArg _ ((read_plain hd ok h).choose_spec δ (fun i => i.elim0))
  · refine ⟨⟨rhs, b.inhabited, fun _ _ =>
      .form (.inr (.inr (.inr (.inl (.forward f))))) (fun i => i.elim0)⟩, rfl, ?_⟩
    rw [ref, f.denote]
    rfl

variable {v : World} {ctx' : Adapter.Constrained.Scope v} {ds : Adapter.Constrained.Needs s}
  {z : Expr v.frag s.scheme.ranges (ctx ls) a}

theorem read_qualified (hd : v.types = Vector.types T)
    (data : letI := Vector.types T; (v.runtimeAt hd).reduct v.data = Core.Data.model)
    (ok : Satisfies s.scheme.ranges ν) (h : LowersIn (Adapter.Constrained.resolution ctx' ds) ls e z k) :
    Reads v.lookup ctx'.visible (v.runtimeAt hd) ok
      (values (w := v.frame) (ns := ctx'.visible) hd ok
        (Methods.value (b := ctx') (ds := ds) (ok := ok) (v.runtimeAt hd))) ls e z :=
  (Varying.read_qualified hd ok h).at v.runtime ((Varying.data_at (w := v.frame) hd _).mp data)
    (Varying.runtime_payloads (w := v.frame) ν ok z)

variable {i : Adapter.Constrained.Site v} {scope : Elaboration.Scope} {x : String}

theorem qualified (b : Adapter.Constrained.Body i scope x rhs) (hd : v.types = Vector.types T) :
    letI := Vector.types T
    ∃ t : Qualified b.scope b.sig, t.source = rhs ∧
      qualifiedValue hd t =
        b.sig.uncurry (b.sig.lower.scheme.denote (v.runtimeAt hd) b.term) := by
  let _ := Vector.types T
  have data := qualifiedData i hd
  let trees := fun ν ok => (read_qualified hd data (ν := ν) ok b.checked.lowers).choose
  refine ⟨⟨rhs, b.inhabited, trees⟩, rfl, ?_⟩
  rw [b.uncurry_denote]
  funext ν ok δ args
  exact congrArg (cast (congrArg HOL.Pointed.carrier (b.sig.plain.scheme.body.denote_erase ν δ)))
    ((read_qualified hd data ok b.checked.lowers).choose_spec δ
      (Adapter.Constrained.supply ν δ [] (fun j => j.elim0) b.sig.needs args))

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
