module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Family

import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Family
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.References

/-! # From checked symbolic bodies to the direct meaning of the written source -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning
open Reconstruction.Expression
open Core (TypeModel)
open Elaboration (Frame World Namespace)

variable {w : Frame} {ns : Namespace} {s : Signature} {ls : Locals s}
  {e : Surface.ExprNode} {a k : s.params.Ty} {ν : Assignment s.params.sizes.length}
  {T : TypeModel} {u : Expr w.frag s.scheme.ranges (ctx ls) a}

/-- Recover the exact canonical symbol, admitted assignment and type arguments from a checked call. -/
theorem Instances.of_call {ps xs Γ b} {t : Core.Term w.frag Γ b} (h : Adapter.Call w ns ps xs Γ e t) :
    ∃ tag : Instances (Instances.present w) ns ps ⟨xs, Γ, e, b⟩ Fin.elim0,
      Instances.code tag (fun i => i.elim0) = t :=
  Proofs.of_call h

/-- Justify inserted references and any enabled universal symbol.
Ordinary references, numerals, binders and vectors use the common proof. -/
theorem read_using {gs : Resolution w.frag s} {X : Forms s.params.types}
    (hd : w.types = Vector.types T) (ok : Satisfies s.scheme.ranges ν) (μ : Meanings (Vector.types T) X)
    (global : ∀ p g key, gs.valid p g key → Adapter.Reference w gs.ns p g)
    (nums : ∀ ls raw n a t, gs.numeral ls raw n a t → Adapter.Lifted w gs.ns ls raw n a t)
    (use : ∀ ls p a t, ls.findFinIdx? (fun x => x.1 == p.root.val) = none → gs.inserted ls p a t →
      Reads w.lookup gs.ns (w.runtimeAt hd) ok (values (ns := gs.ns) hd ok μ) ls (.ident p) t)
    (h : LowersIn gs ls e u k)
    (full : ∀ q, gs.full q → Quantifiers.Faithful w.runtime q := by intro _ no; exact False.elim no) :
    Reads w.lookup gs.ns (w.runtimeAt hd) ok (values (ns := gs.ns) hd ok μ) ls e u :=
  Proofs.read_using hd ok μ global nums use full h

/-- Each typed open tree is independent of the ordinary type and local value assignments. -/
theorem read_plain (hd : w.types = Vector.types T) (ok : Satisfies s.scheme.ranges ν)
    (h : LowersIn (Adapter.resolution w ns s) ls e u k) :
    Reads w.lookup ns (w.runtimeAt hd) ok (values (ns := ns) hd ok (fun _ => noForms)) ls e u :=
  Proofs.read_plain hd ok h

variable {rhs : Surface.Expr} {spec : Option (Namespace × Surface.Scheme)}

/-- Recover the entire family, including unsigned forwards. Profile agreement and admission come from the checked body. -/
theorem plain (b : Adapter.Body w ns rhs spec) (hd : w.types = Vector.types T) :
    ∃ t : Plain w ns b.sig, t.source = rhs ∧
      plainValue hd t = b.sig.scheme.denote (w.runtimeAt hd) b.term :=
  Proofs.plain b hd

variable {v : World} {ctx' : Adapter.Constrained.Scope v} {ds : Adapter.Constrained.Needs s}
  {z : Expr v.frag s.scheme.ranges (ctx ls) a}

/-- Characterize the direct method result by the independent class
judgment, including the selected evidence at each implicit argument. -/
theorem Methods.value_iff {ds : Adapter.Constrained.Slots s} {b : Adapter.Constrained.Scope v} {p}
    {u : Adapter.Constrained.Use v.frag s} {ok : Satisfies s.scheme.ranges ν} (args : Forest ds ls u ok) {free refers sel} (M : @Core.Model T v.frag)
    (δ : Core.TyEnv s.params.types.length) (ρ : @Core.Env _ _ T δ (ctx ls ν)) (y : @Core.Val _ T δ (u.type.erase ν)) :
    letI := T
    let tag := Methods.ref (b := b) (ds := ds) (ls := ls) (p := p) (ok := ok) u args free refers sel
    Invokes b ds ls u ok M δ ρ y ↔
      y = Methods.value M δ tag (fun i => i.elim0) (env ν δ ls ρ) := by
  let r := u.atSize ν ok
  have h := Proofs.arguments_meaning r.val r.property args sel M δ ρ
  exact ⟨fun hy => Classes.Denotes.unique hy h, fun eq => eq.symm ▸ h⟩

/-- Recover one direct method node. Other profiles can include it
without replacing the surrounding source tree or copying its proof. -/
theorem Methods.of_inserted {v : World} {b : Adapter.Constrained.Scope v} {ds : Adapter.Constrained.Slots s}
    {p a t} (free : ls.findFinIdx? (fun x => x.1 == p.root.val) = none)
    (h : Adapter.Constrained.Inserted b ds ls p a t)
    (ok : Satisfies s.scheme.ranges ν) :
    ∃ op : Methods b ds ν ok (place ν ls (.ident p) a) Fin.elim0,
      ∀ (D : Core.TypeModel) (M : @Core.Model (Vector.types D) v.frag),
        letI := Vector.types D
        M.reduct v.data = Core.Data.model → ∀ δ ρ children,
          Methods.value M δ op children (env ν δ ls ρ) = t.eval M ν ok δ ρ :=
  Proofs.of_inserted free h ok

/-- Selected class uses have values in every environment. Only the data operations need a model law. -/
theorem read_qualified (hd : v.types = Vector.types T)
    (data : letI := Vector.types T; (v.runtimeAt hd).reduct v.data = Core.Data.model)
    (ok : Satisfies s.scheme.ranges ν) (h : LowersIn (Adapter.Constrained.resolution ctx' ds) ls e z k) :
    Reads v.lookup ctx'.visible (v.runtimeAt hd) ok
      (values (w := v.frame) (ns := ctx'.visible) hd ok
        (Methods.value (b := ctx') (ds := ds) (ok := ok) (v.runtimeAt hd))) ls e z :=
  Proofs.read_qualified hd data ok h

variable {i : Adapter.Constrained.Site v} {scope : Elaboration.Scope} {x : String}

/-- No dictionary argument is fixed here. The preceding world supplies the required data law. -/
theorem qualified (b : Adapter.Constrained.Body i scope x rhs) (hd : v.types = Vector.types T) :
    letI := Vector.types T
    ∃ t : Qualified b.scope b.sig, t.source = rhs ∧
      qualifiedValue hd t =
        b.sig.uncurry (b.sig.lower.scheme.denote (v.runtimeAt hd) b.term) :=
  Proofs.qualified b hd

end Silmaril.Logic.Lem.Numeric.Source.Meaning
