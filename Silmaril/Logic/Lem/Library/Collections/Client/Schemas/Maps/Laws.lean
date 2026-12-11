module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Maps.Model

/-! # Pointwise equations of the installed Map operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals Directives

theorem transparent {D : TypeModel} (h : Carriers D) : D = types D :=
  Proofs.transparent h

variable {w : World} (i : Input w) {n d : Nat} {Γ : Ctx n d} {a : Ty n}

theorem transfer {D : TypeModel} (h : w.types = D) (s : Sentence w.frag) :
    s.holds (Development.runtime w) ↔ s.holds ⟨D, w.runtimeAt h⟩ :=
  Proofs.transfer h s

theorem closed {D : TypeModel} (M : @Model D w.frag) (x : Closed w .bool) :
    (formula x).holds ⟨D, M⟩ ↔ @Term.value _ D _ _ M x Fin.elim0 = true :=
  Proofs.closed M x

theorem expand_eval {D : TypeModel} (eq : w.types = D) (t : Surface.Target) (v : Term w.frag Γ a)
    (δ : TyEnv n) (ρ : @Env _ _ D δ Γ) :
    (expand w t v).eval (w.runtimeAt eq) δ ρ = v.eval (w.runtimeAt eq) δ ρ :=
  Proofs.expand_eval eq t v δ ρ

theorem expanded (t : Surface.Target) (s : Sentence w.frag) :
    ({s with body := expand w t s.body} : Sentence _).holds (Development.runtime w) ↔
      s.holds (Development.runtime w) :=
  Proofs.expanded t s

open Library.Standard.Numeral (op publishes) in
theorem numeral {t ss} (d : Standard.Linked t ss)
    (s : Shallow.Value d.development op.key op.scheme) (name : s.key = op.key)
    (live : d.development.files.jobs.any publishes)
    (hd : d.development.world.types = Scalar.types d.prepared.types)
    (lib : Library.Adapter.Imports d.prepared.types d.development.world hd) (k : Nat) :
    letI := Scalar.types d.prepared.types
    Equations.value (.app ((Ref.mk _ s.symbol Fin.elim0).term rfl) ((Scalar.payload k).map lib.scalar.hom)) = k :=
  Proofs.numeral d s name live hd lib k

theorem transported {D E : TypeModel} (e : D = E) (c : Carriers D) (z : Carriers E)
    (t : Surface.Target) (r : Option (Indreln.Source.Adapter.Results D)) (off : Supply D) (o : Op)
    (h : ∃ f, c.mathematical t r off o = some f ∧ Realized o f w.frame) :
    ∃ f, z.mathematical t (e ▸ r) (e ▸ off) o = some f ∧ Realized o f w.frame :=
  Proofs.transported e c z t r off o h

variable {i} {o : Op}

variable (δ : TyEnv n) (ρ : @Env _ _ (types i.base) δ Γ) (x y : Ty n)

theorem specialize (u : Slot i o) {f : o.Value (types i.base)}
    (ok : (carriers i.base).mathematical i.target i.codec i.off o = some f)
    (ty : (ref₂ u.val x y).type = a) :
    letI := types i.base
    HEq (((ref₂ u.val x y).term ty).eval i.model δ ρ)
      (lift o f (fun j => ((ref₂ u.val x y).args j).denote δ)) :=
  Proofs.specialize δ ρ x y u ok ty

theorem empty_eval (u : Slot i .mapEmpty) :
    letI := types i.base
    (empty u.val x y).eval i.model δ ρ = fun _ => Map.empty := by
  exact eq_of_heq (specialize δ ρ x y u (f := ((carriers i.base).executable .hol none .mapEmpty).get rfl) rfl _)

theorem insert_eval (u : Slot i .mapInsert) [dec : DecidableEq (@Val _ (types i.base) δ x)] :
    letI := types i.base
    (insert u.val x y).eval i.model δ ρ = fun _ k v m => Map.insert k v m := by
  rw [Subsingleton.elim dec (fun a b => Classical.propDecidable (a = b))]
  exact eq_of_heq (specialize δ ρ x y u (f := (carriers i.base).mapInsert) rfl _)

theorem domain_eval (u : Slot i .domain) :
    letI := types i.base
    (domain u.val x y).eval i.model δ ρ = fun _ _ m k => (m k).isSome := by
  exact eq_of_heq (specialize δ ρ x y u (f := ((carriers i.base).executable .hol none .domain).get rfl) rfl _)

theorem lookup_eval (u : Slot i .lookup) {r} (hr : i.codec = some r) :
    letI := types i.base
    (lookup u.val x y).eval i.model δ ρ = fun _ k m => r.maybeAt δ y (m k) := by
  exact eq_of_heq (specialize δ ρ x y u (f := (carriers i.base).lookup r) (by rw [hr]; rfl) _)

theorem delete_eval (u : Slot i .delete) [dec : DecidableEq (@Val _ (types i.base) δ x)] :
    letI := types i.base
    (delete u.val x y).eval i.model δ ρ = fun _ k m => Map.delete k m := by
  rw [Subsingleton.elim dec (fun a b => Classical.propDecidable (a = b))]
  exact eq_of_heq (specialize δ ρ x y u (f := (carriers i.base).delete) rfl _)

theorem swap_eval (u : Slot i .deleteSwap) [dec : DecidableEq (@Val _ (types i.base) δ x)] :
    letI := types i.base
    (swap u.val x y).eval i.model δ ρ = fun _ m (k : Val δ x) => Map.delete k m := by
  rw [Subsingleton.elim dec (fun a b => Classical.propDecidable (a = b))]
  exact eq_of_heq (specialize δ ρ x y u (f := (carriers i.base).deleteSwap) rfl _)

theorem graph_eval (u : Slot i .graph) :
    letI := types i.base
    (graph u.val x y).eval i.model δ ρ = fun _ _ _ m => Sets.char (Map.graph m) := by
  exact eq_of_heq (specialize δ ρ x y u (f := (carriers i.base).graph) rfl _)

theorem range_eval (u : Slot i .range) :
    letI := types i.base
    (range u.val x y).eval i.model δ ρ = fun _ _ m => Sets.char (Map.range m) := by
  exact eq_of_heq (specialize δ ρ x y u (f := (carriers i.base).range) rfl _)

theorem image_eval (u : Slot i .map) :
    letI := types i.base
    (image u.val x y).eval i.model δ ρ = fun _ f m => Map.image (fun _ => f) m := by
  exact eq_of_heq (specialize δ ρ x y u (f := ((carriers i.base).executable .hol none .map).get rfl) rfl _)

theorem member_eval (u : Slot i .member) :
    letI := types i.base
    (member u.val x).eval i.model δ ρ = fun _ k s => s k := by
  exact eq_of_heq (specialize δ ρ x x u (f := ((carriers i.base).executable .hol none .member).get rfl) rfl _)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
