module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Equations
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Install
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Equations

/-! # Ordered equations for one entire public interpretation -/

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered
open Core
open Pattern.Expression (pack)
open Numeric.Source.Meaning.Varying (Incoming atModel data payloads)

variable {k : Nat} {qualified : Bool} {h : Header k qualified} {w notes s P bs} {T : TypeModel}

theorem Matrix.eval_emitted (m : Matrix (h := h) w notes s P bs) (hd : w.types = Numeric.Vector.types T)
    (M : Incoming w.frame) (base : data w.frame M) (V : Hom Numeric.Vector.fragment w.frag)
    (faithful : @Model.reduct (Numeric.Vector.types T) _ _ V (atModel (w := w.frame) hd M) = Numeric.Vector.model T)
    (v : h.Index) (δ : TyEnv h.params.types.length) (i j)
    (inputs : payloads w.frame M v.val v.property (m.rhs i j).checked.term) :
    letI := w.types
    (m.emitted V v i j).eval M δ = m.answer v i j hd M δ :=
  Proofs.emitted m hd M base V faithful v δ i j inputs

variable (o : Group h w notes s P) (hd : w.types = Numeric.Vector.types T)
    (V : Hom Numeric.Vector.fragment w.frag)
    (faithful : @Model.reduct (Numeric.Vector.types T) _ _ V (w.runtimeAt hd) = Numeric.Vector.model T)
    (v : h.Index) (δ : TyEnv h.params.types.length) (f g : @Table w.types _ _ (h.sig v) δ Id)
    (i : Fin k) (ds : @Env _ _ w.types δ (h.domains i v)) (xs : @Env _ _ w.types δ (Inputs o v i))

include o in
theorem key_injective : Function.Injective (fun d => (h.need i d).key) := by
  obtain ⟨_, _, _, _, sig, _⟩ := (matrix o).signed i
  exact h.key_injective i sig.2.2

theorem pick_self (d) : (o.route i i).pick d = d :=
  key_injective o i ((o.route i i).nominal d)

theorem pick_comp (j l) (d) : (o.route i j).pick ((o.route j l).pick d) = (o.route i l).pick d :=
  h.route_comp i _ _ _ (key_injective o i) d

include faithful in
theorem hit {j σ} (ok : letI := w.types; ((matrix o).arms v i).Priority δ (peers o v δ f i ds)
    (pack δ (Inputs o v i) xs) j σ) :
    letI := w.types
    observed o v δ (step (o.bodies V v) w.runtime δ f) i ds xs =
      (matrix o).answer v i j hd w.runtime δ (Pattern.Source.toScope (Pattern.Linker.scope _).property δ σ) :=
  (Proofs.value o hd V faithful v δ f i ds xs).trans (((matrix o).arms v i).select_eq ok _ _)

include faithful in
theorem miss (no : letI := w.types; ¬ ((matrix o).arms v i).Hits δ (peers o v δ f i ds)
    (pack δ (Inputs o v i) xs)) :
    letI := w.types
    (∃ r base, w.rules = some r ∧ (Pattern.Partial.Parameter.rules P base).Included r) ∧
    observed o v δ (step (o.bodies V v) w.runtime δ f) i ds xs =
      (((matrix o).layout.result i).erase v.val |>.denote δ).point :=
  ⟨(matrix o).covers.resolve_left (fun full => no (full v i δ _ _)),
   (Proofs.value o hd V faithful v δ f i ds xs).trans (((matrix o).arms v i).select_miss no _ _)⟩

include faithful in
theorem unfolds_iff : letI := w.types
    Unfolds o hd v δ f g ↔ step (o.bodies V v) w.runtime δ f = g :=
  Proofs.unfolds o hd V faithful v δ f g

include faithful in
theorem solves_iff (Y : @Model w.types h.fragment) :
    Solves o hd Y ↔ o.solutions V ⟨w.types, w.runtime⟩ Y := by
  let _ := w.types; unfold Solves Origin.solutions Family.solutions
  simp only [h.table_eq]
  exact forall_congr' fun v => forall_congr' fun δ => unfolds_iff o hd V faithful v δ _ _

include faithful in
/-- A single candidate for all widths. No implementation is needed. -/
theorem targets_iff (Y : @Model w.types h.fragment) : letI := w.types
    ClosedTargets (o.sides V) (w.runtime.sum Y) ↔ Solves o hd Y :=
  letI := w.types
  (o.targets_iff V _).trans (solves_iff o hd V faithful Y).symm

include faithful in
/-- Reflect as well as preserve the source predicates along an arbitrary
link which recovers the lexical interpretation. -/
theorem portable {F : Fragment} (ι : Hom (w.frag.sum h.fragment) F) (N : @Model w.types F)
    (old : letI := w.types; (N.reduct ι).reduct Hom.left = w.runtime) :
    letI := w.types
    ClosedTargets (fun j => (((o.sides V j).1.map ι), ((o.sides V j).2.map ι))) N ↔
      Solves o hd ((N.reduct ι).reduct Hom.right) := by
  let _ := w.types
  rw [solves_iff o hd V faithful, ← old, ← o.targets_iff, closedTargets_iff, closedTargets_iff]
  simp only [Term.value, Term.eval_map]

theorem source_iff (q : Program o T) (Y : @Model w.types h.fragment) :
    Solves o q.types Y ↔ Y = (o.primitives q).reference :=
  (solves_iff o q.types q.vectors q.faithful Y).trans (o.solutions_iff _ (fun v => (q.impl v).runtime) Y)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered
