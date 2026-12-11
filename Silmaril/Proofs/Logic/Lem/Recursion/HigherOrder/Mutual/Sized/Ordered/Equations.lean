module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Equations

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Proofs
open Core
open Pattern.Expression (pack)
open Numeric.Source.Meaning.Varying (Incoming atModel data data_at payloads runtime_payloads)

private theorem eval_at {A B : TypeModel} {F : Fragment} {n d} {Γ : Ctx n d} {a}
    (e : A = B) (M : @Model A F) (t : Term F Γ a) (δ : TyEnv n) :
    @Term.eval _ A F M δ _ _ _ t = Eq.ndrec (motive := fun D => @Env _ _ D δ Γ → @Val _ D δ a)
      (@Term.eval _ B F (e ▸ M) δ _ _ _ t) e.symm := by cases e; rfl

variable {k : Nat} {qualified : Bool} {h : Header k qualified} {w notes s P bs} {T : TypeModel}

public theorem emitted (m : Matrix (h := h) w notes s P bs) (hd : w.types = Numeric.Vector.types T)
    (M : Incoming w.frame) (base : data w.frame M)
    (V : Hom Numeric.Vector.fragment w.frag)
    (faithful : @Model.reduct (Numeric.Vector.types T) _ _ V (atModel (w := w.frame) hd M) = Numeric.Vector.model T)
    (v : h.Index) (δ : TyEnv h.params.types.length) (i j)
    (inputs : payloads w.frame M v.val v.property (m.rhs i j).checked.term) :
    letI := w.types
    (m.emitted V v i j).eval M δ = m.answer v i j hd M δ := by
  let _ := Numeric.Vector.types T
  let D : @Pattern.Includes (Numeric.Vector.types T) _ _ (atModel (w := w.frame) hd M) Data.model :=
    ⟨w.data, (data_at hd M).mpr base⟩
  let u := (m.rhs i j).checked.term
  have e := (funext (u.eval_lower D ⟨V, faithful⟩ v.val v.property δ)).trans (m.eval_tree v i j hd M δ base inputs).symm
  let _ := w.types
  funext ρ
  unfold Matrix.emitted
  erw [Clauses.Body.eval_transport, eval_at hd, e]
  rfl

variable (o : Group h w notes s P) (hd : w.types = Numeric.Vector.types T)
    (V : Hom Numeric.Vector.fragment w.frag)
    (faithful : @Model.reduct (Numeric.Vector.types T) _ _ V (w.runtimeAt hd) = Numeric.Vector.model T)
    (v : h.Index) (δ : TyEnv h.params.types.length) (f g : @Table w.types _ _ (h.sig v) δ Id)

include faithful in
public theorem value (i : Fin k) (ds : @Env _ _ w.types δ (h.domains i v))
    (xs : @Env _ _ w.types δ (Inputs o v i)) :
    letI := w.types
    observed o v δ (step (o.bodies V v) w.runtime δ f) i ds xs =
      ((matrix o).arms v i).select δ (fun j => (matrix o).answer v i j hd w.runtime δ)
        (peers o v δ f i ds) (pack δ (Inputs o v i) xs) (((matrix o).layout.result i).erase v.val |>.denote δ).point := by
  let _ := w.types
  let m := matrix o
  have children := funext fun j => emitted m hd w.runtime m.lib.dataLaw V faithful v δ i j
    (runtime_payloads (w := w.frame) v.val v.property (m.rhs i j).checked.term)
  unfold observed
  rw [o.observe_step]
  have law := Clauses.Body.value (M := w.runtime) (ps := h.params.types) (R := resolver w s P m.view m.lib v)
    (telescope v.val (h.initial i)) (Clauses.arrow (m.layout.args v) i)
    ⟨w.lists, m.lists⟩ (m.arms v i) (m.emitted V v i) δ (h.locals i v (o.route i) f ds) xs
  exact law.trans (congrArg (fun rhs => (m.arms v i).select δ rhs (peers o v δ f i ds)
    (pack δ (Inputs o v i) xs) ((m.layout.result i).erase v.val |>.denote δ).point) children)

include faithful in
public theorem unfolds :
    letI := w.types
    Unfolds o hd v δ f g ↔ step (o.bodies V v) w.runtime δ f = g := by
  let _ := w.types
  let m := matrix o
  constructor
  · intro src
    apply h.ext v; intro i ds
    apply (Clauses.Body.observe (Clauses.arrow (m.layout.args v) i) δ).injective
    funext xs
    change observed o v δ _ i ds xs = observed o v δ g i ds xs
    rw [value o hd V faithful]
    rcases src i ds xs with ⟨j,σ,hit,eq⟩ | ⟨miss,_,eq⟩
    · exact ((m.arms v i).select_eq hit _ _).trans eq
    · exact ((m.arms v i).select_miss miss _ _).trans eq
  · rintro rfl i ds xs
    have eq := (value o hd V faithful v δ f i ds xs).symm
    by_cases hit : (m.arms v i).Hits δ (peers o v δ f i ds) (pack δ (Inputs o v i) xs)
    · exact .inl (((m.arms v i).select_iff hit _ _ _).mp eq)
    · exact .inr ⟨hit, m.covers.resolve_left (fun full => hit (full v i δ _ _)),
        ((m.arms v i).select_miss hit _ _).symm.trans eq⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Proofs
