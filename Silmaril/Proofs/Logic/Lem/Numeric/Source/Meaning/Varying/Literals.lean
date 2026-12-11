module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Defs
public import Silmaril.Logic.Lem.Numeric.Adapter.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
open Core (Model TypeModel TyEnv Val Term)
open Elaboration (Frame Namespace)
open Classes.Adapter (numeralClass conversion)
variable {w : Frame} {ns : Namespace} {D T : TypeModel}

theorem data_at (hd : w.types = D) (M : Incoming w) :
    @Model.reduct D _ _ w.data (atModel hd M) = @Core.Data.model D ↔ data w M := by
  cases hd; rfl

private theorem keep (M : Incoming w) {s} (c : w.frag.Const s)
    (h : M _ c = w.runtime _ c) (hd : w.types = D) :
    atModel hd M _ c = w.runtimeAt hd _ c := by
  cases hd; exact h

private theorem runtime {n d} (t : Core.Linked w.frag n d) :
    payload w w.runtime t := by
  unfold payload; split
  · exact fun _ => ⟨rfl, rfl⟩
  · trivial

theorem runtime_payloads {n k d} {cs : List (Constraint k)} {Γ : Context n k d} {a}
    (ν : Assignment k) (ok : Satisfies cs ν) (t : Expr w.frag cs Γ a) :
    payloads w w.runtime ν ok t := by
  induction t with
  | primitive _ => rfl
  | leaf u => exact runtime _
  | app _ _ hf hx => exact ⟨hf, hx⟩
  | cond | pair | bit | size => trivial
  | lam | convert | index | slice | literal => assumption

private theorem number {ps raw k a u} (h : Adapter.Numeral w ns ps raw k a u) :
    ∃ n : Number w ns a, ∀ (D : TypeModel) (eq : w.types = D) (M : Incoming w)
      {d} (Γ : Core.Ctx ps.length d), payload w M (Indreln.Binders.rename (Δ := Γ) (fun i => i.elim0) u).erase →
      ∀ δ, n.valueAt eq M δ k = @Term.value _ D _ _ (atModel eq M) u δ := by
  cases h with
  | @mk policy base v hr m hd lib ns ps raw k a u _ conv =>
    let _ := Library.Scalar.types base
    obtain ⟨⟨visible, _⟩, concrete, rs, installed, p, dict, selected, made, rfl⟩ := conv
    have law (M : Model v.frag) (δ : TyEnv ps.length) :
        p.interpret M δ (fun _ => none) = some (dict.value M δ) :=
      made.interpret (fun i => i.elim0)
    let result : Number v.frame ns a := ⟨base, hd, rs, .mk v hr m visible installed, concrete, p, selected,
      fun δ => Option.isSome_iff_exists.mpr ⟨_, law _ δ⟩⟩
    refine ⟨result, fun D eq M d Γ input δ => ?_⟩
    have same : D = Library.Scalar.types base := eq.symm.trans hd
    cases same
    let N := atModel (w := v.frame) hd M
    let c := lib.scalar.hom _ (.numeral k)
    have pin : M _ c = v.runtime _ c ∧
        @Model.reduct v.types _ _ v.data M = @Model.reduct v.types _ _ v.data v.runtime := input rfl
    have faithful := (data_at (w := v.frame) hd M).mpr (pin.2.trans (v.dataLaw (by simp [hr])))
    have payload_eq : N _ c = v.runtimeAt hd _ c := keep M c pin.1 hd
    let ρ : Core.Env δ Fin.elim0 := fun i => i.elim0
    have rawValue : ((Library.Scalar.payload k).map lib.scalar.hom).eval N δ ρ = k := by
      have hval := lib.scalar.eval δ (Library.Scalar.payload k) ρ
      change (Core.Ref.mk _ c Fin.elim0).eval N δ = k
      unfold Core.Ref.eval
      rw [payload_eq]
      exact hval
    have chosen : (p.interpret N δ (fun _ => none)).get (result.closedAt N δ) = dict.value N δ :=
      Option.some.inj ((Option.some_get _).trans (law N δ))
    change (Classes.Dictionary.get δ ((p.interpret N δ (fun _ => none)).get (result.closedAt N δ)) conversion : Nat → Val δ a) k =
      (Library.Adapter.applyNumeral lib (Classes.Dictionary.project v.data dict conversion) k).eval N δ ρ
    rw [chosen]
    change _ = (Classes.Dictionary.project v.data dict conversion).eval N δ ρ (((Library.Scalar.payload k).map lib.scalar.hom).eval N δ ρ)
    rw [rawValue]
    exact (congrFun (Classes.Dictionary.project_eval N δ ρ _ faithful dict conversion) k).symm

open Reconstruction.Expression
variable {s : Signature} {ν : Assignment s.params.sizes.length} {ls : Locals s} {X : Forms s.params.types}
  (hd : w.types = Vector.types T) (ok : Satisfies s.scheme.ranges ν)
  {P : Incoming w → Prop} {μ : Incoming w → Meanings (Vector.types T) X}

theorem numeral {raw k a u} (h : Adapter.Lifted w ns ls raw k a u) :
    Reads hd ns ok P μ ls (.lit (.num raw k)) u := by
  let _ := Vector.types T
  cases h with
  | @mk b u same valid =>
    have eq := same ν ok
    subst b
    obtain ⟨n, hn⟩ := number valid
    refine ⟨.form (.inr (.inr (.inr (.inl (.numeral n))))) (fun i => i.elim0), fun M _ h δ ρ => ?_⟩
    exact (hn _ hd M (ctx ls ν) h δ).trans (eq_of_heq (Adapter.eval_liftClosed _ ls u same ν ok δ ρ)).symm

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
