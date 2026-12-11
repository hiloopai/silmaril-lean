module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.History
public import Silmaril.Logic.Lem.ToIsabelle.Comparison
public import Silmaril.Logic.Isabelle.HOL.Native.Thms

/-! # Discharging deep HOL slots and comparing Isabelle/HOL observations -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets

open Core Development
open Elaboration (World Extension)
universe w

/-- Given independent evaluation of a native term, a deep slot equation
is necessary and sufficient to supply the corresponding `ofAtoms` check.
The equation is in the target model, at the whole instantiated type. -/
theorem slot_iff {sig : HOLLight.Signature} {N : HOLLight.Model.{w} sig}
    {ρ : HOLLight.TypeValuation.{w}} {ν : HOLLight.FreeEnv N ρ}
    {A : HOLLight.Ty} {v : HOLLight.Value N ρ A} {native : HOLLight.Tm}
    (k : Nat) (op : HOLLight.Eval N ρ ν .empty native A v) :
    HOLLight.Holds N ρ ν (.equal A (.const (.user k [])) native) ↔
      HOLLight.ConstEval N ρ (.user k []) A v :=
  ⟨fun h => (HOLLight.Holds.equal_iff.mp h).elim fun _ ⟨.const _ c, h⟩ => h.unique op ▸ c,
   fun c => HOLLight.Holds.equal (.const _ c) op rfl⟩

variable {u v : World} (e : Extension u v) (retain : Selection)
  {P : InstallPolicy} {C : Contract u.frag} {T : TypeModel} {M : Model v.frag}
  (adm : Interpretation.mk T M ∈ (follow P e C).admitted)
  {n d : Nat} {Γ : Ctx n d} {a : Ty n} {δ : TyEnv n}

include adm in
/-- An arbitrary checked slot allocator, including one shared across
several terms. Compare the original sorted HOL term with the decoded
denotation of the partially unfolded standard HOL term. -/
theorem sorted_iff (t : Term v.frag Γ a) {l : Lem.ToHOL.Layout n}
    {b : Lem.ToHOL.Binding v.frag l} {Δ : List HOLLight.Ty} {x : HOLLight.Tm}
    (syntaxOk : Lem.ToHOL.Represents b Δ.length (unfoldTerm e retain t) x)
    (fit : Lem.ToHOL.Fits l.types Γ Δ)
    {N : HOLLight.Model.{w} l.sig} (R : Lem.ToHOL.Representation b M δ N)
    (ρ : HOLLight.TypeValuation.{w}) (ν : HOLLight.FreeEnv N ρ) (η : HOLLight.BoundEnv N ρ Δ)
    (free : @HOL.FreeEnv _ (Core.ToHOL.families v.frag δ))
    (y : @HOL.DenoteTy _ (Core.ToHOL.families v.frag δ) (Core.ToHOL.ty v.frag a)) :
    @HOL.Eval _ _ (Core.ToHOL.families v.frag δ) (Core.ToHOL.primitives M δ) _ (Core.ToHOL.ctx v.frag Γ)
      free (Core.ToHOL.env v.frag δ (R.pull ρ fit ν η))
      (Core.ToHOL.term t.erase) (Core.ToHOL.ty v.frag a) y ↔
    y = Core.ToHOL.encode v.frag δ a
      ((R.encode ρ (syntaxOk.covers fit.covers)).symm ((syntaxOk.checked fit).denote N ρ ν η)) := by
  rw [R.denote, Equiv.symm_apply_apply, unfold_eval e adm]
  exact Core.ToHOL.eval_iff M δ free t _ y

include adm in
/-- An independent model of the HOL judgment schemas. This includes the
models of the native HOL.thy rules, by `Isabelle.HOL.Native.includes`. -/
theorem isabelle_iff (p : Term v.frag Γ .bool)
    (N : ((Isabelle.rooms.{w} Isabelle.HOL.axioms).obj (ToIsabelle.frame (unfoldTerm e retain p)).sig).Mod)
    (R : Lem.ToHOL.Representation (ToIsabelle.frame (unfoldTerm e retain p)).binding M δ N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits (unfoldTerm e retain p)).sentence ↔
      ∀ xs, p.eval M δ xs = true :=
  (ToIsabelle.represented_valid (unfoldTerm e retain p).close M δ N R).trans
    (forall_congr' fun xs => iff_of_eq (congrArg (· = true) (unfold_eval e adm retain p δ xs)))

include adm in
/-- Use any presented equation, including the one supplied by
`definition_job`. Retain the defined symbol to test its implementation. -/
theorem isabelle_law (x y : Term v.frag Γ a)
    (law : Lem.ToHOL.equation x y ∈ (follow P e C).laws) :
    let s := unfoldTerm e retain x
    let t := unfoldTerm e retain y
    ∀ N : ((Isabelle.rooms.{w} Isabelle.HOL.axioms).obj (ToIsabelle.pairFrame s t).sig).Mod,
      Lem.ToHOL.Representation (ToIsabelle.pairFrame s t).binding M δ N.obj.as.object →
      Isabelle.Pure.Valid N.obj.as ((ToIsabelle.fits_left s t).equation (ToIsabelle.fits_right s t)) :=
  fun N R => (ToIsabelle.represented_equation _ _ M δ N R).mpr fun xs =>
    (unfold_eval e adm retain x δ xs).trans
      (((Lem.ToHOL.equation_holds_iff _ _ _).mp (adm.2 _ law) δ xs).trans (unfold_eval e adm retain y δ xs).symm)

/-- The canonical component supplies an expansion satisfying HOL.thy
at each assignment. There is no implicit import of user theories. -/
theorem isabelle_expansion (t : Term v.frag Γ a) (M : @Model T v.frag) (δ : TyEnv n) :
    let f := ToIsabelle.frame (unfoldTerm e retain t)
    ∃ N : ((Isabelle.rooms.{0} Isabelle.HOL.axioms).obj f.sig).Mod,
      Nonempty (Lem.ToHOL.Representation f.binding M δ N.obj.as.object) ∧
        ∀ h ∈ Isabelle.HOL.Native.theory.obj f.sig, Isabelle.Pure.Valid N.obj.as h :=
  ⟨Isabelle.HOL.model _, ⟨(ToIsabelle.frame _).binding.representation M δ⟩,
    Isabelle.HOL.Native.expand_models _⟩

/-- Every source premise model is tested at every assignment.
The canonical expansion witnesses the reverse implication. -/
theorem isabelle_observations (ps : Set (Sentence v.frag)) (p : Term v.frag Γ .bool) :
    let t := unfoldTerm e retain p
    let f := ToIsabelle.frame t
    (Development.plain.room ⟨v, follow P e C⟩).Entails ps p.close ↔
      ∀ A ∈ (follow P e C).admitted, (∀ q ∈ ps, q.holds A) → ∀ (δ : TyEnv n)
        (N : ((Isabelle.rooms.{0} Isabelle.HOL.axioms).obj f.sig).Mod),
        Lem.ToHOL.Representation f.binding A.terms δ N.obj.as.object →
        Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits t).sentence :=
  ⟨fun h A a hp δ N R => (isabelle_iff e retain a p N R).mpr (h ⟨A, a⟩ hp δ), fun h A hp δ => by
    obtain ⟨N, ⟨R⟩, _⟩ := isabelle_expansion e retain p A.val.terms δ
    exact (isabelle_iff e retain A.property p N R).mp (h _ A.property hp δ N R)⟩

/-- Extra assumptions must be jointly realizable at the same binding.
In particular they cannot be borrowed from unrelated component models. -/
theorem isabelle_borrow (ps : Set (Sentence v.frag)) (p : Term v.frag Γ .bool) :
    let t := unfoldTerm e retain p
    let f := ToIsabelle.frame t
    ∀ (E : Set (Isabelle.Pure.Sentence f.sig)),
      (∀ A ∈ (follow P e C).admitted, (∀ q ∈ ps, q.holds A) → ∀ δ : TyEnv n,
        ∃ N : ((Isabelle.rooms.{w} Isabelle.HOL.axioms).obj f.sig).Mod,
          Nonempty (Lem.ToHOL.Representation f.binding A.terms δ N.obj.as.object) ∧
            ∀ h ∈ E, Isabelle.Pure.Valid N.obj.as h) →
      ((Isabelle.rooms.{w} Isabelle.HOL.Native.theory).obj f.sig).Entails E (ToIsabelle.fits t).sentence →
      (Development.plain.room ⟨v, follow P e C⟩).Entails ps p.close := by
  intro t f E cover proof A hp δ
  obtain ⟨N, ⟨R⟩, facts⟩ := cover A.val A.property hp δ
  exact (isabelle_iff e retain A.property p N R).mp ((Isabelle.HOL.Native.entails_iff E _).mp proof N facts)

end Silmaril.Logic.Lem.Standard.VerifiedTargets
