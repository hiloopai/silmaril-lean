module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Options

/-! # Recovering the generated constructor, discriminator and projection -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Proofs
open Core Elaboration Literals
open Structural Datatype Standard.VerifiedTargets.Emitted
open Indreln.Source.Adapter (maybeTy maybeHead Results)

variable {t : Surface.Target} {fs : List Surface.File} {p : Standard.Prepared t}
    {profile : Standard.Profile t}

theorem allocated (ready : Standard.prepare t fs (profile := profile) = .ok p)
    (free : unreserved fs profile) : Allocated p := by
  have hn := of_decide_eq_true free
  unfold Standard.prepare at ready
  dsimp only at ready
  split at ready
  · cases ready
  · cases hl : Indreln.Source.Adapter.Layouts.prepare t fs <;>
      simp only [hl, Except.bind] at ready
    · cases ready
    · split at ready
      · change Except.map _ _ = _ at ready
        unfold Except.map at ready
        split at ready
        · cases ready
        · cases ready
          intro g found
          dsimp only [Standard.finish] at found ⊢
          rw [dite_eq_right hn, found]
          exact ⟨_, rfl⟩
      · cases ready

variable {ss : Sources} {d : Standard.Linked t ss}

theorem prepared (h : Standard.linkSources t ss (profile := profile) = .ok d) :
    Standard.prepare t d.source.inputs (profile := profile) = .ok d.prepared := by
  unfold Standard.linkSources at h
  split at h
  · cases h
  · rename_i fs parsed
    unfold Standard.linkFiles at h
    cases h₁ : Standard.prepare t fs (profile := profile) <;> simp only [h₁, bind, Except.bind] at h
    · cases h
    · rename_i p
      cases h₂ : linkFilesWith p.rules p.types p.hooks fs <;> simp only [h₂, pure, Except.pure] at h
      · cases h
      · cases h
        exact h₁

variable {w : World} {old : List TypeCtor} {D : TypeModel}
    (e : w.types = D) (E : Standard.Variant.Exported w (Maybe.schema old))
    (h : (Maybe.group old).Realizes D) (A : HOL.Pointed)

include E in
private theorem noneAt (c : Ctor w (Maybe.schema old) (0 : Fin 1) (0 : Fin 2) "Nothing") :
    HEq (w.runtimeAt e _ c.val (fun _ => A)) (Maybe.pack h (fun _ => A) none) := by
  cases e
  have eq := E.atSymbol (i := (0 : Fin 1)) (c := (0 : Fin 2)) (x := "Nothing")
    rfl rfl c.property (fun _ => A) (fun j : Fin 0 => j.elim0)
  refine (heq_of_eq eq).trans ?_
  generalize Datatype.Adapter.anchor (k := 0) = ν
  cases Subsingleton.elim ν Fin.elim0
  rfl

include E in
private theorem someAt (c : Ctor w (Maybe.schema old) (0 : Fin 1) (1 : Fin 2) "Just") :
    HEq (w.runtimeAt e _ c.val (fun _ => A)) (fun x => Maybe.pack h (fun _ => A) (some x)) := by
  cases e
  have eq := funext fun (x : A.carrier) => E.atSymbol (i := (0 : Fin 1)) (c := (1 : Fin 2)) (x := "Just")
    rfl rfl c.property (fun _ => A) (fun _ => x)
  refine (heq_of_eq eq).trans ?_
  generalize Datatype.Adapter.anchor (k := 0) = ν
  cases Subsingleton.elim ν Fin.elim0
  rfl

variable {i : Input w} (o : Options i) {n l : Nat} {Γ : Ctx n l} (δ : TyEnv n)
    (ρ : @Env _ _ (types i.base) δ Γ) (a : Ty n)

theorem absent :
    letI := types i.base
    (nothing o a).eval i.model δ ρ = pack o a δ none := by
  let _ := types i.base
  exact eq_of_heq (((Ref.mk _ o.no.val (fun _ => a)).eval_term _ i.model δ ρ).trans
    (noneAt i.same o.exported o.layout (a.denote δ) o.no))

theorem present :
    letI := types i.base
    (just o a).eval i.model δ ρ = fun v => pack o a δ (some v) := by
  let _ := types i.base
  exact eq_of_heq (((Ref.mk _ o.yes.val (fun _ => a)).eval_term _ i.model δ ρ).trans
    (someAt i.same o.exported o.layout (a.denote δ) o.yes))

theorem found (v : @Val _ (types i.base) δ a) :
    letI := types i.base
    let y := pack o a δ (some v)
    (isJust o a).eval i.model δ ρ y = true ∧ (payload o a).eval i.model δ ρ y = v := by
  let _ := types i.base
  simp only [isJust, payload, Group.useOp]
  erw [o.ops.eval, o.ops.eval]
  exact (o.layout.payload_iff Fin.elim0 (0 : Fin 1) (1 : Fin 2) (fun _ => a.denote δ) _
    (by change 1 ≠ 0; decide) v).mp rfl

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Proofs
