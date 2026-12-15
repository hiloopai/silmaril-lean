module

public import Silmaril.SSA.Krishnaswami.Model.Alg.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Alg.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open CategoryTheory

open TypeMonad

namespace Alg

variable {T : Monad (Type u)}

theorem Hom.proof_free_apply {A : Alg T} {X : Type u} (h : Hom (free T X) A) (t : T.obj X) :
    h t = A.act (fmap T (fun x => h (eta T X x)) t) := by
  have e : h (mu T X (fmap T (eta T X) t)) = A.act (fmap T h (fmap T (eta T X) t)) :=
    h.map_act _
  rw [mu_fmap_eta, fmap_fmap] at e
  exact e

theorem proof_pair_act {A B C : Alg T} (f : Hom C A) (g : Hom C B) (t : T.obj C) :
    (f (C.act t), g (C.act t)) = (A.prod B).act (fmap T (fun x => (f x, g x)) t) := by
  change (f (C.act t), g (C.act t)) =
    (A.act (fmap T Prod.fst (fmap T (fun x => (f x, g x)) t)),
      B.act (fmap T Prod.snd (fmap T (fun x => (f x, g x)) t)))
  rw [fmap_fmap, fmap_fmap, f.map_act, g.map_act]

theorem proof_copair_respects {A B C : Alg T} (f : Hom A C) (g : Hom B C) :
    ∀ a b, CoprodRel A B a b → C.lift (Sum.elim f g) a = C.lift (Sum.elim f g) b := by
  rintro _ _ (t | t)
  · rw [lift_eta, lift_apply, fmap_fmap]
    exact f.map_act t
  · rw [lift_eta, lift_apply, fmap_fmap]
    exact g.map_act t

section Pres

variable (T) (X : Type u) (E : T.obj X → T.obj X → Prop)

theorem proof_presRel_out_mk (t : T.obj X) : presRel T X E (presOut T X E (presMk T X E t)) t :=
  Quotient.mk_out (s := presSetoid T X E) t

theorem proof_presMk_mu_out_mk (t : T.obj (T.obj X)) :
    presMk T X E (mu T X (fmap T (fun a => presOut T X E (presMk T X E a)) t)) =
      presMk T X E (mu T X t) := by
  apply Quotient.sound
  intro B h hE
  have e : (fun a => h (presOut T X E (presMk T X E a))) = fun a => h a :=
    funext fun a => proof_presRel_out_mk T X E a B h hE
  calc h (mu T X (fmap T (fun a => presOut T X E (presMk T X E a)) t))
      = B.act (fmap T h (fmap T (fun a => presOut T X E (presMk T X E a)) t)) := h.map_act _
    _ = B.act (fmap T h t) := by rw [fmap_fmap, e]
    _ = h (mu T X t) := (h.map_act t).symm

theorem proof_presMk_out (q : PresCarrier T X E) : presMk T X E (presOut T X E q) = q :=
  Quotient.out_eq q

theorem proof_presAct_fmap_mk (t : T.obj (T.obj X)) :
    presAct T X E (fmap T (presMk T X E) t) = presMk T X E (mu T X t) := by
  rw [presAct, fmap_fmap, proof_presMk_mu_out_mk]

theorem proof_presAct_mu (t : T.obj (T.obj (PresCarrier T X E))) :
    presAct T X E (mu T _ t) = presAct T X E (fmap T (presAct T X E) t) := by
  obtain ⟨t', rfl⟩ : ∃ t', fmap T (fmap T (presMk T X E)) t' = t :=
    ⟨fmap T (fmap T (presOut T X E)) t,
      fmap_section T (fun s => fmap_section T (proof_presMk_out T X E) s) t⟩
  rw [← fmap_mu, proof_presAct_fmap_mk, fmap_fmap, funext (proof_presAct_fmap_mk T X E),
    ← fmap_fmap T (presMk T X E) (mu T X), proof_presAct_fmap_mk, mu_mu]

theorem proof_presLift_act {B : Alg T} (h : Hom (free T X) B)
    (hE : ∀ a b, E a b → h a = h b) (t : T.obj (PresCarrier T X E)) :
    presLift T X E h (fun _ _ hab => hab B h hE) (presAct T X E t) =
      B.act (fmap T (presLift T X E h (fun _ _ hab => hab B h hE)) t) := by
  obtain ⟨t', rfl⟩ : ∃ t', fmap T (presMk T X E) t' = t :=
    ⟨fmap T (presOut T X E) t, fmap_section T (proof_presMk_out T X E) t⟩
  rw [proof_presAct_fmap_mk, fmap_fmap]
  exact h.map_act t'

/-- Both coproduct injections and every copower injection identify the image
of an action with the action on the image by a defining relation. -/
theorem proof_pres_inclusion {A : Alg T} (i : A → X) (t : T.obj A)
    (e : E (eta T X (i (A.act t))) (fmap T i t)) :
    presMk T X E (eta T X (i (A.act t))) =
      presAct T X E (fmap T (fun a => presMk T X E (eta T X (i a))) t) := by
  rw [← fmap_fmap T (presMk T X E), ← fmap_fmap T (eta T X) i,
    proof_presAct_fmap_mk, mu_fmap_eta]
  exact Quotient.sound fun _ _ hk => hk _ _ e

end Pres

end Alg

end SSA
