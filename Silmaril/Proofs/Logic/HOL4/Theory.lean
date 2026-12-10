module

public import Silmaril.Logic.HOL4.Theory.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4

open Silmaril.Logic Silmaril.Logic.HOL4 CategoryTheory Institution

variable {O : TypeOps} {S T U : Signature O} {Γ : List (Ty O 0)} {A : Ty O 0}

theorem map_id (t : Term S Γ A) : t.map (le_refl S) = t := by
  induction t <;> simp_all [Term.map]

theorem map_comp (h : S ≤ T) (g : T ≤ U) (t : Term S Γ A) :
    t.map (le_trans h g) = (t.map h).map g := by
  induction t <;> simp_all [Term.map]

theorem lower_map (h : S ≤ T) (t : Term S Γ A) : (t.map h).lower = t.lower := by
  induction t <;> simp_all [Term.map, Term.lower] <;> rfl

theorem denote_map (h : S ≤ T) (M : Model T) (t : Term S Γ A) (ρ : Env M.families Γ) :
    (t.map h).denote M ρ = t.denote (M.reduct h) ρ := by
  induction t with
  | var | const | bool => rfl
  | app _ _ hf hx =>
      have e := congr (hf ρ) (hx ρ)
      exact e
  | lam _ _ ih => exact funext fun x => ih (@HOL.extendBoundEnv _ M.families.toHOL _ _ _ x ρ)
  | eq _ _ hx hy =>
      have e := congrArg₂ (fun a b => @decide (a = b) (Classical.propDecidable _)) (hx ρ) (hy ρ)
      exact e
  | choice _ hp => exact congrArg (@HOL.chooseValue _ M.families.toHOL _) (hp ρ)

theorem sat_lower (K : KernelModel O) (p : Sentence S) :
    (kernelRoom O).Sat (.mk K) p.lower ↔ p.closed (K.restrict S) = true := by
  let _ := K.families.toHOL
  let _ := K.terms
  constructor
  · intro h
    exact (p.eval_lower K HOL.defaultFreeEnv HOL.emptyBoundEnv).unique
      (h _ _ (fun _ hm => nomatch hm))
  · intro h ν ρ _
    have eq : ρ = HOL.emptyBoundEnv := funext fun i => Fin.elim0 i
    subst ρ
    exact (p.eval_lower_iff K ν HOL.emptyBoundEnv true).2 h

theorem proves_sound {H : List (Sentence S)} {p : Sentence S}
    (proof : HOL.Proves HOL.emptyBound (H.map fun t => t.lower.tm) p.lower.tm) :
    (room S).Entails {t | t ∈ H} p := by
  rintro ⟨M⟩ h
  let _ := M.toKernel.families.toHOL
  let _ := M.toKernel.terms
  change p.closed M = true
  rw [← M.restrict_toKernel]
  apply (sat_lower M.toKernel p).1
  intro ν ρ _
  apply proof.sound ν ρ
  intro q hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  have holds : t.closed M = true := h t ht
  rw [← M.restrict_toKernel] at holds
  exact (sat_lower M.toKernel t).2 holds ν ρ (fun _ hm => nomatch hm)

end Silmaril.Proofs.Logic.HOL4
