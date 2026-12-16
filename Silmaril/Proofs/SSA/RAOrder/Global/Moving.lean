module

public import Silmaril.SSA.RAOrder.Global.Defs
import Silmaril.Proofs.SSA.RAOrder.Global.Joins

/-! Testing whether a frame fits at a reachable part.
New Silmaril proofs for Neel Krishnaswami's *ssa-v2* §9.5(g). See NOTICES/KrishnaswamiSSA. -/

public section
namespace SSA.RAOrder.Global.Proofs
open Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {h g k w : WStore A V} {c d e : Tree (raSig A V).R X} {s D B N : Finset A}

theorem project_reaches {E : Env A (WStore A V)} {q q' : E.Q}
    (r : (raW A V).ARuns E D c h q B N e k q') (safe : ¬ (raW A V).Faults c h) :
    (raW A V).Reaches c h e k := by
  induction r with
  | refl => exact .refl ..
  | move _ _ _ _ _ ih => exact ih safe
  | step j st j' _ _ ih =>
    obtain ⟨_, jk, _, ok⟩ := raW_persInv.frame ⟨acts_true _, safe⟩ j st
    rw [join_cancel jk j'] at ok
    exact .step (raW_persInv.step_alone ⟨acts_true _, safe⟩ j st j') (ih ok)

/-- A two-state environment that offers one specified frame. -/
private abbrev offer (g : WStore A V) : Env A (WStore A V) where
  Q := Bool
  frame q := if q then g else emp
  move q N _ q' := q = false ∧ N = ∅ ∧ q' = true

private theorem offer_named (hg : supp g ⊆ D) : (offer g).Named D := by
  constructor
  · intro π fix q
    cases q
    · exact (NomSepAlg.smul_emp π).symm
    · exact (supp_supports g π (fun a ha => fix a (hg ha))).symm
  · rintro π _ _ _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, Finset.map_empty _, rfl⟩
  · rintro _ _ _ _ _ _ _ ⟨_, _, rfl⟩
    exact fun _ _ => rfl

private theorem accept (r : (raW A V).ReachesD D c h B e k) (j : Join k g w) :
    (raW A V).ARuns (offer g) D c h false B ∅ e k true := by
  induction r with
  | refl D c h =>
    have done := ARuns.move (M := raW A V) (E := offer g) (q := false) (q' := true)
      (N := ∅) (acc := true) (D := D) ⟨rfl, rfl, rfl⟩ j (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (ARuns.refl (M := raW A V) (E := offer g) (D ∪ ∅) c h true)
    simpa only [Finset.empty_union] using done
  | step st dis _ ih =>
    exact .step (join_emp _) st (join_emp _) dis (ih j)

theorem room_of_refNom (r : (raW A V).RefNom s c d h) (safe : ¬ (raW A V).Faults d h)
    (path : (raW A V).ReachesD (s ∪ supp g) c h B e k) (fit : Join k g w) :
    ∃ d' k' w', (raW A V).Reaches d h d' k' ∧ Join k' g w' := by
  have start : (offer g).Fits h false := ⟨h, join_emp h⟩
  have cover := r.covers (offer g) (s ∪ supp g) false Finset.subset_union_left
    (offer_named Finset.subset_union_right) (fun _ _ => rfl) start true (accept path fit).covers
  obtain ⟨_, _, d', k', run⟩ := aCovers_iff.mp cover
  obtain ⟨w', joined⟩ := run.fits start
  exact ⟨d', k', w', project_reaches run safe, joined⟩

variable {τ ρ : A} {U T : View A}

private theorem retained {d : Tree (raSig A V).R Unit} (u : h.val.val τ = some (.view U))
    (path : (raW A V).Reaches (joinBot τ ρ) h d k) : k.val.val τ ≠ none := by
  cases path with
  | refl => rw [u]; exact Option.some_ne_none _
  | step st tail =>
    obtain ⟨_, eq, _, _, _, _, _, put⟩ := (join_step_iff supported_bot).mp st
    rw [eq] at tail
    have same := (raW A V).reaches_eq_of_no_step (fun _ _ _ => (raW A V).not_step_bot) tail
    rw [same.2, put, Store.put_val_self]
    exact Option.some_ne_none _

theorem not_refNom (tr : τ ≠ ρ) (a : h.val.val τ = some (.view U))
    (b : h.val.val ρ = some (.view T)) (s : Finset A) :
    ¬ (raW A V).RefNom s (joinBot τ ρ) (joinBot ρ τ) h := by
  intro ref
  obtain ⟨k, st⟩ := step_exists tr a b supported_bot
  obtain ⟨_, _, _, L, R, _, _, put⟩ := (join_step_iff supported_bot).mp st
  have missing : k.val.val ρ = none := by rw [put, Store.put_val_ne _ _ tr.symm, Store.put_val_self]
  have key : k.val.val τ = some (.view (L ⊔ R)) := by rw [put, Store.put_val_self]
  let cell : Option (Cell A V) := some (.view (L ⊔ R))
  let w : WStore A V := ⟨k.val.put ρ cell, k.wf.fork key⟩
  have add : Join (Store.empty.put ρ cell) k.val w.val :=
    Store.join_put (join_comm (join_emp k.val)) missing cell
  let g : WStore A V := ⟨Store.empty.put ρ cell, w.wf.down add⟩
  have fit : Join k g w := join_comm (show Join g k w from add)
  obtain ⟨_, _, _, path, j⟩ := room_of_refNom ref (joinBot_out tr.symm b a).1
    (.step st (Finset.disjoint_empty_left _) (.refl ..)) fit
  have clash := Store.join_none j (retained b path)
  change (Store.empty.put ρ cell).val ρ = none at clash
  rw [Store.put_val_self] at clash
  exact Option.some_ne_none _ clash

end SSA.RAOrder.Global.Proofs
