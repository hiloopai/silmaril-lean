module

public import Silmaril.SSA.BaseRuleRepair.Records.Thms
public import Silmaril.SSA.BasePreservation.Endpoints.Thms
public import Silmaril.SSA.BasePreservation.Live.Thms

/-!
# Standard heap record equations through replacement

New proofs for Neel Krishnaswami's *ssa-v2*, base §4.11 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair.Proofs

open Nom Ref SSA.Std BaseStructure BasePreservation BasePreservation.Escape

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k : sig.LTy}
  {L : LTyR (model 𝔸) Γ l} {M N : LTyR (model 𝔸) Γ k} {t u : RTm (model 𝔸) Γ l (.lab k)}
  {A : sig.Ty} {B : LTyR (model 𝔸) (A :: Γ) k}

private theorem typed (e : Proven (.eqLab L t u M)) :
    TypedEquation (specs 𝔸) (HeapTypicality.effects 𝔸) L t u M := by
  obtain ⟨a, b⟩ := Endpoints.label (fun _ _ _ _ h => h) e
  exact ⟨a, b, e⟩

/-- For the original standard contracts, only the equations need
to cross the entry binders. All partial typings follow. -/
theorem meet_at_arguments (d : Proven (.eqLab L t u M)) (e : Proven (.eqLab L t u N))
    (h : ∀ C ∈ arguments k, Proven (wk C (.eqLab L t u M)))
    (h' : ∀ C ∈ arguments k, Proven (wk C (.eqLab L t u N))) :
    Proven (.eqLab L t u (M.meet N)) := by
  exact (meet_entries (typed d) (typed e) (fun C z => typed (h C z)) (fun C z => typed (h' C z))).equation

/-- Ordinary weakening suffices at each argument sort. Exchange with
the witness preserves support and hence requires no further restriction. -/
theorem ex_at_arguments (d : Proven (.eqLab L.wk t.wk u.wk B))
    (h : ∀ C ∈ arguments k, Proven (wk C (.eqLab L.wk t.wk u.wk B))) :
    Proven (.eqLab L t u B.ex) := by
  refine (ex_entries (heapSubst 𝔸) (typed d) ?_).equation
  intro C z
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := C))
  have e := Endpoints.reindex (h C z) σ.lift (.var (.s .z)) (by
    rintro ⟨⟨γ, c⟩, a⟩
    simp only [ctx]
    rw [Model.val_var, Model.substEnv_lift, show σ = Subst.wk from rfl, Model.substEnv_wk]
    change supp (𝔸 := 𝔸) (((γ, c), a) : (model 𝔸).env (A :: C :: Γ)) ⊆
      supp (𝔸 := 𝔸) ((γ, a) : (model 𝔸).env (A :: Γ)) ∪ supp (𝔸 := 𝔸) c
    erw [supp_cons (I := model 𝔸) (Γ := C :: Γ) (A := A) (γ, c) a,
      supp_cons (I := model 𝔸) (A := C) γ c, supp_cons (I := model 𝔸) (A := A) γ a]
    rw [Finset.union_assoc, Finset.union_comm (supp (𝔸 := 𝔸) c), ← Finset.union_assoc])
  simp only [BaseStructure.subst, LTyR.substS_wk, subst_wk, σ,
    LTyR.substS_ofRen, ← LTyR.wk_eq_ren, ← wk_eq_subst] at e
  exact typed e

/-- Meet through arbitrarily nested replacements admitted by the
input-sensitive or producer tests of `BasePreservation.Live`. -/
theorem meet_tracked (d : Live.Tracked (.eqLab L t u M)) (e : Live.Tracked (.eqLab L t u N)) :
    Proven (.eqLab L t u (M.meet N)) := by
  exact meet_at_arguments d.der e.der (fun C _ => d.weaken C) (fun C _ => e.weaken C)

/-- The witness and arguments may all carry names. -/
theorem ex_tracked (d : Live.Tracked (.eqLab L.wk t.wk u.wk B)) :
    Proven (.eqLab L t u B.ex) := by
  exact ex_at_arguments d.der (fun C _ => d.weaken C)

/-- A failed standard meet would force a failed replacement equation
in the full system, with exposed private support. -/
theorem meet_obstruction (d : Proven (.eqLab L t u M)) (e : Proven (.eqLab L t u N))
    (failed : ¬ Proven (.eqLab L t u (M.meet N))) : Nonempty (Obstruction 𝔸) := by
  by_contra h
  have w := weakening_iff.mpr h
  exact failed (meet_at_arguments d e (fun C _ => w _ C d) (fun C _ => w _ C e))

/-- The same necessary obstruction for a failed existential equation. -/
theorem ex_obstruction (d : Proven (.eqLab L.wk t.wk u.wk B))
    (failed : ¬ Proven (.eqLab L t u B.ex)) : Nonempty (Obstruction 𝔸) := by
  by_contra h
  have w := weakening_iff.mpr h
  exact failed (ex_at_arguments d (fun C _ => w _ C d))

end SSA.BaseRuleRepair.Proofs
