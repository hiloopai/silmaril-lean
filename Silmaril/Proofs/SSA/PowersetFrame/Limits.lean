module

public import Silmaril.SSA.PowersetFrame.Defs
public import Silmaril.SSA.AssertionPowerset.Limits.Thms

/-! # Finite derivations for the two nonconservativity examples -/

public section

namespace Silmaril.SSA.PowersetFrame.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Limits PowersetC1.Finite PowersetNormal

private noncomputable abbrev C := spec Set.univ
private def ghosts : Ghosts C where
  sort _ := Unit
  atInput _ _ := Equiv.refl _

/-- The only requirement at the action is the trivial precondition
framed by emp. The postcondition allows the continuation on every heap. -/
private theorem action : Normal C (I := Unit) perform ⊤ ⊤ := by
  apply (normal_iff_need ghosts).mpr
  intro i γ x h _
  exact ⟨(), {SepAlg.emp}, ⟨h, _, trivial, rfl, SepAlg.join_emp h⟩, fun _ _ _ => trivial⟩

theorem simulation :
    Free (spec Set.univ) (fun _ _ _ _ => False) true (I := Unit)
      spin (perform.ssubst spin) ⊤ ⊤ := by
  let K : Pred C Unit [] (.lab block) := ⊤
  let t : Lbl sig [] (.prod block block) block := .snd .stoup
  have ds : Normal C .stoup K K := .stoup le_rfl
  have dt : Normal C t K (combine K K) := .snd (.stoup le_rfl) le_rfl
  have square : Spec.Plain (t.ssubst (Spec.back perform)) (perform.ssubst t) :=
    .snd_pair (.fst .stoup) (perform.ssubst t)
  have rhs : Normal C (perform.ssubst t) K (combine K K) :=
    (normal_eq ghosts (.slet_beta t perform)).mp (.slet dt action)
  have done : Normal C (perform.ssubst spin) K K :=
    (normal_eq ghosts (.slet_beta spin perform)).mp (.slet (.fix ds dt le_rfl) action)
  exact .sim (.inl rfl) ds dt dt action
    (.plain square ((normal_eq ghosts (Spec.plain_lab square)).mpr rhs) rhs) done

theorem rewriting :
    Free (spec Set.univ) (fun _ _ _ _ => False) false (I := Unit)
      (jump false) (jump true) ⊤ ⊤ := by
  let r : Reg sig [.base ()] (.arr (.base ())) := .app .stoup (.var .z)
  have typed (b : Bool) : Normal C (I := Unit) (jump b) ⊤ ⊤ :=
    .app _ (.stoup le_rfl) le_rfl
  have eq (b : Bool) : r.subst₁ (.pop b .unit) = jump b := by
    simp [r, jump, LTm.subst₁, LTm.subst, Tm.subst, Subst.cons]
  rw [← eq, ← eq]
  refine .rewrite r _ _ ?_ (eq false ▸ typed false) (eq true ▸ typed true)
  intros
  simp only [Interp.interpP]

end Silmaril.SSA.PowersetFrame.Proofs
