module

public import Silmaril.Logic.HOL4.Theory.Defs
import Silmaril.Proofs.Logic.HOL4.Theory

@[expose] public section

/-! # The HOL4 institution and its comparison with sorted HOL -/

namespace Silmaril.Logic.HOL4

open CategoryTheory Institution

variable {O : TypeOps} {S T : Signature O} {Γ : List (Ty O 0)} {A : Ty O 0}

theorem Term.map_id (t : Term S Γ A) : t.map (le_refl S) = t :=
  Proofs.Logic.HOL4.map_id t

theorem Term.map_comp {U : Signature O} (h : S ≤ T) (g : T ≤ U) (t : Term S Γ A) :
    t.map (le_trans h g) = (t.map h).map g :=
  Proofs.Logic.HOL4.map_comp h g t

theorem Term.lower_map (t : Term S Γ A) (h : S ≤ T) : (t.map h).lower = t.lower :=
  Proofs.Logic.HOL4.lower_map h t

theorem Term.denote_map (t : Term S Γ A) (h : S ≤ T) (M : Model T) (ρ : Env M.families Γ) :
    (t.map h).denote M ρ = t.denote (M.reduct h) ρ :=
  Proofs.Logic.HOL4.denote_map h M t ρ

def corridor (h : S ≤ T) : room S ⟶ room T where
  sen := Term.map h
  mod := Discrete.functor fun M => Discrete.mk (M.reduct h)
  sat M p := by
    change (p.map h).closed M.as = true ↔ p.closed (M.as.reduct h) = true
    exact Iff.of_eq (congrArg (· = true) (Term.denote_map p h M.as _))

/-- Inclusions preserve qualified names and schemes. Type declarations stay fixed. -/
def institution (O : TypeOps) : Signature O ⥤ Room.{0, 1, 1} where
  obj := room
  map h := corridor h.le
  map_id _ := Room.hom_ext (funext Term.map_id)
    (Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _)
  map_comp h g := Room.hom_ext (funext (Term.map_comp h.le g.le))
    (Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _)

theorem sat_lower (K : KernelModel O) (p : Sentence S) :
    (kernelRoom O).Sat (.mk K) p.lower ↔ p.closed (K.restrict S) = true :=
  Proofs.Logic.HOL4.sat_lower K p

/-- Every Lean interpretation is the reduct of a sorted HOL model. -/
def kernelCorridor (S : Signature O) : room S ⟶ kernelRoom O where
  sen p := p.lower
  mod := Discrete.functor fun K => Discrete.mk (K.restrict S)
  sat K p := sat_lower K.as p

theorem kernelCorridor_expansive (S : Signature O) :
    Corridor.ModelExpansive (kernelCorridor S) := by
  rintro ⟨M⟩
  exact ⟨.mk M.toKernel, congrArg Discrete.mk M.restrict_toKernel⟩

/-- Lowering commutes with every constant signature extension. -/
def comparison (O : TypeOps) : institution O ⟶ (Functor.const _).obj (kernelRoom O) where
  app := kernelCorridor
  naturality _ _ h := Room.hom_ext (funext fun t => Term.lower_map t h.le)
    (Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _)

theorem entails_lower_iff (E : Set (Sentence S)) (p : Sentence S) :
    (room S).Entails E p ↔ (kernelRoom O).Entails (Term.lower '' E) p.lower :=
  Corridor.entails_map_iff (kernelCorridor S) (kernelCorridor_expansive S) E p

/-- A repository kernel certificate suffices. Every hypothesis remains
an explicit premise in the room. -/
theorem proves_sound {H : List (Sentence S)} {p : Sentence S}
    (proof : HOL.Proves HOL.emptyBound (H.map fun t => t.lower.tm) p.lower.tm) :
    (room S).Entails {t | t ∈ H} p :=
  Proofs.Logic.HOL4.proves_sound proof

end Silmaril.Logic.HOL4
