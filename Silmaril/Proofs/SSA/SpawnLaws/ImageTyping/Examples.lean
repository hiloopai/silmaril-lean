module

public import Silmaril.SSA.SpawnLaws.Image.Thms
public import Silmaril.SSA.SpawnLaws.Havoc.Thms
public import Silmaril.SSA.SpawnLaws.ReadLoop.Thms
import Silmaril.Proofs.SSA.SpawnLaws.ImageTyping.Rules

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}
  {Sg : Specs I} {𝓔 : EffAlg I} {m : Mode} {L : LTyR I Γ l}

theorem read_image_typed (P : Assn I Γ) (sg : Specs I) :
    Der sg (observationEffects I)
      (.reg .part (.arr .unit .emp Fx.one) (serialS (startLoop P)) P (observationEffects I).one) := by
  let E := observationEffects I
  let L : LTyR I Γ (.arr .unit) := .arr .unit .emp Fx.one
  let b : RTm I Γ (.arr .unit) .reg := .exit .unit
  have hb : Der sg E (.reg .part (L.wk (A := .unit)) b.wk Assn.emp.wk (E.wk E.one)) :=
    Der.app Der.stoup .unit (Fx.one_le _)
  have h := derive_spawn_image (F := Assn.emp) (readLoop_typed P sg) hb
  apply Der.subEffectReg (ε := E.seq E.one E.one) _ (fun _ => ⟨trivial, trivial⟩)
  apply Der.conseq h
  exact fun _ x hx => ⟨x, emp, hx, rfl, join_emp _⟩

open Std Havoc

-- The free instruction in the extended context still addresses the
-- second location. Its standard specification consumes exactly that part.
private theorem weakened_free : ∃ ε : (observationEffects (model 𝔸)).E context,
    Der (specs 𝔸) (observationEffects (model 𝔸))
      (.reg .part (.arr .unit .emp Fx.one) ((release 𝔸).wk (A := .unit))
        (ptAny (.var .z)).wk ((observationEffects (model 𝔸)).wk ε)) := by
  let E := observationEffects (model 𝔸)
  let L : LTyR (model 𝔸) (.unit :: context) (.arr .unit) := .arr .unit .emp Fx.one
  refine ⟨E.seq (E.act .free (.var .z)) E.one, ?_⟩
  apply Der.conseq (Der.op (Sg := specs 𝔸) (f := SEOp.free) (ε := E.one) (F := .emp)
    (.var (.s .z)) .unit ?_)
  · intro γ h hh
    refine ⟨h, emp, ?_, rfl, join_emp h⟩
    simpa only [ptAny, Assn.wk, Assn.map, Spec.preAt, specs, freeSpec, Model.val, Model.var] using hh
  · apply Der.conseq (Der.app (Der.stoup (L := L.wk)) .unit (Fx.one_le _))
    rintro _ _ ⟨_, _, rfl, rfl, j⟩
    exact join_func j (join_emp _)

theorem havoc_image_typed : ∃ ε, Der (specs 𝔸) (observationEffects (model 𝔸))
    (.reg .part (.arr .unit (alternatives 𝔸).wk Fx.one) (serial (program 𝔸)) (pre 𝔸) ε) := by
  rw [image_eq]
  let E := observationEffects (model 𝔸)
  let L := LTyR.arr .unit (alternatives 𝔸).wk Fx.one
  obtain ⟨a, ha⟩ := reset_typed (𝔸 := 𝔸)
  obtain ⟨b, hb⟩ := weakened_free (𝔸 := 𝔸)
  refine ⟨E.seq a (E.seq b E.one), ?_⟩
  apply Der.conseq (derive_ordered (Q₂ := .emp) (F := .emp) (Fx.le_refl _) ha hb ?_)
  · exact fun _ h hh => ⟨h, emp, hh, rfl, join_emp h⟩
  · apply Der.conseq (Der.app (Der.stoup (L := L.wk.wk)) .unit (Fx.one_le _))
    rintro γ h ⟨p, _, ⟨x, _, hx, rfl, jp⟩, rfl, jh⟩
    exact join_func (join_emp p) jh ▸ join_func (join_emp x) jp ▸ hx

end Silmaril.SSA.SpawnLaws.Proofs
