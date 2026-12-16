module

public import Silmaril.SSA.MixedDerivations.Instruction.Thms
public import Silmaril.SSA.MixedDerivations.Locks.Thms
public import Silmaril.SSA.MixedDerivations.Observe.Thms
public import Silmaril.SSA.MixedDerivations.Transfer.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.SafetyModes.Thms

/-! Neel Krishnaswami's guarded concurrent safety interface, on the
mixed stage. No SC machine or model of effects is needed. -/

noncomputable section
@[expose] public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV Silmaril.SSA.MixedSafety SSA.Guarded.Ref
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

/-- Checks on the interpretation, the signature map, protocol
application and the isolated instructions. -/
structure Compatible (Sg : Specs I) : Prop where
  replies : f.RetBij
  equivariant : AppEquiv T app
  observations : Observations I
  instructions : ∀ k, Fits T f app (Sg.sp k) (Sg.fresh k)

variable {T f app} {Sg : Specs I}

/-- Discharge every field of the guarded partial safety interface. -/
def safety (h : Compatible T f app Sg) : Safety T Sg .part where
  toSafeRel := relation T f app
  knMono := knMono T f app
  ret := ret T f app
  cons := cons T f app
  seq := seq T f app
  frame := frame T f app h.replies
  forget := forget T f app h.equivariant
  loop _ := loop T f app
  loopT he := nomatch he
  op k := opAt T f app h.replies (h.instructions k)
  observe := observe T f app h.observations
  fork _ := fork T f app
  forkT he := nomatch he
  join _ := joinThread T f app
  joinT he := nomatch he
  detach := detach T f app
  newlock := newlock T f app
  acquire := acquire T f app
  release := release T f app
  destroy := destroy T f app

/-- Both modes yield partial safety on this machine. -/
abbrev moded (h : Compatible T f app Sg) : Safety.Moded T Sg := (safety h).moded

theorem moded_rel (h : Compatible T f app Sg) (μ : Mode) :
    ((moded h).rel μ).toSafeRel = relation T f app := by cases μ <;> rfl

end Silmaril.SSA.MixedDerivations
