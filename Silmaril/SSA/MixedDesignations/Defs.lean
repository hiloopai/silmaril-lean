module

public import Silmaril.SSA.MixedDesignations.Interface.Thms
public import Silmaril.SSA.MixedDerivations.Thms

/-! Neel Krishnaswami's mixed stage at independent base and thread
designations. The interface transport does not require an SC model. -/

noncomputable section
@[expose] public section
namespace Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.RAV SSA.Designated.Ref Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation 𝔸 B (State 𝔸 F)}
  (T : ThrModel I N) (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸))
  (app : F → Val 𝔸 → T.Fml)

/-- Only the operation contracts and freshness flags are read by the
mixed safety interface. The designated derivation keeps its *own*
axiom tables. No earlier equations are needed. -/
abbrev contracts (H : Specs I) : Guarded.Ref.Specs (pack I) where
  sp k := packSpec (H.sp k)
  fresh := H.fresh
  ax _ _ _ _ := False

abbrev Compatible (H : Specs I) :=
  MixedDerivations.Compatible (packThreads T) f app (contracts H)

abbrev relation := indexed T (MixedDerivations.relation (packThreads T) f app)

variable {T f app} {H : Specs I}

/-- Changing the equation table does not affect any of the four
mixed machine compatibility checks. -/
theorem compatible_iff (G : Guarded.Ref.Specs (pack I))
    (hs : ∀ k, G.sp k = packSpec (H.sp k)) (hf : G.fresh = H.fresh) :
    Compatible T f app H ↔ MixedDerivations.Compatible (packThreads T) f app G :=
  ⟨fun h => ⟨h.replies, h.equivariant, h.observations,
      fun k => by rw [hs, hf]; exact h.instructions k⟩,
    fun h => ⟨h.replies, h.equivariant, h.observations,
      fun k => by simpa only [hs, hf, contracts] using h.instructions k⟩⟩

/-- Partial safety for both typing modes, exactly as before reindexing. -/
def moded (h : Compatible T f app H) : Safety.Moded T H :=
  indexModed (MixedDerivations.moded h) (fun _ => rfl) rfl

theorem moded_rel (h : Compatible T f app H) (μ : Mode) :
    ((moded h).rel μ).toSafeRel = relation T f app := by cases μ <;> rfl

end Silmaril.SSA.MixedDesignations
