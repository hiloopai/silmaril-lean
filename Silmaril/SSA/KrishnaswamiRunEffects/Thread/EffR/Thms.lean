module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunEffects.Thread.EffR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffR.lean
   Revision 4b7f6b5085ac930ff26a10957c82338f8e0799eb. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

section Stuck

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_stuckAt_ret' {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {o : Option Fml} {q q' : E.Q}
    (hF : Fits sem (Cfg.one T t (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p o) (E.part q)) :
    ¬ StuckAt M sem E D (Cfg.one T t (Tree.ret x) p o) q q' :=
  proof_not_stuckAt_ret' hF

end Stuck

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- The upper bound by bottom is equivalent to the absence of joint deadlock. -/
theorem nbR_iff : NbR M sem Sp D c p ↔
    ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q → StopOk sem Sp o →
      Fits sem (Cfg.one T t c p o) (E.part q) → ∀ q',
        ¬ StuckAt M sem E D₁ (Cfg.one T t c p o) q q' :=
  proof_nbR_iff

namespace NbR

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem bot (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    NbR M sem Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
  ShowsStuckS.refl Sp D ⊥ p

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem ret (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (x : X) (p : Part 𝔸 W Fml) :
    NbR M sem Sp D (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p :=
  proof_ret Sp D x p

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem of_le (h : ShowsStuckS M sem Sp D c' c p) (hn : NbR M sem Sp D c p) :
    NbR M sem Sp D c' p :=
  proof_of_le h hn

theorem of_leR (h : LeR M sem Sp D c' c p) (hn : NbR M sem Sp D c p) : NbR M sem Sp D c' p :=
  proof_of_leR h hn

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem mono (h : NbR M sem Sp D c p) (hD : D ⊆ D') : NbR M sem Sp D' c p :=
  proof_mono h hD

theorem forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s : Finset 𝔸} (hc : Supports (↑D : Set 𝔸) c) (h : NbR M sem Sp (D ∪ s) c p) :
    NbR M sem Sp D c p :=
  ShowsStuckS.forget hW hE hsem hc (fun π _ => Tree.smul_bot π) h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem stop_mono (h : NbR M sem Sp' D c p) (hS : ∀ D, Sp' D ⊆ Sp D) : NbR M sem Sp D c p :=
  fun E _ D₁ q t T o hD hK hSt => h E D₁ q t T o hD hK (hSt.mono hS)

end NbR

namespace RoR

theorem of_le (h : LeRet M sem D c' c p) (hr : RoR M sem D c p) : RoR M sem D c' p :=
  proof_of_le h hr

theorem mono (h : RoR M sem D c p) (hD : D ⊆ D') : RoR M sem D' c p :=
  proof_mono h hD

theorem nbR (h : RoR M sem D c p) : NbR M sem (fun _ => ∅) D c p :=
  proof_nbR h

theorem detR (h : RoR M sem D c p) : DetR M sem D c p :=
  proof_detR h

end RoR

namespace DetR

theorem of_le (h : LeRet M sem D c' c p) (hd : DetR M sem D c p) : DetR M sem D c' p :=
  proof_of_le h hd

theorem mono (h : DetR M sem D c p) (hD : D ⊆ D') : DetR M sem D' c p :=
  proof_mono h hD

theorem forget {s : Finset 𝔸} (h : DetR M sem (D ∪ s) c p) : DetR M sem D c p := by
  obtain ⟨s', c₀, hs, hdet, hle⟩ := h
  rw [Finset.union_assoc] at hs hle
  exact ⟨s ∪ s', c₀, hs, hdet, hle⟩

end DetR

namespace UnitR

theorem of_le {π : Pred} (h : LeRet M sem D c' c p) (hu : UnitR M sem π D c p) :
    UnitR M sem π D c' p :=
  proof_of_le h hu

theorem mono {π : Pred} (h : UnitR M sem π D c p) (hD : D ⊆ D') : UnitR M sem π D' c p :=
  proof_mono h hD

theorem of_ro (h : RoR M sem D c p) (π : Pred) : UnitR M sem π D c p :=
  proof_of_ro h π

end UnitR

theorem EquivRet.roR_iff (h : EquivRet M sem D c c' p) : RoR M sem D c p ↔ RoR M sem D c' p :=
  ⟨RoR.of_le h.2, RoR.of_le h.1⟩

theorem EquivRet.detR_iff (h : EquivRet M sem D c c' p) :
    DetR M sem D c p ↔ DetR M sem D c' p :=
  ⟨DetR.of_le h.2, DetR.of_le h.1⟩

theorem EquivR.nbR_iff (h : EquivR M sem Sp D c c' p) :
    NbR M sem Sp D c p ↔ NbR M sem Sp D c' p :=
  ⟨NbR.of_leR h.2, NbR.of_leR h.1⟩

theorem EquivRet.unitR_iff (h : EquivRet M sem D c c' p) (π : Pred) :
    UnitR M sem π D c p ↔ UnitR M sem π D c' p :=
  ⟨UnitR.of_le h.2, UnitR.of_le h.1⟩

end Pool

end SSA

-- Original SC spellings resolve to the same constants.

namespace SSA.SC.Pool
export _root_.SSA.Pool (DetR NbR RoR UnitR nbR_iff not_stuckAt_bot not_stuckAt_ret')
end SSA.SC.Pool

namespace SSA.SC.Pool.DetR
export _root_.SSA.Pool.DetR (forget mono of_le)
end SSA.SC.Pool.DetR

namespace SSA.SC.Pool.EquivR
export _root_.SSA.Pool.EquivR (nbR_iff)
end SSA.SC.Pool.EquivR

namespace SSA.SC.Pool.EquivRet
export _root_.SSA.Pool.EquivRet (detR_iff roR_iff unitR_iff)
end SSA.SC.Pool.EquivRet

namespace SSA.SC.Pool.NbR
export _root_.SSA.Pool.NbR (bot forget mono of_le of_leR ret stop_mono)
end SSA.SC.Pool.NbR

namespace SSA.SC.Pool.RoR
export _root_.SSA.Pool.RoR (detR mono nbR of_le)
end SSA.SC.Pool.RoR

namespace SSA.SC.Pool.UnitR
export _root_.SSA.Pool.UnitR (mono of_le of_ro)
end SSA.SC.Pool.UnitR
