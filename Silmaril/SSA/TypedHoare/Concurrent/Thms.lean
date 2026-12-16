module

public import Silmaril.SSA.TypedHoare.Concurrent.Defs
public import Silmaril.SSA.TypedHoare.Completion.Thms
public import Silmaril.SSA.SeparationInstitution.Native.Machine
import Silmaril.Proofs.SSA.TypedHoare.Concurrent

/-! # Exact framed triples and soundness for scheduled SSA -/

public section

namespace Silmaril.SSA.TypedHoare.Concurrent

open _root_.SSA SSA.Nom SSA.Ref SSA.SepAlg Silmaril.Logic.Hoare.Typed
open scoped ProdAlg Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} {T : ThrModel I} (F : Frontend (Region T)) {i : F.program.Input} {o : F.program.Output}
  {p : Set (I.env (F.context i) × W)} {r : F.program.Code i o}
  {q : I.env (F.context i) → Set (I.lab (F.exits o) × W)}

theorem partial_iff :
    PartialCorrectness (logic F) p r q ↔
      ∀ γ, I.Mt.withSched.Triple (scheduled (F.lower r) γ) (slice p γ) (q γ) :=
  Proofs.partial_iff F

theorem total_iff :
    TotalCorrectness (logic F) p r q ↔
      ∀ γ, I.Mt.withSched.TripleTotal (scheduled (F.lower r) γ) (slice p γ) (q γ) :=
  Proofs.total_iff F

/-- The generic WLP and WP agree with Neel Krishnaswami's institutional
execution contracts on every environment, even when the syntax has loops. -/
theorem le_wlp_iff :
    p ≤ wlp (logic F) r q ↔ ∀ γ,
      SeparationInstitution.Native.Runs I.Mt.withSched .part (scheduled (F.lower r) γ) (slice p γ) (q γ) :=
  (partial_iff_le_wlp.symm.trans (partial_iff F)).trans
    (forall_congr' fun _ => (SeparationInstitution.Native.runs_iff I.Mt.withSched .part _ _ _).symm)

theorem le_wp_iff :
    p ≤ wp (logic F) r q ↔ ∀ γ,
      SeparationInstitution.Native.Runs I.Mt.withSched .tot (scheduled (F.lower r) γ) (slice p γ) (q γ) :=
  (total_iff_le_wp.symm.trans (total_iff F)).trans
    (forall_congr' fun _ => (SeparationInstitution.Native.runs_iff I.Mt.withSched .tot _ _ _).symm)

/-- For every compatible initial frame, every reachable prefix
admits a finite completion. The region supplies finite support. -/
theorem total_completion (ht : TotalCorrectness (logic F) p r q)
    {γ : I.env (F.context i)} {h g w : W} (hp : (γ, h) ∈ p) (j : Join h g w)
    {d : Tree (schedSig A I.sig).R (I.lab (F.exits o))} {v : W}
    (hr : I.Mt.withSched.Reaches (scheduled (F.lower r) γ) w d v) :
    ∃ B x w', I.Mt.withSched.Exits d v B x w' :=
  Proofs.total_completion F ht hp j hr

theorem total_exit (ht : TotalCorrectness (logic F) p r q)
    {γ : I.env (F.context i)} {h g w : W} (hp : (γ, h) ∈ p) (j : Join h g w) :
    ∃ B x w', I.Mt.withSched.Exits (scheduled (F.lower r) γ) w B x w' :=
  total_completion F ht hp j (.refl _ _)

/-- The usual return assertion carries an exclusive token with
no remaining obligations, beside any additional postcondition. -/
theorem Discharged.arr {Γ : Ctx S} {a : S.Ty} (Q : CAssn T (a :: Γ)) (φ : Fx) :
    Discharged (.arr a ((obsA T (a :: Γ) ⊤ ∅).star Q) φ) :=
  Proofs.discharged_arr Q φ

theorem Discharged.prod {Γ : Ctx S} {k l : S.LTy} {K : LTyR T.parts Γ k} {L : LTyR T.parts Γ l}
    (hK : Discharged K) (hL : Discharged L) : Discharged (.prod K L) := by
  rintro γ (x | y)
  · exact hK γ x
  · exact hL γ y

section Frame

variable {G : I.env (F.context i) → Set W} {sQ sG : I.env (F.context i) → Finset A}
  (hq : ∀ γ, Supports (↑(sQ γ) : Set A) (q γ)) (hg : ∀ γ, Supports (↑(sG γ) : Set A) (G γ))

include hq hg

theorem partial_frame (h : PartialCorrectness (logic F) p r q) :
    PartialCorrectness (logic F) (pre (fun γ => star (slice p γ) (G γ))) r
      (fun γ => starPost (q γ) (G γ)) :=
  (partial_iff F).mpr fun γ => ((partial_iff F).mp h γ).frame (hq γ) (hg γ)

theorem total_frame (h : TotalCorrectness (logic F) p r q) :
    TotalCorrectness (logic F) (pre (fun γ => star (slice p γ) (G γ))) r
      (fun γ => starPost (q γ) (G γ)) :=
  (total_iff F).mpr fun γ => ((total_iff F).mp h γ).frame (hq γ) (hg γ)

end Frame

variable [Nonempty T.Fml] (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
  {P : CAssn T (F.context i)} {L : LTyR T.parts (F.context i) (F.exits o)}

include he hw

/-- Open CSL safety implies safety of the scheduled region. -/
theorem of_valid (v : CValidReg L (F.lower r) P) (hp : p ⊆ entry P) :
    PartialCorrectness (logic F) p r (exit L) :=
  Proofs.of_valid F he hw v hp

/-- Total scheduling requires discharge of root obligations. -/
theorem of_valid_total (v : CValidRegT L (F.lower r) P) (hp : p ⊆ entry P) (hd : Discharged L) :
    TotalCorrectness (logic F) p r (exit L) :=
  Proofs.of_valid_total F he hw v hp hd

/-- The source rules discharge both abstract proof obligations. -/
theorem sound {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
    (hi : I.mach.NoInvent) (hw' : NomSepAlg.W2 A W)
    (hl : ∀ a, I.mach.LocalAct a) (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    Sound (proofs F Sg E Ax) :=
  Proofs.sound F he hw hi hw' hl hs

end Silmaril.SSA.TypedHoare.Concurrent
