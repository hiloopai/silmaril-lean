module

import Silmaril.SSA.KrishnaswamiProtocols.Thms

/-! Silmaril clients of Neel Krishnaswami’s atomic protocols at `1e57f9a6`. -/

open SSA Nom RAV RAV.Atomic
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

-- The free cell c need not belong to the program's initial set of known names.
example (c : 𝔸) :
    Protocols.ATriple isem iapp ∅ (bitAt (IFam 𝔸) (IFml 𝔸) c) (newlockAt (IFml 𝔸))
      (fun k => atTok (IFml 𝔸) 1 k (IFam.lock c)) :=
  (lockFam c).newlock_protocol isem_mono (flipSem.fam_precise c)

-- Retain a proof that used the old spinlock triple, even beside an independent resource.
example {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
    {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}
    {Q : Fam} {J F : VAssn 𝔸 Fam Fml} {k : 𝔸} {q : ℚ} {s : Finset 𝔸}
    (L : LockFam semR app Q J) (hm : semR.Mono) (hk : k ∈ s) (hF : F.Mono) :
    Protocols.ATriple semR app s (vstar (atTok Fml q k Q) F) (lockAt Fml k)
      (fun _ => vstar (vstar (atTok Fml q k Q) J) F) :=
  Protocols.ATriple.of_fixed ((L.lock hm hk).frame hF)

-- Concrete meaning discharges the hypotheses of the generic name-forgetting law.
example : XFam.Forget (Protocols.atFam (isem (𝔸 := 𝔸)) iapp) :=
  atFam_forget isem_smul iapp_smul

example (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (Atomic.mach 𝔸)
      (St.init (Tree.forget (lockUse (𝔸 := 𝔸) (IFml 𝔸))), Views.init V) m :=
  lockUse_not_faults m V

-- Rule out a concrete observation, with no assumption that every run terminates.
example (m m' : Mem 𝔸) (V V' : RA.View 𝔸) (N : Finset 𝔸) :
    ¬ RPoolExitsV (Atomic.mach 𝔸)
      (St.init (Tree.forget (flipAt (IFml 𝔸) (flipSem (𝔸 := 𝔸)).tok)), Views.init V)
      m N (Val.num 2) V' m' := by
  intro h
  rcases flipAt_exits_bit h with he | he <;> have := Val.num.inj he <;> omega

example {S : Sig} {W : Type} [NomSepAlg 𝔸 W] {I : Marked.Ref.Model 𝔸 S W} {Γ : Ctx S}
    (P Q : Marked.Ref.Assn I Γ) : P.star Q = Q.star P :=
  Marked.Ref.star_comm P Q

example {S : Sig} {K : Type} {src trg : K → S.Ty} {ε : Eff} {Γ : Ctx S} {A : S.Ty}
    (a : Tm S ε Γ A) : Tm (S.addOps K src trg) ε Γ A :=
  a.lift
