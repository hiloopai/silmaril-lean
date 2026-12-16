module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Inv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Inv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Inv.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

namespace Over

variable (R : Over M Mem)

variable {R}

namespace CurAt

variable {V V' : RA.View 𝔸} {h h₁ h₂ : W} {m m' : Mem}

/-- Currency goes to a part. -/
theorem sub (hc : R.CurAt V h m) (hs : Sub h₁ h) : R.CurAt V h₁ m :=
  proof_sub hc hs

/-- Currency goes to the product of two parts, if the product is a part of the erased memory. -/
theorem join (hc₁ : R.CurAt V h₁ m) (hc₂ : R.CurAt V h₂ m) (hj : Join h₁ h₂ h)
    (hs : Sub h (R.erase m)) : R.CurAt V h m :=
  proof_join hc₁ hc₂ hj hs

/-- Currency of a part of the frame goes to another memory with the same frame. -/
theorem frame {p p' g : Mem} (hc : R.CurAt V h m) (hj : Join p g m)
    (hs : Sub h (R.erase g)) (hj' : Join p' g m') : R.CurAt V h m' :=
  proof_frame hc hj hs hj'

end CurAt

end Over

omit [Infinite 𝔸] in
theorem untid_self (t₀ : 𝔸) : untid t₀ t₀ = Thr.main :=
  proof_untid_self t₀

omit [Infinite 𝔸] in
theorem untid_of_ne {t₀ t : 𝔸} (h : t ≠ t₀) : untid t₀ t = Sum.inl t :=
  proof_untid_of_ne h

omit [Infinite 𝔸] in
theorem untid_inj {t₀ t t' : 𝔸} (h : untid t₀ t = untid t₀ t') : t = t' :=
  proof_untid_inj h

omit [Infinite 𝔸] in
theorem untid_ne {t₀ t t' : 𝔸} (h : t ≠ t') : untid t₀ t ≠ untid t₀ t' :=
  fun e => h (untid_inj e)

section Inv

open Pool

variable {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸}
  {σs : St 𝔸 S X} {σ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The thread with the id of a thread of the scheduler is that thread. -/
theorem untid_tid (hc : Corr t₀ D σs σ) {i : Thr 𝔸} (hi : i ∈ σs.threads) :
    untid t₀ (tid t₀ i) = i :=
  proof_untid_tid hc hi

variable {R : Over M Mem}

/-- The invariant holds of a closed program whose tree is safe with its part, at a view that is
current for the part of the memory over it. -/
theorem RInv.init {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} {m : Mem}
    {V : RA.View 𝔸} (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.closed t₀ c k) g (R.erase m, τ)) (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D)
    (hc : R.CurAt V k.1 m) :
    RInv R sem t₀ g D (St.init (Tree.forget c), Views.init V) m (Cfg.closed t₀ c k) :=
  RInv.proof_init hs hF hτ ht₀ hc

/-- **A related configuration has no race.**  It faults only if the SC pool faults from the erased
memory: an action of a thread does not fault at the view of the thread, since the view is
current for the part of the thread and the action is safe from that part. -/
theorem RInv.not_fault {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hI : RInv R sem t₀ g D c m σ) (hsc : ¬ M.PoolFault c.1 (R.erase m)) :
    ¬ RPoolFault R.MR c m :=
  RInv.proof_not_fault hI hsc

end Inv

end RAV

end SSA
