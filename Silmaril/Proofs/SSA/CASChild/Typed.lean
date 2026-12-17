module

public import Silmaril.Proofs.SSA.CASChild.Choice
public import Silmaril.Proofs.SSA.CASChild.Deadlock

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

open Designated.Ref CASChoiceTyping
open CASContinuation (Context start)
open CASTypedContext (At Initial physical erase_plug)

private theorem unpack {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {M : Machine A (S.withView A) (Mem A)} {c : St A S X × Views A} {m : Mem A}
    (nf : ¬ RPoolFaults M c m) :
    (outR M c m).map (fun O => Option.map (over A).eraseRun '' O) =
      some {o | (∃ B x n, RPoolExits M c m B x n ∧ some (Res.mk B (x, erase n)) = o) ∨
        (RPoolDiverges M c m ∧ o = none)} := by
  rw [outR, ite_eq_right nf, Option.map_some]
  apply congrArg some
  ext o
  constructor
  · rintro ⟨_, (⟨B, x, n, p, rfl⟩ | ⟨div, rfl⟩), rfl⟩
    · exact .inl ⟨B, x, n, p, by rw [Option.map_some, Over.eraseRun_mk]; rfl⟩
    · exact .inr ⟨div, rfl⟩
  · rintro (⟨B, x, n, p, rfl⟩ | ⟨div, rfl⟩)
    · exact ⟨_, .inl ⟨B, x, n, p, rfl⟩, by rw [Option.map_some, Over.eraseRun_mk]; rfl⟩
    · exact ⟨_, .inr ⟨div, rfl⟩, rfl⟩

theorem project {c d : Cfg A X} {m n : Mem A} (h : Same c m d n) :
    (outR (Atomic.mach A) c m).map (fun O => Option.map (over A).eraseRun '' O) =
      (outR (Atomic.mach A) d n).map (fun O => Option.map (over A).eraseRun '' O) := by
  rw [unpack h.left, unpack h.right]
  apply congrArg some
  ext o
  cases o with
  | none => simpa using Iff.intro h.forward.diverges h.backward.diverges
  | some z => simpa [Returns] using Iff.intro (h.forward.returns z) (h.backward.returns z)

variable {P : Pure A} {τ σ : P.sig.Ty} {Ax : CAx P.threads} {F G : CAssn P.threads []}
    {φ ψ : Fx} {Q : CAssn P.threads [σ]} {C : Context P (.arr τ) (.arr σ)}
    {r s : CTm P.threads [] .nil (.arr τ) .reg} {V : RA.View A} {m : Mem A}

theorem transport (h : At P Ax F φ C Q ψ G) (hr : Typed P Ax F φ r) (hs : Typed P Ax F φ s)
    (init : Initial P G V m) (same : Same (physical P (C.plug r) V) m (physical P (C.plug s) V) m) :
    CASContinuation.Same (start P C r V) m (start P C s V) m := by
  have l := (erase_plug P h hr init).1
  have k := (erase_plug P h hs init).1
  have eq := (CASTypedContext.projected_iff P h hr hs init).mpr (project same)
  unfold CASContinuation.observed at eq
  rw [unpack l, unpack k] at eq
  have both := Set.ext_iff.mp (Option.some.inj eq)
  refine ⟨?_, iff_of_false l k, ?_, ?_⟩
  · intro z; simpa [CASContinuation.Returns] using both (some z)
  · simpa using both none
  · exact (erase_deadlocks (C.plug r) V m l).trans
      ((Iff.intro same.forward.deadlocks same.backward.deadlocks).trans (erase_deadlocks (C.plug s) V m k).symm)

end
end SSA.CASChild.Proofs
