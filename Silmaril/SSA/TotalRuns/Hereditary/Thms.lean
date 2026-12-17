module

public import Silmaril.SSA.TotalRuns.Hereditary.Defs
public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelowRo.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
import Silmaril.Proofs.SSA.TotalRuns.Hereditary.Region

/-!
# Hereditary total correctness on SC runs

Independent proofs of **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§10.4–10.5, decision 76.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/hereditary-end.md`.
-/

public section
universe u
namespace SSA.TotalRuns.Hereditary
section Trees

open Pool SC.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}

variable (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) f, ∀ p ∈ sem f, π • p ∈ sem (π • f))

variable {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q} {D U : Finset A}
  {T : Tbl A W F} {i : A} {o : Option F} {c : Tree (thrSigF A F S).R X} {p g : Part A W F}

include hw hp he hi hs

/-- Run validity of every live thread implies soundness beside any
named observer. The outbox, table and residual part may be nonempty. -/
theorem sound {σ : Cfg A S W F X}
    (kn : Known E D σ q) (fit : Fits sem σ (E.part q)) (val : ThreadwiseValid M sem D σ) :
    Sound M sem E (D, σ, q) :=
  Proofs.sound hw hp he hi hs kn fit val

/-- Several live trees may start together with arbitrary compatible table
entries, outbox, rest and observer. At every reachable observer endpoint
there is no autonomous divergence. No I0 or lock ownership premise. -/
theorem pool_not_divAt {σ : Cfg A S W F X}
    (kn : Known E D σ q) (fit : Fits sem σ (E.part q)) (all : EachTotCl M sem lvl D σ)
    (q' : E.Q) : ¬ DivAt M sem E D σ q q' :=
  Proofs.pool_not_divAt hw hp he hi hs kn fit all q'

/-- No finite interaction leads to autonomous divergence. The observer
may move and the thread may stop. No global nonblocking assumption. -/
theorem not_divAt {R : PostT A W F X} {Sp : PostP A W F} {m : WithTop ℕ} {O : Finset ℕ}
    (h : TotCl M sem lvl R Sp D c p m O) (sub : D ⊆ U)
    (st : Start E U T i p o q) (stop : StopOk sem (fun V => {r | ∃ O', r ∈ Sp O' V}) o)
    (fit : Fits sem (Cfg.one T i c p o) (E.part q)) (q' : E.Q) :
    ¬ DivAt M sem E U (Cfg.one T i c p o) q q' :=
  Proofs.not_divAt hw hp he hi hs h sub st stop fit q'

/-- A fitting start rules out the bottom alternative in the order on returns. -/
theorem not_le_bot {R : PostT A W F X} {m : WithTop ℕ} {O : Finset ℕ}
    (start : HasStart S X sem D p) (h : TotCl M sem lvl R (fun _ _ => ∅) D c p m O) :
    ¬ LeRet M sem D c ⊥ p :=
  Proofs.not_le_bot hw hp he hi hs start h

/-- The hereditary read-only case of §10.5 always has a return bound
at a part with a fitting start. No I0 or restriction on exit locksets. -/
theorem ends_of_ro {R : PostT A W F X} {m : WithTop ℕ} {O : Finset ℕ}
    (start : HasStart S X sem D p) (h : TotCl M sem lvl R (fun _ _ => ∅) D c p m O)
    (ro : RoR M sem D c p) : ∃ x, LeRet M sem D c (Tree.ret x) p :=
  ro.resolve_right (not_le_bot hw hp he hi hs start h)

/-- Even after an arbitrary finite prefix, the still pool cannot be
dead with a live thread. Start and return with no lock obligation. -/
theorem not_stuckAt (nb : ∀ a w, M.step a w ≠ some ∅) {R : PostT A W F X}
    (h : TotCl M sem lvl R (fun _ _ => ∅) D c p ⊤ ∅) (sub : D ⊆ U)
    (endPost : ∀ O V y, y ∈ R O V → O = ∅) (free : NoHeld p) (frame : NoHeld g)
    (st : Start (Pool.Env.still X g) U Tbl.nil i p none .unit)
    (fit : Fits sem (Cfg.one Tbl.nil i c p none) g) :
    ¬ StuckAt M sem (Pool.Env.still X g) U (Cfg.one Tbl.nil i c p none) .unit .unit :=
  fun bad => Proofs.idle hw hp he hi hs nb h sub endPost free frame st fit ⟨_, .inr ⟨trivial, bad⟩⟩

variable {Q : Set (X × Part A W F)} {s : Finset A} {P : Set W}

omit hp hs in
/-- The partial scheduler triple already follows from run validity
with no root stop. The reservation may depend on the owned world. -/
theorem partial_triple (supported : Supports (↑s : Set A) Q)
    (h : ∀ w ∈ P, ∃ D, ValidRuns M sem (fun _ => Q) (fun _ => ∅) D c (w, emp)) :
    M.withSched.Triple (run (St.init (Tree.forget c))) P (Machine.plus Q) :=
  Proofs.partial_triple hw he hi supported h

/-- The end theorem for a closed tree. The larger reservation and
upper prefix of a replacement can vary at every hereditary stage. -/
theorem total_triple (nb : ∀ a w, M.step a w ≠ some ∅) (supported : Supports (↑s : Set A) Q)
    (h : ∀ w ∈ P, ∃ D, TotCl M sem lvl (retPost True Q) (fun _ _ => ∅) D c (w, emp) ⊤ ∅) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) P (Machine.plus Q) :=
  Proofs.total_triple hw hp he hi hs nb supported fun w mem =>
    let ⟨D, stage⟩ := h w mem
    ⟨D, _, stage, fun _ _ _ y => ⟨y.1, y.2 trivial⟩⟩

end Trees

section Region
open _root_.SSA.Ref _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Y : S.Ty} {φ : Fx} {P : CAssn T []} {Q : CAssn T [Y]}
  {r : CTm T [] .nil (.arr Y) .reg} {Pre : Set W}

/-- The closed-region theorem from hereditary validity at the initial holding. -/
theorem closed_region (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (localAct : ∀ a, I.mach.LocalAct a) (nb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hr : (scTotCl T).ValidReg (.arr Y ((Designated.Ref.obsA T [Y] ⊤ ∅).star Q) φ) r P)
    (entry : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart A W T.Fml) ∈ P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal (run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  Proofs.closed_region hw he hi localAct nb hr entry

/-- Strengthen a hereditarily valid read-only region by an invariant and a
separating frame. Only the exit assertion must ignore the lockset. One
fitting start per admissible holding suffices. No I0 assumption. -/
theorem ro_inv {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P J F : CAssn T Γ}
    (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (localAct : ∀ a, I.mach.LocalAct a) (indep : ∀ γ x, NoLockset (L.at γ x))
    (st : ∀ γ q, q ∈ P.sat γ → Pool.HasStart I.sig (I.lab l) T.sem ∅ q.1)
    (valid : (scTotCl T).ValidReg L r P)
    (ro : ∀ γ q, q ∈ P.sat γ → ∀ D, supp γ ⊆ D → supp q.1 ⊆ D → Pool.RoR I.Mt T.sem D (r.den γ) q.1)
    (φ : Fx) : (scTotCl T).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F) :=
  Proofs.ro_inv hw he hi localAct indep st valid ro φ

open Designated.SC.Std

/-- All machine hypotheses are theorems for the designated standard heap. -/
theorem standard {Y : SSA.Std.sigD16.Ty} {P : CAssn (thr A) []} {Q : CAssn (thr A) [Y]}
    {r : CTm (thr A) [] .nil (.arr Y) .reg} {Pre : Set (Heap A)}
    (hr : (scTotCl (thr A)).ValidReg (.arr Y ((Designated.Ref.obsA (thr A) [Y] ⊤ ∅).star Q) φ) r P)
    (entry : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart A (Heap A) (thr A).Fml) ∈ P.sat .unit) :
    (model A).Mt.withSched.TripleTotal (run (St.init (Tree.forget (r.den .unit))))
      Pre (Machine.plus (exitPostT Q)) :=
  closed_region Heap.w1 SSA.Std.equivariantD16 SSA.Std.noInventD16 SSA.Std.localActD16 not_blocked hr entry

end Region
end SSA.TotalRuns.Hereditary
