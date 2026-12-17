module

public import Silmaril.SSA.RoundNames.Access.Defs
public import Silmaril.SSA.RoundNames.Observation.Thms
import Silmaril.Proofs.SSA.RoundNames.Capability
import Silmaril.Proofs.SSA.RoundNames.Access

public section
namespace SSA.Pool.RoundNames
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable {σ : Cfg 𝔸 S W Fml X} {g r : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Every outside share suffices when the lock is free. Agreement
forces both the formula and the held bit, even for a fractional share. -/
theorem can_acquire (fit : Fits sem σ g) (free : σ.lk.val a = some (Q, .free r))
    (share : a ∈ g.2.2.1.dom) :
    ∃ g', TAct sem σ.toTbl g (.acquire a r) (σ.toTbl.lkIns a (Q, .held)) g' :=
  Proofs.can_acquire fit free share

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Agreement likewise supplies the exact formula of a stopped thread. -/
theorem can_join (fit : Fits sem σ g) (stopped : σ.th.val a = some (Q, .stopped r))
    (handle : a ∈ g.2.1.dom) :
    ∃ g', TAct sem σ.toTbl g (.join a r) (σ.toTbl.thDel a) g' :=
  Proofs.can_join fit stopped handle

variable {T T' : Tbl 𝔸 W Fml} {g' : Part 𝔸 W Fml}

theorem acquire_requires (h : TAct sem T g (.acquire a r) T' g') : a ∈ g.2.2.1.dom :=
  Proofs.acquire_requires h

/-- Destruction also requires a share, in fact the whole cell. -/
theorem destroy_requires (h : TAct sem T g (.destroy a r) T' g') : a ∈ g.2.2.1.dom :=
  Proofs.destroy_requires h

/-- At the instant of a deposit the acting part does keep a share. -/
theorem deposit_share (h : TAct sem T g (.release a r) T' g' ∨
    ∃ R, TAct sem T g (.newlock a R r) T' g') : a ∈ g'.2.2.1.dom :=
  Proofs.deposit_share h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A whole cell in any one slot excludes even fractional shares
in all the others, including all live threads in a forked pool. -/
theorem exclusive_slot (fit : Fits sem σ g) {i j : Slot 𝔸} (hi : i ∈ σ.slots)
    (hj : j ∈ σ.slots) (diff : i ≠ j) {b : Bool}
    (key : Sub (cell W a (LCell.full b Q)) (σ.part g i)) : a ∉ (σ.part g j).2.2.1.dom :=
  Proofs.exclusive_slot fit hi hj diff key

open PoolTraces.History

variable {w : 𝔸} {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}

variable {T : Tbl 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {A : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q}
  {word : List (Event E)} {y : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

/-- Potential disclosure, even along a finite chain of nested locks and
stopped entries, needs a prior source. Only finite covers and target
validity are used. The source need not be valid. -/
theorem covers_access (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    (cover : CoversAt M sem D (Cfg.one T t c p o) (Cfg.one T t c' p o) (E.part q))
    (valid : ValidRuns M sem (fun _ => Set.univ) Sp A c' p) (more : A ⊆ D)
    (start : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (apart : Apart w (Cfg.one T t c' p o)) (mem : w ∈ D)
    (source : Along M sem E word (D, Cfg.one T t c p o, q) y)
    (read : Access sem w y.2.1.toTbl (E.part y.2.2)) : Supplied w T word :=
  Proofs.covers_access hw hm hi cover valid more start stop fit apart mem source read

/-- Use the native run order for the test, including the case where
the original observer has no further moves. -/
theorem leR_access (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    (ord : LeR M sem Sp A c c' p) (more : A ⊆ D)
    (start : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (apart : Apart w (Cfg.one T t c' p o)) (mem : w ∈ D)
    (source : Along M sem E word (D, Cfg.one T t c p o, q) y)
    (read : Access sem w y.2.1.toTbl (E.part y.2.2)) : Supplied w T word :=
  Proofs.leR_access hw hm hi ord more start stop fit apart mem source read

section Standard
variable {𝔸 Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)} {E : Env 𝔸 (Heap 𝔸) Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {T : Tbl 𝔸 (Heap 𝔸) Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 (Heap 𝔸) Fml)} {A D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml (Std.asig 𝔸)).R X} {p : Part 𝔸 (Heap 𝔸) Fml}
  {t w : 𝔸} {o : Option Fml} {q : E.Q} {word : List (Event E)}

/-- The standard SC heap discharges the model laws. -/
theorem standard_access (ord : LeR (Std.mach 𝔸) sem Sp A c c' p) (more : A ⊆ D)
    (start : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (apart : Apart w (Cfg.one T t c' p o)) (mem : w ∈ D)
    {y} (source : Along (Std.mach 𝔸) sem E word (D, Cfg.one T t c p o, q) y)
    (read : Access sem w y.2.1.toTbl (E.part y.2.2)) : Supplied w T word :=
  leR_access Heap.w1 (fun a => (Std.localAct a).persAct) Std.noInvent
    ord more start stop fit apart mem source read

end Standard

end SSA.Pool.RoundNames
