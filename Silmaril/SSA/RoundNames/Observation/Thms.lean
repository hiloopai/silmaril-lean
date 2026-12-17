module

public import Silmaril.SSA.RoundNames.Observation.Defs
public import Silmaril.SSA.RoundNames.Flow.Thms
import Silmaril.Proofs.SSA.RoundNames.Observation

public section
namespace SSA.Pool.RoundNames
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

open PoolTraces.History

variable {w : 𝔸} {E : Env 𝔸 W Fml X} {T : Tbl 𝔸 W Fml}

/-- Construct the initial private support without bounding the table. -/
theorem apart_one {s : Finset 𝔸} {a : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (avoid : w ∉ s) (id : a ∈ s)
    (code : Supports (↑s : Set 𝔸) c) (part : supp p ⊆ s)
    (token : ∀ Q, o = some Q → supp Q ⊆ s) :
    Apart w (Cfg.one T a c p o) :=
  Proofs.apart_one avoid id code part token

/-- Even if the environment knows the secret, a private step cannot
put it into a clean table or obtain it from such a table. -/
theorem clean_step (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {D B N : Finset 𝔸} {g t} {σ τ : Cfg 𝔸 S W Fml X} (known : Supports (↑D : Set 𝔸) σ)
    (safe : ¬ LFault M sem D σ) (fresh : Disjoint B D) (h : Step M sem σ g t B N τ)
    (mem : w ∈ D) (clean : Apart w σ ∧ ¬ Stored w σ.toTbl) :
    Apart w τ ∧ ¬ Stored w τ.toTbl :=
  Proofs.clean_step hw hm hi known safe fresh h mem clean

theorem clean_move {σ τ : Cfg 𝔸 S W Fml X} {l g g'}
    (h : Move sem σ g l τ g') (clean : Apart w σ ∧ ¬ Stored w σ.toTbl) :
    w ∉ l.given ∧ (w ∉ deposited l → Apart w τ ∧ ¬ Stored w τ.toTbl) :=
  Proofs.clean_move h clean

variable [MulAction (FinPerm 𝔸) E.Q]

/-- One labelling works for every legal prefix, including all prefixes
of an infinite run. Global freshness excludes the entire initial budget. -/
theorem annotate_run (hw : NomSepAlg.W1 𝔸 W)
    (f : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q)
    (known : Known E (f 0).1 (f 0).2.1 (f 0).2.2)
    (safe : ∀ t, (sys M sem E).Reach (f 0) t → ¬ LFault M sem t.1 t.2.1) :
    ∃ (B : ℕ → Finset 𝔸) (l : ℕ → MvLbl 𝔸 W Fml X), ∀ n,
      (∀ i ≤ n, (sys M sem E).tr (f i) (f (i+1))) →
      Tick M sem (f n).2.1 (f (n+1)).2.1 (B n) (l n) ∧ Disjoint (B n) (f 0).1 :=
  Proofs.annotate_run hw f known safe

/-- Name accounting for a concrete native history. The environmental
heap may hold the atom throughout. A quiet update does not supply it. -/
theorem along_source (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {x y : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {word : List (Event E)}
    (path : Along M sem E word x y)
    (known : Known E x.1 x.2.1 x.2.2) (initial : Apart w x.2.1) (mem : w ∈ x.1)
    (safe : ∀ t, (sys M sem E).Reach x t → ¬ LFault M sem t.1 t.2.1) :
    PriorSource w x.2.1.toTbl word ∧
      (¬ Supplied w x.2.1.toTbl word → Apart w y.2.1 ∧ ¬ Stored w y.2.1.toTbl) :=
  Proofs.along_source hw hm hi path known initial mem safe

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {A D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {t : 𝔸} {o : Option Fml} {q : E.Q} {word : List (Event E)}

/-- Observable (NI). The source may retain w. The target does not.
Its validity excludes a read using only a frame, and finite coverage
yields the identical public history, even for hidden target schedules. -/
theorem leR_source (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    (ord : LeR M sem Sp A c c' p) (more : A ⊆ D) (start : Start E D T t p o q)
    (stop : StopOk sem Sp o) (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (apart : Apart w (Cfg.one T t c' p o)) (mem : w ∈ D)
    {y} (source : Along M sem E word (D, Cfg.one T t c p o, q) y) :
    PriorSource w T word :=
  Proofs.leR_source hw hm hi ord more start stop fit apart mem source

section Standard
variable {𝔸 Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)} {E : Env 𝔸 (Heap 𝔸) Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {T : Tbl 𝔸 (Heap 𝔸) Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 (Heap 𝔸) Fml)} {A D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml (Std.asig 𝔸)).R X} {p : Part 𝔸 (Heap 𝔸) Fml}
  {t w : 𝔸} {o : Option Fml} {q : E.Q} {word : List (Event E)}

/-- The standard SC heap discharges the model laws. -/
theorem standard_source (ord : LeR (Std.mach 𝔸) sem Sp A c c' p) (more : A ⊆ D)
    (start : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (apart : Apart w (Cfg.one T t c' p o)) (mem : w ∈ D)
    {y} (source : Along (Std.mach 𝔸) sem E word (D, Cfg.one T t c p o, q) y) :
    PriorSource w T word :=
  leR_source Heap.w1 (fun a => (Std.localAct a).persAct) Std.noInvent
    ord more start stop fit apart mem source

end Standard

end SSA.Pool.RoundNames
