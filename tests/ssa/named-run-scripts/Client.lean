module

import Silmaril.SSA.NamedRunScripts.Thms
import Silmaril.SSA.PoolScripts.Standard.Thms

/-! Using the (T1) observer at a cut of Krishnaswami's standard SC pool. -/

namespace SSA.NamedRunScripts.Client

open Nom Pool PoolScripts Designated.SC.Std
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

local notation "M" => Designated.Ref.Model.Mt (model A)
local notation "F" => Designated.Ref.ThrModel.Fml (thr A)
local notation "sem" => Designated.Ref.ThrModel.sem (thr A)

variable {w : Script A (Heap A) (thr A).Fml X} {D H : Finset A}

/-- A recorded stream beside supported siblings supplies (T1) automatically.
The backing stays out of the observer. -/
theorem recorded_stream {E : Pool.Env A (Heap A) F X} [MulAction (FinPerm A) E.Q]
    {q : ℕ → Side (model A).sig E} {xs : ℕ → Core A (model A).sig (Heap A) F X}
    (hen : E.Named D) (hq : Supports (↑D : Set A) (q 0))
    (rc : Recording M sem E w xs q) (live : ∀ i, w.active i) :
    (observer w D).Named ∅ ∧ Realizes w D (observer w D) (w.atPos D) ∧
      (sys M sem (observer w D)).Inf ((xs 0).withEnv (w.atPos D 0)) := by
  have hv := rc.toBacking.visible Heap.w1 (Designated.Ref.Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_noInvent hen hq (fun j _ _ _ => live j)
  exact ⟨named hv, realizes hv, (rc.play D (allow := fun _ => True) trivial).inf live⟩

/-- Transfer progress at a cut whose initial names may themselves have
been renamed. H need only contain the images the observer remembers
and satisfy the usual order and one-thread start requirements. -/
theorem resume_renamed {i : ℕ} {π : FinPerm A} {d : Finset A}
    {c c' : Tree (thrSigF A F (model A).sig).R X} {p : Part A (Heap A) F} {a : A}
    (hv : Visible w D) (live : ∀ k < i, w.active k)
    (ord : LeRet M sem d c c' p) (hd : d ⊆ H) (ha : a ∈ H) (hp : supp p ⊆ H)
    (seen : (w.seen D i).map π.toEmbedding ⊆ H)
    (fit : Fits sem (Cfg.one Tbl.nil a c p none) (π • w.frame i))
    (inf : Infs M sem (observer w D) H (Cfg.one Tbl.nil a c p none) (π • w.atPos D i)) :
    Infs M sem (observer w D) H (Cfg.one Tbl.nil a c' p none) (π • w.atPos D i) :=
  (order_at (o := none) hv live ord hd ha Tbl.supports_nil hp (fun _ eq => by cases eq)
    (fun _ => rfl) seen fit).le.infs inf

/-- From the literal start, recover *one* play for all reads. It is
already in the format consumed by PoolScripts.Standard.replay. -/
theorem recover {s : Core A (model A).sig (Heap A) F X}
    (inf : (sys M sem (observer w D)).Inf (s.withEnv (w.atPos D 0))) :
    (∀ i, w.active i) ∧ ∃ xs ps, xs 0 = s ∧ Play M sem w D (fun π => ∀ a ∈ D, π a = a) xs ps :=
  inf_iff.mp (inf_test_iff.mp inf)

end SSA.NamedRunScripts.Client
