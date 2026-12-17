module

public import Silmaril.SSA.StandardClosedRuns.Framing.Defs
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms

/-! Silmaril's decomposition of Neel Krishnaswami's extended outcomes. -/

public section

universe u

namespace SSA.StandardClosedRuns

open Nom

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A X]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {c d : Tree S.R X} {w : W}

/-- Equal extended observations alone allow two faults. Excluding one is sufficient. -/
theorem Proofs.agreement_iff : Agreement M c d w ↔
    M.outPlus c w = M.outPlus d w ∧ ¬ M.Faults c w := by
  constructor
  · intro a
    have eq : M.out c w = M.out d w := Machine.out_eq_iff.mpr
      ⟨iff_of_false a.left a.right, fun _ => ⟨a.exitsTo, a.diverges⟩⟩
    exact ⟨by rw [Machine.outPlus, Machine.outPlus, eq, a.blocked], a.left⟩
  · rintro ⟨eq, safe⟩
    have out : M.out c w = M.out d w := by
      rw [V4b3f8f5b.Machine.out_eq_map_outPlus, V4b3f8f5b.Machine.out_eq_map_outPlus, eq]
    obtain ⟨fault, rest⟩ := Machine.out_eq_iff.mp out
    refine ⟨safe, fun h => safe (fault.mpr h), (rest safe).1, (rest safe).2, ?_⟩
    rw [Machine.outPlus, Machine.outPlus, ← out, Machine.out, ite_eq_right safe] at eq
    have marker := Set.ext_iff.mp (Option.some.inj eq) none
    simpa using marker

end SSA.StandardClosedRuns

namespace SSA.V4b3f8f5b.SC.Pool

open Nom SepAlg SSA.Pool StandardClosedRuns.Proofs
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] [Nominal A X]
  {S H : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {Φ : Fill A S F H → Tree (thrSigF A F S).R X} {D K s : Finset A} {p : Part A W F}
  {Q : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}

/-- Enlarge the initial knowledge without changing either indexed post. -/
theorem _root_.SSA.StandardClosedRuns.Proofs.mono (test : HoledRuns M sem ty Φ Q Sp D p) (incl : D ⊆ K) :
    HoledRuns M sem ty Φ Q Sp K p := by
  induction test generalizing K with
  | tree v => exact .tree (v.mono incl)
  | hole hj hp hg hv hq => exact .hole hj hp (hg.trans incl) (hv.trans incl) hq
  | bind hs support _ next first _ =>
    exact .bind (hs.trans incl) support (first incl)
      fun D' z p' hd => next D' z p' (incl.trans hd)
  | fork precise own join hs act support _ _ child parent =>
    refine .fork precise own join (hs.trans incl) (act.mono incl) support ?_ ?_
    · exact fun a ha x y hp hj =>
        child a (fun h => ha (incl h)) x y hp hj (Finset.insert_subset_insert a incl)
    · exact fun a ha x y z hp hj hk =>
        parent a (fun h => ha (incl h)) x y z hp hj hk (Finset.insert_subset_insert a incl)
  | loop grow post hs support rounds arg start _ =>
    exact .loop grow post (hs.trans incl) support rounds (arg.mono incl) (grow _ _ incl start)
  | conseq _ hr hs ih => exact .conseq (ih incl) hr hs

variable {r r' : Fill A S F H} {h f w : W}

/-- Even a test initially unaware of the frame and filling support gives the same outcomes. -/
theorem _root_.SSA.StandardClosedRuns.Proofs.outPlus (e : Fill.CtxEqRuns M sem ty s r r')
    (test : HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp)) (frame : Join h f w) :
    M.withSched.outPlus (run (St.init (Φ r).forget)) w =
      M.withSched.outPlus (run (St.init (Φ r').forget)) w := by
  let K := (D ∪ s) ∪ (supp h ∪ supp f : Finset A)
  exact e.2.2 X Φ Q K h f w (mono test (Finset.subset_union_left.trans Finset.subset_union_left))
    (Finset.subset_union_right.trans Finset.subset_union_left)
    (Finset.subset_union_left.trans Finset.subset_union_right)
    (Finset.subset_union_right.trans Finset.subset_union_right) frame

/-- A typing and the substitution laws already exclude faults. I0 is unnecessary. -/
theorem _root_.SSA.StandardClosedRuns.Proofs.not_faults (hr : Fill.HasRuns M sem ty s r)
    (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
    (hf : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (test : HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp)) (frame : Join h f w) :
    ¬ M.withSched.Faults (run (St.init (Φ r).forget)) w := by
  let K := (D ∪ s) ∪ (supp h : Finset A)
  have e := mono test (K := K) (Finset.subset_union_left.trans Finset.subset_union_left)
  exact SSA.SC.Pool.validRuns_not_faults hw he
    (e.valid hw hp he hi hf hr (Finset.subset_union_right.trans Finset.subset_union_left))
    Finset.subset_union_right frame

end SSA.V4b3f8f5b.SC.Pool
