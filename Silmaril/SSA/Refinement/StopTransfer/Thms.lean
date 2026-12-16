module

public import Silmaril.SSA.Refinement.StopTransfer.Defs
public import Silmaril.SSA.Refinement.RunValidityBridge.Posts
import Silmaril.Proofs.SSA.Refinement.StopTransfer.Transfer

/-!
# Stop guarantees under open refinement

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§§1.1, 4, 5, revision `5f29657e4c03b9bd407e591ba9a912bad3c82c35`.
Independent Silmaril solution for (R-s) after (O2). See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/stop-transfer.md`.

Finite coverage transports exact stopped resources. Stop guarantees thus
pass down the no-fault order for fixed posts and, under W1, for reflecting
indexed posts. `StopTransfer.Examples.Thms` shows why growth alone fails.
-/

public section

namespace SSA.Refinement.StopTransfer

universe u

open Nom Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {s : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p r : Part A W F}

variable {E : Pool.Env A W F X} {D : Finset A} {q : E.Q} {T : Tbl A W F}
  {t : A} {o : Option F} {x y : RunValidity.State S E}

/-- Match an actual principal stop above, with exactly the same part and
token formula. The new observer has a handle for an id outside any given finite
set. Its start adds just that id and a running entry. The final knowledge
and the rest of the pool need not match. Only finite coverage is used. -/
theorem match_stop [MulAction (FinPerm A) E.Q]
    (covers : ∀ (H : Pool.Env A W F X) [MulAction (FinPerm A) H.Q] B b i U o',
      s ⊆ B → Start H B U i p o' b → StopOk sem Sp o' → Fits sem (Cfg.one U i c p o') (H.part b) →
        ∀ b', Covers M sem H B (Cfg.one U i c p o') b b' → Covers M sem H B (Cfg.one U i d p o') b b')
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) x)
    (st : RunValidity.StopStep M sem E t r x y) (avoid : Finset A) :
    ∃ (a : A) (φ : F) (H : Pool.Env A W F X) (act : MulAction (FinPerm A) H.Q) (b : H.Q),
      letI := act
      let U := T.thIns a (φ, .running)
      a ∉ D ∪ avoid ∧ o = some φ ∧ Start H (insert a D) U a p o b ∧
        Fits sem (Cfg.one U a d p o) (H.part b) ∧
        ∃ x' y', (sys M sem H).Reach (insert a D, Cfg.one U a d p o, b) x' ∧
          RunValidity.StopStep M sem H a r x' y' :=
  Proofs.match_stop covers hd hk ho hf hr st avoid

/-- Possible deposits increase along finite refinement. No safety, fault
freedom, world law or equivariance hypothesis is needed on either tree. -/
theorem deposits_mono (h : ShowsFinS M sem Sp s c d p) :
    deposits M sem Sp s c p ⊆ deposits M sem Sp s d p :=
  Proofs.deposits_mono h

/-- An indexed stop post independent of extra known names reflects bounds. -/
theorem reflects_of_independent
    (hi : ∀ r K L, s ∪ supp r ⊆ K → s ∪ supp r ⊆ L → r ∈ Sp L → r ∈ Sp K) :
    Reflects s Sp :=
  fun r K L sub ok => hi r K (K ∪ L) sub (sub.trans Finset.subset_union_left)
    (ok _ Finset.subset_union_right)

/-- For growing posts this premise is precisely independence on supported parts. -/
theorem reflects_iff_of_monotone (hm : Monotone Sp) :
    Reflects s Sp ↔ ∀ r K L, s ∪ supp r ⊆ K → s ∪ supp r ⊆ L → r ∈ Sp L → r ∈ Sp K :=
  ⟨fun h r K L hk _ hr => h r K L hk (fun _ hd => hm hd hr), reflects_of_independent⟩

variable [∀ k, Nominal A (S.Arg k)] {tests : Set (Observations.Test A S W F X)}
  {Q : Set (Part A W F)} {P : Set (X × Part A W F)} {Post : Finset A → Set (X × Part A W F)}

/-- Even with indexed stop predicates, equality identifies the sets of possible deposits. -/
theorem deposits_eq (he : NoFault.EquivS M sem Sp s c d p) :
    deposits M sem Sp s c p = deposits M sem Sp s d p :=
  Set.Subset.antisymm (deposits_mono he.1.shows.finRev) (deposits_mono he.2.shows.finRev)

/-- On the no-fault domain, an exact characterization for fixed stop posts. -/
theorem fixed_iff (hc : NoFault.Domain M sem (fun _ => Q) s c p) :
    NoFault.Stops M sem (fun _ => Q) s c p ↔ deposits M sem (fun _ => Q) s c p ⊆ Q :=
  Proofs.fixed_iff hc

/-- Each possible deposit must eventually pass at all larger indices. Under
reflection and W1 this also suffices at every live principal stop. -/
theorem stops_iff (hw : NomSepAlg.W1 A W) (hi : Reflects s Sp) (hc : NoFault.Domain M sem Sp s c p) :
    NoFault.Stops M sem Sp s c p ↔ ∀ r ∈ deposits M sem Sp s c p, ∃ L, ∀ Z, L ⊆ Z → r ∈ Sp Z :=
  Proofs.stops_iff hw hi hc

/-- A fixed principal stop guarantee transfers without W1 or exact token formulas. -/
theorem fixed_stops_down (h : NoFault.Order M sem tests (fun _ => Q) s c d p)
    (hv : NoFault.Stops M sem (fun _ => Q) s d p) : NoFault.Stops M sem (fun _ => Q) s c p :=
  (fixed_iff h.left).mpr ((deposits_mono h.shows.finRev).trans ((fixed_iff h.right).mp hv))

/-- Transfer the indexed stop guarantee on the no-fault domain. -/
theorem stops_down (hw : NomSepAlg.W1 A W) (h : NoFault.Order M sem tests Sp s c d p)
    (hi : Reflects s Sp) (hv : NoFault.Stops M sem Sp s d p) : NoFault.Stops M sem Sp s c p :=
  (stops_iff hw hi h.left).mpr fun r hr =>
    (stops_iff hw hi h.right).mp hv r (deposits_mono h.shows.finRev hr)

/-- Krishnaswami's live-node run triple with fixed return and stop predicates. -/
theorem fixed_down (h : NoFault.Order M sem tests (fun _ => Q) s c d p)
    (hv : Pool.ValidRuns M sem (fun _ => P) (fun _ => Q) s d p) :
    Pool.ValidRuns M sem (fun _ => P) (fun _ => Q) s c p :=
  (RunValidity.Bridge.fixed_down_iff_stops h monotone_const hv).mpr (fixed_stops_down h
    (NoFault.valid_iff.mp ((RunValidity.Bridge.monotone_iff_outbox monotone_const).mp hv)).2.2)

/-- (H3) on the no-fault domain with independent returns and reflecting stops. -/
theorem valid_down (hw : NomSepAlg.W1 A W) (h : NoFault.Order M sem tests Sp s c d p)
    (hi : Outbox.Independent s Post) (hs : Reflects s Sp) (hv : Pool.ValidRuns M sem Post Sp s d p) :
    Pool.ValidRuns M sem Post Sp s c p :=
  (RunValidity.Bridge.down_iff_stops hw h hi hv).mpr (stops_down hw h hs
    (NoFault.valid_iff.mp ((RunValidity.Bridge.source_iff_outbox hw).mp hv)).2.2)

/-- Equivalent programs satisfy the same such run triples. -/
theorem valid_iff (hw : NomSepAlg.W1 A W) (he : NoFault.EquivS M sem Sp s c d p)
    (hi : Outbox.Independent s Post) (hs : Reflects s Sp) :
    Pool.ValidRuns M sem Post Sp s c p ↔ Pool.ValidRuns M sem Post Sp s d p :=
  ⟨valid_down hw he.2 hi hs, valid_down hw he.1 hi hs⟩

end SSA.Refinement.StopTransfer
