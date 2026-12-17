module

public import Silmaril.SSA.RoundNames.Guard.Defs
public import Silmaril.SSA.RoundNames.Repair.Thms
import Silmaril.Proofs.SSA.RoundNames.Guard
import Silmaril.Proofs.SSA.RoundNames.Routes

public section
namespace SSA.Pool.RoundNames
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] {S : ActSig}
  {sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)}

variable {G D : Finset 𝔸} {g g' r : Part 𝔸 (Heap 𝔸) Fml} {a : 𝔸} {T T' : Tbl 𝔸 (Heap 𝔸) Fml}

/-- Exact graph test for reversible access to a share. Cycles need no
special condition. A starting share is essential. -/
theorem lockPath_iff {σ : Cfg 𝔸 S (Heap 𝔸) Fml X} (fit : Fits sem σ g) :
    LockPath sem a σ.toTbl g ↔
      ∃ b ∈ g.2.2.1.dom, Relation.ReflTransGen (Guards σ.toTbl) b a :=
  Proofs.lockPath_iff fit

variable [Nominal 𝔸 X] {l : MvLbl 𝔸 (Heap 𝔸) Fml X}

theorem editor_named (G : Finset 𝔸) : (editor G Fml X).Named G :=
  Proofs.editor_named G

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {σ τ : Cfg 𝔸 S (Heap 𝔸) Fml X} {r' : Part 𝔸 (Heap 𝔸) Fml} {Q : Fml}

/-- Open the guards, replace a payload, then close the guards in
reverse order. The original actor part and every other entry are
restored exactly. The added steps are unmarked and mint no names. -/
theorem repair_path (path : LockPath sem a σ.toTbl g) (fit : Fits sem σ g)
    (free : σ.lk.val a = some (Q, .free r)) (same : SameLayout r r') (ok : r' ∈ sem Q)
    (names : supp r' ⊆ G ∪ supp r) (extra : G ⊆ D)
    (ks : Supports (↑D : Set 𝔸) σ) (kg : supp g ⊆ D) :
    let done := σ.withTbl (σ.toTbl.lkIns a (Q, .free r'))
    Edits sem G D σ g done g ∧ Known (editor G Fml X) D done g ∧ Fits sem done g :=
  Proofs.repair_path path fit free same ok names extra ks kg

variable {M : Machine 𝔸 S (Heap 𝔸)}

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- Forget the restriction to unmarked moves. -/
theorem edits_reach (h : Edits sem G D σ g τ g') :
    (sys M sem (editor G Fml X)).Reach (D, σ, g) (D, τ, g') :=
  Proofs.edits_reach h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The finite read test detects even a share hidden along this path.
The same path can enable repair on the opposite side. -/
theorem path_access {w : 𝔸} (path : LockPath sem a T g) (fit : Fits sem σ g)
    (tbl : σ.toTbl = T) (free : T.lk.val a = some (Q, .free r)) (has : w ∈ supp r) :
    Access sem w T g :=
  Proofs.path_access path fit tbl free has

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Use absence of potential disclosure to separate a free entry
from *every* share reachable by the outside, including its own. -/
theorem separated_lock {w : 𝔸} (fit : Fits sem σ g) (absent : ¬ Access sem w σ.toTbl g)
    (free : σ.lk.val a = some (Q, .free r)) (has : w ∈ supp r) :
    a ∉ g.2.2.1.dom ∧ ∀ b ∈ g.2.2.1.dom, ¬ Relation.ReflTransGen (Guards σ.toTbl) b a :=
  Proofs.separated_lock fit absent free has

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A stopped thread containing the name has no outside handle. -/
theorem separated_thread {w : 𝔸} (fit : Fits sem σ g) (absent : ¬ Access sem w σ.toTbl g)
    (stopped : σ.th.val a = some (Q, .stopped r)) (has : w ∈ supp r) :
    a ∉ g.2.1.dom :=
  Proofs.separated_thread fit absent stopped has

end SSA.Pool.RoundNames
