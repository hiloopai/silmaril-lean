module

public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolUnifSecret.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifPrefix.Thread.PoolUnifPrefix

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifPrefix.lean
   Revision dc3d317947fdbd82d63c40be66322a379f4c297c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA
open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- The moves of a script name what the records of its histories name: if a name of `U` in the
label of a record of a history of `H` is one that the pool gives there, the same holds of the moves
of the script, when the names of `U` are had for good. -/
theorem Script.recs_apart {G U : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)} (hU : U ⊆ G)
    (hH : ∀ h ∈ H, ∀ r ∈ h.recs, ∀ a ∈ r.lbl.names, a ∈ U → a ∈ r.lbl.given) :
    ∀ q B N l acc q', (Env.script G H).move q B N l acc q' →
      ∀ a ∈ l.names, a ∈ U → a ∈ l.given :=
  Script.proof_recs_apart hU hH

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **(E2) beside a script.**  `c ≤ c'` on runs.  `U` is a set of names known, and a set with no name of
`U` supports the pool of `c'`.  A name of `U` in the label of a record of a history of the script is
one that the pool gives there.  Then the last record of a history that the pool of `c` comes to
gives no name of `U`. -/
theorem LeR.given_apart_script (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hle : LeR M sem Sp D₀ c c' p) {H : Set (SHist 𝔸 W Fml X)} {g₀ : Part 𝔸 W Fml}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D₀ ⊆ D)
    (hS : Start (Env.script D H) D T t p o (⟨g₀, []⟩ : SHist 𝔸 W Fml X))
    (hSp : StopOk sem Sp o) (hfit : Fits sem (Cfg.one T t c p o) g₀)
    {U s : Finset 𝔸} (hU : U ⊆ D) (hs : Supports (↑s : Set 𝔸) (Cfg.one T t c' p o))
    (hsU : Disjoint s U)
    (hH : ∀ h ∈ H, ∀ r ∈ h.recs, ∀ a ∈ r.lbl.names, a ∈ U → a ∈ r.lbl.given)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {h₁ : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (hr : (sys M sem (Env.script D H)).Reach
      (D, Cfg.one T t c p o, (⟨g₀, []⟩ : SHist 𝔸 W Fml X)) (D₁, σ₁, h₁.snoc r)) :
    Disjoint r.lbl.given U :=
  LeR.proof_given_apart_script hW hI hM hle hD hS hSp hfit hU hs hsU hH hr

/-- **(S2) beside a script: a name that the lesser pool gives was named before.**  `c ≤ c'` on runs.
The histories of the script are the starts of one history.  A set `s` supports the pool of `c'`.  If
the pool of `c` comes to the history, a name known at the start that its last record says the pool
gives is in `s`, or a record before names it and the pool does not give it there. -/
theorem LeR.given_named_script (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hle : LeR M sem Sp D₀ c c' p) {H : Set (SHist 𝔸 W Fml X)} {g₀ : Part 𝔸 W Fml}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D₀ ⊆ D)
    (hS : Start (Env.script D H) D T t p o (⟨g₀, []⟩ : SHist 𝔸 W Fml X))
    (hSp : StopOk sem Sp o) (hfit : Fits sem (Cfg.one T t c p o) g₀)
    {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) (Cfg.one T t c' p o))
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {h₁ : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (hH : ∀ h ∈ H, h.Pre (h₁.snoc r))
    (hr : (sys M sem (Env.script D H)).Reach
      (D, Cfg.one T t c p o, (⟨g₀, []⟩ : SHist 𝔸 W Fml X)) (D₁, σ₁, h₁.snoc r)) :
    ∀ a ∈ r.lbl.given, a ∈ D →
      a ∈ s ∨ ∃ r' ∈ h₁.recs, a ∈ r'.lbl.names ∧ a ∉ r'.lbl.given :=
  LeR.proof_given_named_script hW hI hM hle hD hS hSp hfit hs hH hr

/-- **(S2) for a run beside `E`: a name that the lesser pool gives was named before.**  `c ≤ c'` on
runs, and a set `s` supports the pool of `c'`.  A run of the pool of `c` beside an environment with
names has a history `h₁` of the moves of the environment, with these two properties.

A name known at the start that the pool gives in a move of the environment after the run is in `s`,
or a record of `h₁` names it and the pool does not give it there.

The same for *probes*: the run goes on beside the script of the history `h₁` with the records `ps`
and then `r`, and the script is in order.  A name known at the start that the pool gives at `r` is in
`s`, or a record of `h₁` or of `ps` names it and the pool does not give it there. -/
theorem LeR.given_named (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hle : LeR M sem Sp D₀ c c' p) {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
    (hSp : StopOk sem Sp o) (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) (Cfg.one T t c' p o))
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) (D₁, σ₁, q₁)) :
    ∃ h₁ : SHist 𝔸 W Fml X, Script.Gen E q h₁ q₁ ∧
      (∀ (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml X) (acc : Bool) (z : Part 𝔸 W Fml) (q₂ : E.Q)
        (σ₂ : Cfg 𝔸 S W Fml X), FitsAt sem σ₁ (E.part q₁) z → E.move q₁ B N l acc q₂ →
        Move sem σ₁ (E.part q₁) l σ₂ (E.part q₂) → Fits sem σ₂ (E.part q₂) →
        Disjoint B (D₁ ∪ supp z.1) →
        ∀ a ∈ l.given, a ∈ D →
          a ∈ s ∨ ∃ r' ∈ h₁.recs, a ∈ r'.lbl.names ∧ a ∉ r'.lbl.given) ∧
      ∀ (ps : List (SRec 𝔸 W Fml X)) (r : SRec 𝔸 W Fml X) (D₂ : Finset 𝔸)
        (σ₂ : Cfg 𝔸 S W Fml X),
        Script.Ok D {h : SHist 𝔸 W Fml X | h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩} →
        (sys M sem (Env.script D
          {h : SHist 𝔸 W Fml X | h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩})).Reach
          (D₁, σ₁, h₁) (D₂, σ₂, (⟨h₁.init, h₁.recs ++ ps ++ [r]⟩ : SHist 𝔸 W Fml X)) →
        ∀ a ∈ r.lbl.given, a ∈ D →
          a ∈ s ∨ ∃ r' ∈ h₁.recs ++ ps, a ∈ r'.lbl.names ∧ a ∉ r'.lbl.given :=
  LeR.proof_given_named hW hI hM hle hD hS hSp hfit hs hr

section Round

variable {A A' Y : Type u} [Nominal 𝔸 A'] [Nominal 𝔸 Y] {sd : Finset 𝔸}
  {cr : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {cr' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {τ : A → A'}

/-- **(S2) at a round: a secret that is given was named before.**  The premise of uniformity at the
state `a`: `c a ; (id + τ) ≃ c' (τ a)` on runs.  `sd` is the names of the loops, and `s₀` has the id and
the names of the table and of the run token.  A run of the pool of `c a ; (id + τ)` beside an
environment with names has a history `h₁` of the moves of the environment, such that a name known
at the start that the pool gives, in a move of the environment after the run, or at the last of
some probes after it, is a name of the loops, of `τ a`, of the part or of `s₀`, or a record before
names it and the pool does not give it there. -/
theorem EquivRet.round_given_named (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hcs' : FunSupports (↑sd : Set 𝔸) cr') {a : A}
    (heq : EquivRet M sem D₀ (Tree.bind (cr a) (Tree.rmap τ)) (cr' (τ a)) p)
    {E : SSA.Pool.Env 𝔸 W Fml (Y ⊕ A')} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
    (hSp : StopOk sem (fun _ => ∅) o)
    (hfit : Fits sem (Cfg.one T t (Tree.bind (cr a) (Tree.rmap τ)) p o) (E.part q))
    {s₀ : Finset 𝔸} (ht : t ∈ s₀) (hT : Supports (↑s₀ : Set 𝔸) T)
    (ho : ∀ Q, o = some Q → supp Q ⊆ s₀)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A')} {q₁ : E.Q}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.bind (cr a) (Tree.rmap τ)) p o, q)
      (D₁, σ₁, q₁)) :
    ∃ h₁ : SHist 𝔸 W Fml (Y ⊕ A'), Script.Gen E q h₁ q₁ ∧
      (∀ (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml (Y ⊕ A')) (acc : Bool) (z : Part 𝔸 W Fml)
        (q₂ : E.Q) (σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')), FitsAt sem σ₁ (E.part q₁) z →
        E.move q₁ B N l acc q₂ → Move sem σ₁ (E.part q₁) l σ₂ (E.part q₂) →
        Fits sem σ₂ (E.part q₂) → Disjoint B (D₁ ∪ supp z.1) →
        ∀ b ∈ l.given, b ∈ D →
          b ∈ sd ∪ supp (τ a) ∪ supp p ∪ s₀ ∨
            ∃ r' ∈ h₁.recs, b ∈ r'.lbl.names ∧ b ∉ r'.lbl.given) ∧
      ∀ (ps : List (SRec 𝔸 W Fml (Y ⊕ A'))) (r : SRec 𝔸 W Fml (Y ⊕ A')) (D₂ : Finset 𝔸)
        (σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')),
        Script.Ok D {h : SHist 𝔸 W Fml (Y ⊕ A') | h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩} →
        (sys M sem (Env.script D
          {h : SHist 𝔸 W Fml (Y ⊕ A') | h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩})).Reach
          (D₁, σ₁, h₁) (D₂, σ₂, (⟨h₁.init, h₁.recs ++ ps ++ [r]⟩ : SHist 𝔸 W Fml (Y ⊕ A'))) →
        ∀ b ∈ r.lbl.given, b ∈ D →
          b ∈ sd ∪ supp (τ a) ∪ supp p ∪ s₀ ∨
            ∃ r' ∈ h₁.recs ++ ps, b ∈ r'.lbl.names ∧ b ∉ r'.lbl.given :=
  EquivRet.proof_round_given_named hW hI hM hcs' heq hD hS hSp hfit ht hT ho hr

end Round

end SC.Pool

end SSA

namespace SSA.Pool.Script
export _root_.SSA.SC.Pool.Script (recs_apart)
end SSA.Pool.Script

namespace SSA.Pool.LeR
export _root_.SSA.SC.Pool.LeR (given_apart_script given_named_script given_named)
end SSA.Pool.LeR

namespace SSA.Pool.EquivRet
export _root_.SSA.SC.Pool.EquivRet (round_given_named)
end SSA.Pool.EquivRet
