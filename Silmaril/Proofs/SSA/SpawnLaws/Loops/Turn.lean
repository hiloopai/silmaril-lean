module

public import Silmaril.SSA.SpawnLaws.Loops.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Child
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Finite

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg Pointwise

attribute [local instance] Machine.instNominalPUnit

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
  {J : Set (X × W)} {Q : Set (Y × W)} {body : X → I.T ((Y ⊕ X) × I.Th)}

theorem finish_turn_sup : FunSupports (↑D : Set 𝔸) (finishTurn (I := I) (X := X) (Y := Y)) := by
  rintro π hp ⟨y | x, t⟩
  · change π • ((complete (y, t)).bind fun z => Tree.ret (Sum.inl z)) = _
    rw [Tree.smul_bind, complete_sup π hp (y, t)]
    change _ = (complete (π • y, π • t)).bind (fun z => Tree.ret (Sum.inl z))
    congr 1
    funext z
    rw [Tree.smul_ret, Sum.smul_inl, smul_inv_smul]
  · exact Tree.smul_ret π (Sum.inr (x, t))

theorem start_sup (sb : FunSupports (↑D : Set 𝔸) body) :
    FunSupports (↑D : Set 𝔸) (fun p : X × I.Th => I.sch.seqS (Tree.ret p) body) := by
  intro π hp p
  change π • I.sch.seqS (Tree.ret p) body = _
  rw [I.sch.smul_seqS, Tree.smul_ret]
  simp only [sb π hp, smul_inv_smul]

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem turn_complete (p : X × I.Th) :
    (loopTurn body p).bind (backMap complete) = Sched.close (I.sch.seqS (Tree.ret p) body) := by
  rw [loopTurn, Tree.bind_assoc, Sched.close]
  congr 1
  funext q
  rcases q with ⟨y | x, t⟩ <;>
    simp [finishTurn, complete, backMap, Tree.bind_assoc, Tree.ret_bind]

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem close_iter_turn (p : X × I.Th) :
    Sched.close (I.sch.iterS body p) = Tree.dagger (loopTurn body) p := by
  rw [Sched.close, Sched.iterS, Tree.dagger_bind]
  congr 1
  funext q
  rw [loopTurn, Tree.bind_assoc]
  congr 1
  funext r
  rcases r with ⟨y | x, t⟩ <;> rw [Tree.ret_bind] <;> rfl

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (progress : Progress I) (sq : Supports (↑D : Set 𝔸) Q) (sj : Supports (↑D : Set 𝔸) J)
  (sb : FunSupports (↑D : Set 𝔸) body)
  (localBody : ∀ (π : FinPerm 𝔸) x, Acts (LocalChoice I) (Sched.close (π • body x)))
  (safeBody : ∀ x h, (x, h) ∈ J → ∀ B, D ∪ supp x ⊆ B →
    I.M.Safe {emp} B (body x) h (spawnPost I.M {emp} fun _ => sumPost Q J))

include hE hW sq sj in
private theorem finish_turn_triple (q : (Y ⊕ X) × I.Th) :
    I.M.Triple (finishTurn q) {h | (q, h) ∈ residualPost I (sumPost Q J)}
      (sumPost Q (residualPost I J)) := by
  have sr := supports_sumPost sq (residual_support hE sj)
  rcases q with ⟨y | x, t⟩
  · exact Triple.bind (Machine.withGhost_equivariant hE) ((complete_sup (D := D)).apply (y, t)) sq sr
      (complete_triple hE hW sq (y, t)) (fun z => Triple.ret sr (fun _ h => h))
  · exact Triple.ret sr (fun _ h => h)

include hE hW sq sj sb localBody safeBody in
theorem turn_triple (p : X × I.Th) :
    I.M.Triple (loopTurn body p) {h | (p, h) ∈ residualPost I J}
      (sumPost Q (residualPost I J)) := by
  have e := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have sr := residual_support hE (supports_sumPost sq sj)
  refine Triple.bind e ((start_sup sb).apply p) sr (supports_sumPost sq (residual_support hE sj))
    (Safe.triple₀ e sr ?_) (finish_turn_triple hE hW sq sj)
  intro h hm
  obtain ⟨B, incl, s⟩ := safe_input hW hm D
  have safe := Safe.seqS I.sch monotone_const sb incl s (fun C x h' inc hx hv =>
    safeBody x h' hv C (Finset.union_subset (incl.trans inc) (supp_subset_of_supports_ret hx)))
  refine ⟨B, safe_residual hE ?_ safe⟩
  intro π
  rw [I.sch.smul_seqS, Tree.smul_ret]
  obtain ⟨_, _, _, _, _, loc⟩ := hm
  refine acts_seq I.sch (.inr rfl) ?_ (fun x => localBody π (π⁻¹ • x))
  rw [Sched.close, Tree.ret_bind]
  exact (loc π).bind fun _ => Acts.ret _ _

include hE hI hW progress sq sj sb localBody safeBody in
theorem spawn_map :
    LoopMap I.M D (loopTurn body) (fun x => Sched.close (body x)) complete
      (residualPost I J) J Q := by
  have e := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have su := supports_sumPost sq sj
  have sr := residual_support hE sj
  have sd : FunSupports (↑D : Set 𝔸) (fun x => Sched.close (body x)) :=
    fun π hπ x => by rw [Sched.smul_close, sb π hπ]
  have td : ∀ x, I.M.Thread I.TAct (Sched.close (body x)) {h | (x, h) ∈ J} (sumPost Q J) := by
    intro x
    have l := localBody 1 x
    rw [one_smul] at l
    refine ⟨l.mono (fun _ h => h.imp_left GAct.loc), Safe.triple₀ e su ?_, ⟨_, sd.apply x⟩, ⟨_, su⟩⟩
    exact fun h hm => ⟨_, (safeBody x h hm _ Finset.Subset.rfl).close monotone_const⟩
  refine ⟨bind_sup (start_sup sb) finish_turn_sup, sd, complete_sup, sr, sj, sq,
    turn_triple hE hW sq sj sb localBody safeBody, (fun x => (td x).triple),
    complete_triple hE hW sj, ?_, fun _ _ hh _ _ j nd => complete_unique hE hI hW progress hh j nd⟩
  intro p
  rw [turn_complete]
  have sp : Supports (↑(supp (𝔸 := 𝔸) p) : Set 𝔸) (Tree.ret p : I.T _) :=
    fun π hp => by rw [Tree.smul_ret, smul_eq_of_fixes_supp hp]
  have t : I.M.Thread I.TAct (Tree.ret p) {h | (p, h) ∈ residualPost I J} (residualPost I J) :=
    ⟨Acts.ret _ _, Triple.ret sr (fun _ h => h), ⟨_, sp⟩, ⟨_, sr⟩⟩
  have ag := agree_close_seq hE hI hW progress t td sb
  have eq : Sched.close (Tree.ret p) = complete p := Tree.ret_bind _ _
  rwa [eq] at ag

end Silmaril.SSA.SpawnLaws.Proofs
