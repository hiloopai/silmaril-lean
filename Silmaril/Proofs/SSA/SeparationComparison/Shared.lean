module

public import Silmaril.SSA.SeparationComparison.Standard.Thms
public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms

/-! Neel Krishnaswami's shared-invariant counterexample (*ssa-v2* §9.5(c)).
New Silmaril proof on the standard thread machine. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine SSA.Std

variable {A : Type} [DecidableEq A] [Infinite A] {l : A}

private theorem num_support (n : ℕ) : Supports (↑({l} : Finset A) : Set A) (writeT l (.num n)) :=
  supports_writeT (Finset.mem_singleton_self _) (by rw [Val.supp_num]; simp)

private theorem write_one {w : Heap A} (hl : l ∈ w.dom) (v : Val A) :
    (model A).Mt.step (writeA l v) w = some {Res.mk ∅ (PUnit.unit, w.set l v)} := by
  exact (mt_step .write (l, v) w).trans ((Std.step_write l v w).trans (ite_eq_left hl))

private theorem write_eq (l : A) (w : Heap A) :
    (model A).Mt.out ((writeT l (.num 1)).bind fun _ => writeT l (.num 2)) w =
      (model A).Mt.out (writeT l (.num 2)) w := by
  by_cases hl : l ∈ w.dom
  · have hk : FunSupports (↑({l} : Finset A) : Set A)
        (fun _ : PUnit => writeT l (.num 2)) := fun π f _ => num_support 2 π f
    have e := out_op_bind_uniq mt_equivariant mt_noInvent hk (write_one hl (.num 1))
    have e' := out_op_uniq mt_equivariant mt_noInvent
      (write_one (l := l) (w := w.set l (.num 1)) (by simp) (.num 2))
    rw [set_set] at e'
    exact e.trans (e'.trans (out_op_uniq mt_equivariant mt_noInvent (write_one hl (.num 2))).symm)
  · have bad (n : ℕ) : (model A).Mt.step (writeA l (.num n)) w = none := by
      exact (mt_step .write (l, .num n) w).trans ((Std.step_write l (.num n) w).trans (ite_eq_right hl))
    have b₁ : (model A).Mt.Faults ((writeT l (.num 1)).bind fun _ => writeT l (.num 2)) w :=
      ⟨_, _, _, _, .refl .., Tree.bind_node _ _ _, bad 1⟩
    have b₂ : (model A).Mt.Faults (writeT l (.num 2)) w := ⟨_, _, _, _, .refl .., rfl, bad 2⟩
    rw [Machine.out, Machine.out, ite_eq_left b₁, ite_eq_left b₂]

theorem shared_overwrite (l : A) :
    let M := (model A).Mt
    let I : Set (Heap A) := {Heap.single l (.num 0), Heap.single l (.num 2)}
    let c := writeT l (.num 2)
    let d := (writeT l (.num 1)).bind fun _ => c
    (∀ w, M.out d w = M.out c w) ∧
      M.Safe I {l} c emp (fun _ => {p | p.2 = emp}) ∧
      ¬ M.Safe I {l} d emp (fun _ => Set.univ) := by
  intro M I c d
  refine ⟨write_eq l, ?_, ?_⟩
  · refine ⟨fun D t h => (D = {l} ∧ t = c ∧ h = emp) ∨
      (t = Tree.ret PUnit.unit ∧ h = emp), .inl ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro D t h (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨num_support 2, fun _ _ => rfl, ?_⟩
      intro s hs g w hi j j'
      obtain rfl : hs = s := join_func j (join_comm (join_emp s))
      have hl : l ∈ hs.dom := by rcases hi with rfl | rfl <;> simp
      constructor
      · intro a κ e
        obtain rfl := Tree.node_act_inj e
        exact fun bad => Option.some_ne_none _ ((write_one (mem_dom_left j' hl) (.num 2)).symm.trans bad)
      · intro B N d' v st _
        obtain ⟨_, x, _, _, _, _, _, rfl⟩ := step_op_iff.mp st.step
        obtain ⟨_, _, rfl⟩ := step_write_iff.mp st.step
        have eq : hs.set l (.num 2) = Heap.single l (.num 2) := by
          rcases hi with rfl | rfl <;> exact set_set ..
        refine ⟨emp, _, _, Or.inr eq, join_comm (join_emp _),
          Heap.join_set j' (Heap.not_mem_right j' hl) (.num 2), Or.inr ⟨?_, rfl⟩⟩
        rfl
    · exact safeF_ret (fun π _ => Tree.smul_ret π _) rfl
  · intro safe
    let s := Heap.single l (.num 0)
    have st := (step_write_iff (x := PUnit.unit) (v := .num 1) (w := s) (l := l)).mpr
      ⟨by simp [s], rfl, rfl⟩
    have hst : M.Step d s ∅ c (s.set l (.num 1)) :=
      st.op_bind (fun π fix _ => num_support 2 π fix) (Finset.disjoint_empty_left {l})
    obtain ⟨N, move⟩ := hst.stepN
    obtain ⟨_, _, _, hi, j, j', _⟩ :=
      (safe.unfold.2.2 s s emp s (Or.inl rfl) (join_comm (join_emp s)) (join_emp s)).2
        _ _ _ _ move (Finset.disjoint_empty_left _)
    have single (v : Val A) : (Heap.single l v).val l = some v := by simp [Heap.single_val]
    rcases hi with rfl | rfl <;>
      have e := Heap.join_val j' (Heap.join_val (join_comm j) (single _)) <;>
      simp [Heap.set_val] at e

end SSA.SeparationComparison.Proofs
