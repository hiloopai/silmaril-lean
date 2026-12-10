# Protected caller replay and literal-entry handoff

This extends the physical fork bridge with a source syntax invariant for the
certified protected caller. `CallerCode` admits the literal allocation and
retag prefix, the named child scope, and the caller tail through activation,
`g`, publication, and return. The admitted (f) and (g) calls have the
caller's exact closed arguments. For (h), its certified application to a
call ID yields a call-free template. Closed-result substitution preserves
and reflects that property, including the shadowing case. The (g)
certificate gives either a finite flat body or the empty result.

`source_step_code` inverts the primitive inside every actual selected
`Fork.Step`. A fork at the evaluation focus contradicts the syntax
invariant, even when that source expression is stuck in the ordinary
semantics. An admitted head reduction preserves the residual syntax,
including the result of an actual copy and binding. Induction on ordinary
singleton schedules gives `replay_no_fork`. `phase_replay_no_fork` supplies its
initial syntax hypothesis from the checked protected caller phases. This
discharges the replay premise of `project_caller_safe` from the preceding
bridge. Reachable physical source safety is still the premise for
projecting singleton safety.

`Position` retains the positive literal-prefix countdown until the last
entry selection supplies the protected caller phase. `positioned_step`
inverts a real slot-zero selection on the original pools. The literal
entry matches one source edge. After handoff the existing protected
`PhysicalCallerFor` proof matches a source schedule at slot zero, with
strict physical rank decrease on any omission and a byte/tree frame for
each admitted disjoint peer place. `positioned_progress` and
`positioned_returns` supply target caller progress and observe the empty
return, publication, and parent call exit at the actual pools.

`positioned_peer_step` matches actual finite-script peer selections with
one source selection. It preserves the caller at both entry and protected
phases, updates the selected footprint, and retains every unselected
slot and its byte/tree frame. Peer sites must be disjoint from the parent
referent, local cell, all admitted callee writes, and the protected child
block. `view_position` identifies slot zero and the shared states in the
existing finite-tree view with their physical counterparts.
`installed_programs` checks that installing the loop preserves the
protected caller's function certificates.

The regression starts at the actual aliased literal InitCall with a
pending peer fork and the loop slot. Eighteen slot-zero selections reach
the live pointer-reborrow close redex. The peer forks while the strong
protector is live, the caller closes and restores its parent frame, and
the original peer and its fresh child have matching observable returns.
The fixture uses pointer mode and an empty (g). The separate
same-block-read proof is unmodified.

The full tree invariant still has to carry `Position` in place of its
straight-line caller component at each scoped prefix, loop step, and
birth. The caller operations and finite peer matcher supply local
clauses for that change. The combined reachable endpoint invariant,
finite adequacy, and fair-round transfer remain open.

The frozen PLDI25 archive has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, `tree_borrows/expr_semantics.v:460–504`
gives binding, dispatch, fork, calls, and copies.
`tree_borrows/bor_semantics.v:965–977` performs the implicit
initialized-protector read and erases the closed call.
`simulation/language.v:506–522` fixes the actual slot replacement and
append order. `simulation/closed_sim.v:679–693` is the more general call
closure boundary. The existing fairness boundary is
`simulation/fairness.v:127–162,202–207` and
`simulation/fairness_adequacy.v:679–692`.

[Theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Fork/Family/Spin/Tree/ProtectedBridge/Thms.lean) · [Physical fork bridge](pldi25-example18-protected-fork-bridge.md) · [Growing-tree client and adequacy](pldi25-example18-fork-tree.md)
