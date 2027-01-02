import BendCore

-- Mechanically verify all Step 1-4 theorems depend ONLY on standard Lean axioms
-- ([propext, Classical.choice, Quot.sound] — zero sorry, zero custom axioms!).

-- Step 1: Modular BendCore & Parameterized Interfaces
#print axioms book_check
#print axioms book_checkWith_sound
#print axioms confluent
#print axioms sr
#print axioms progress
#print axioms empty
#print axioms halts
#print axioms consistent
#print axioms adequate
#print axioms TerminationPolicy.consistent
#print axioms TerminationPolicy.adequate

-- Step 2: Size-Change Termination & Mutual Recursion
#print axioms Ramsey.infinite_ramsey
#print axioms SCT.sctLt_wf
#print axioms SCT.sct_halts
#print axioms SCT.checkBook_sound
#print axioms SCT.consistent
#print axioms SCT.adequate

-- Step 3: Core-Surface Alignment (eta, opaque handles, primitives, elaborator)
#print axioms Align.Eta.typed_eta_expand
#print axioms Align.Eta.eval_eta_app
#print axioms Align.Eta.convEta_sound
#print axioms Align.Handles.handle_distinct_rigid
#print axioms Align.Handles.handle_not_unit_opaque
#print axioms Align.Handles.handle_type_not_data
#print axioms Align.Handles.installHandles_sct_consistent
#print axioms Align.Primitives.canonF32_lane_agree
#print axioms Align.Primitives.canonF64_lane_agree
#print axioms Align.Primitives.CanonF32.ofBits_lane_term_eq
#print axioms Align.Elaborate.elab_match_pars
#print axioms Align.Elaborate.elabBook_sct_consistent
#print axioms Align.Elaborate.elabBook_sct_adequate

-- Step 4A.1: Substructural Semantic Model & Stratified Copyable Closures
#print axioms Semantic.Model.bigOmega_not_terminating
#print axioms Semantic.Model.fundamental_logical_relation
#print axioms Semantic.Model.stratified_strong_normalization
#print axioms Semantic.CopyClosure.copyClos_data
#print axioms Semantic.CopyClosure.applyClos_pars
#print axioms Semantic.CopyClosure.copyClos_dup_eval
#print axioms Semantic.CopyClosure.mapClosTerm_pars
#print axioms Semantic.CopyClosure.copyClos_gpu_broadcast_safe

-- Step 4A.2: Verified Fast NbE Conversion & Extensionality (FunExt + UIP)
#print axioms Semantic.NbE.nbeNorm_sound
#print axioms Semantic.NbE.nbeConv_sound
#print axioms Semantic.NbE.expandedTreeSize_exp
#print axioms Semantic.NbE.letChain_nbe_linear
#print axioms Semantic.NbE.letChain_nbe_succeeds
#print axioms Semantic.Extensionality.closed_uip
#print axioms Semantic.Extensionality.sct_closed_uip
#print axioms Semantic.Extensionality.pureData_conv_iff
#print axioms Semantic.Extensionality.conv_obsEq
#print axioms Semantic.Extensionality.obsEq_funExt
#print axioms Semantic.Extensionality.obsEq_lab_disjoint
#print axioms Semantic.Extensionality.obsEq_empty_ne_unit

-- Step 4B.1: Verified BendRT Machine, Ownership & 128x128 Task Cube Atomics
#print axioms Runtime.Machine.machine_simulates_eval
#print axioms Runtime.Machine.evalExpr_pars
#print axioms Runtime.Machine.fork_join_deterministic
#print axioms Runtime.Ownership.no_use_after_free
#print axioms Runtime.Ownership.no_double_free
#print axioms Runtime.Ownership.zero_leak_on_empty_env
#print axioms Runtime.Ownership.alloc_preserves_inv
#print axioms Runtime.Ownership.dup_preserves_inv
#print axioms Runtime.Ownership.drop_preserves_inv
#print axioms Runtime.Ownership.redirect_preserves_inv
#print axioms Runtime.TaskCube.laneId_linear_inj
#print axioms Runtime.TaskCube.page_alloc_disjoint
#print axioms Runtime.TaskCube.join_dispatch_exact
#print axioms Runtime.TaskCube.join_release_acquire_visibility
#print axioms Runtime.TaskCube.ring_push_pop_safe
#print axioms Runtime.TaskCube.copyClos_satisfies_gpu_contract

-- Step 4B.2: Work-Span Cost Semantics & Balanced-Fork Speedup
#print axioms Runtime.Cost.exprCost_span_le_work
#print axioms Runtime.Cost.brent_scheduling_bound
#print axioms Runtime.Cost.balancedForkTree_cost
#print axioms Runtime.Cost.skewedForkTree_cost
#print axioms Runtime.Cost.skewed_parallelism_lt_two

-- Step 5: Pattern-Match Flattening, JS CPS Trampoline (#798) & Native Library ABI (#813)
#print axioms Align.MatchFlatten.match_flatten_terminates
#print axioms Align.MatchFlatten.match_flatten_sound
#print axioms Align.MatchFlatten.match_flatten_affine
#print axioms Runtime.JsCps.cps_trampoline_equiv
#print axioms Runtime.JsCps.cps_host_stack_O1
#print axioms Runtime.JsCps.nontailSum_deep_separation
#print axioms Runtime.NativeLib.native_export_balanced
#print axioms Runtime.NativeLib.native_export_idempotent_state
#print axioms Runtime.NativeLib.bendFree_preserves_inv
#print axioms Runtime.NativeLib.bendFree_no_double_teardown
#print axioms Runtime.NativeLib.ffiBorrow_safe
