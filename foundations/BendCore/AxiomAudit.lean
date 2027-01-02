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

-- Step 6A: EAL Live Lambda Contraction (Type:Type) & Verified Automatic Box Inference
#print axioms Semantic.EAL.omega_untypable
#print axioms Semantic.EAL.omega_derelict_untypable
#print axioms Semantic.EAL.eal_subject_reduction
#print axioms Semantic.EAL.eal_progress
#print axioms Semantic.EAL.eal_elementary_bound
#print axioms Semantic.EAL.eal_strong_normalization
#print axioms Semantic.EAL.eal_terminates
#print axioms Semantic.EAL.eal_consistent
#print axioms Semantic.EAL.eal_map_typable
#print axioms Semantic.EAL.eal_capture_map_typable
#print axioms Semantic.EAL.eal_map_eval
#print axioms Semantic.EAL.solveBoxLevels_sound_constraints
#print axioms Semantic.EAL.solveBoxLevels_minimal
#print axioms Semantic.EAL.solveBoxLevels_complete
#print axioms Semantic.EAL.verifyPositiveCycle_unsat
#print axioms Semantic.EAL.solveBoxLevels_sound
#print axioms Semantic.EAL.infer_map_succeeds
#print axioms Semantic.EAL.infer_capture_map_elaborated_typed
#print axioms Semantic.EAL.infer_omega_rejects
#print axioms Semantic.EAL.infer_omega_cycle_verified

-- Step 6B: Minimal Computational HOTT Core (No Cubical Interval, No Axiom K)
#print axioms Semantic.HOTT.hott_refl
#print axioms Semantic.HOTT.hott_sym
#print axioms Semantic.HOTT.hott_trans
#print axioms Semantic.HOTT.hott_funext
#print axioms Semantic.HOTT.hott_univalence_compute
#print axioms Semantic.HOTT.ua_id
#print axioms Semantic.HOTT.hott_coh
#print axioms Semantic.HOTT.hott_ap
#print axioms Semantic.HOTT.hott_transport_apd
#print axioms Semantic.HOTT.hott_not_axiom_k
#print axioms Semantic.HOTT.hott_refutes_axiom_k
#print axioms Semantic.HOTT.hott_consistent
#print axioms Semantic.HOTT.hott_bool_disjoint
#print axioms Semantic.HOTT.hott_canonicity_bool
#print axioms Semantic.HOTT.hott_compute_not_true
#print axioms Semantic.HOTT.hott_compute_not_not_true

-- Step 6C: Self-Types (theta x) Termination, Counterexample & Minimal Core
#print axioms Semantic.SelfTypes.unguarded_self_loops
#print axioms Semantic.SelfTypes.bad_rejected_by_positivity
#print axioms Semantic.SelfTypes.unguarded_self_inconsistent
#print axioms Semantic.SelfTypes.stratified_self_sound
#print axioms Semantic.SelfTypes.stratified_self_terminates
#print axioms Semantic.SelfTypes.stratified_self_consistent
#print axioms Semantic.SelfTypes.sExfalso_typed
#print axioms Semantic.SelfTypes.sUnitInd_typed
#print axioms Semantic.SelfTypes.sBoolInd_typed
#print axioms Semantic.SelfTypes.sTrue_ne_sFalse_typed
#print axioms Semantic.SelfTypes.sTrue_ne_sFalse_no_eq
#print axioms Semantic.SelfTypes.sSigmaInd_typed
#print axioms Semantic.SelfTypes.sNatInd_typed
#print axioms Semantic.SelfTypes.sEqJ_typed
#print axioms Semantic.SelfTypes.kernel_primitive_reduction

-- Step 7: SupGen Symbolic Lambda-Learning Foundations (Superposition, ObsPrune, MDL, LibraryLearn)
#print axioms SupGen.Superposition.sup_commute_sound
#print axioms SupGen.Superposition.sup_annihilate_sound
#print axioms SupGen.Superposition.supEval_project_commutes
#print axioms SupGen.Superposition.sup_exponential_compression
#print axioms SupGen.ObsPrune.obsEq_equiv
#print axioms SupGen.ObsPrune.obsEq_congruence
#print axioms SupGen.ObsPrune.pruneBank_sound
#print axioms SupGen.ObsPrune.pruneBank_complete_min_size
#print axioms SupGen.ObsPrune.anti_cheat_budget_bound
#print axioms BendCore.SupGen.MDL.decode_encode_roundtrip
#print axioms BendCore.SupGen.MDL.encode_prefix_free
#print axioms BendCore.SupGen.MDL.kraft_sum_le_one
#print axioms BendCore.SupGen.MDL.kraft_lexpr_sum_le_one
#print axioms BendCore.SupGen.MDL.eal_synthesis_total
#print axioms BendCore.SupGen.MDL.mdl_score_sound
#print axioms BendCore.SupGen.MDL.mdl_prefers_general_law_any_table
#print axioms BendCore.SupGen.LibraryLearn.abstract_preserves_semantics
#print axioms BendCore.SupGen.LibraryLearn.abstract_strictly_reduces_mdl
#print axioms BendCore.SupGen.LibraryLearn.sleep_round_monotone
#print axioms BendCore.SupGen.LibraryLearn.antiUnify_sound
