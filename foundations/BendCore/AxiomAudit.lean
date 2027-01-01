import BendCore.Proof.Assembly
import BendCore.Proof.SCT
import BendCore.Align.Elaborate

-- Mechanically verify all core, SCT, and Step 3 Alignment theorems depend only on standard Lean axioms.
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
#print axioms Ramsey.infinite_ramsey
#print axioms SCT.sctLt_wf
#print axioms SCT.sct_halts
#print axioms SCT.checkBook_sound
#print axioms SCT.consistent
#print axioms SCT.adequate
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
