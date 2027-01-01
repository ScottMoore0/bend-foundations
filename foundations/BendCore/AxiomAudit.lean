import BendCore.Proof.Assembly
import BendCore.Proof.SCT

-- Mechanically verify all core and SCT theorems depend only on standard Lean axioms.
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
