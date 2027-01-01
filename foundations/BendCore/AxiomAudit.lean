import BendCore.Proof.Assembly

-- Mechanically verify all core theorems depend only on standard Lean axioms.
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
