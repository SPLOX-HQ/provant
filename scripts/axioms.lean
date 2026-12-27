/-
The axioms of the core gates and the history reader theorem (run by `make proofs` after
building the imports, from core/: lake env lean ../scripts/axioms.lean).
Only propext, Classical.choice and Quot.sound are allowed (the endpoint policy proof needs no choice).
-/
import Final
import Critic
import PriceBooks
import EndpointPolicy
import Settle
import Limits
import Edge

#print axioms EndpointPolicy.correct
#print axioms Settle.correct
#print axioms Limits.correct
#print axioms Edge.correct
#print axioms PriceBooks.correct
#print axioms PriceBooks.Postpaid.correct
#print axioms Final.correct
#print axioms Critic.holds
#print axioms Critic.PlainHistory.read_keeps
