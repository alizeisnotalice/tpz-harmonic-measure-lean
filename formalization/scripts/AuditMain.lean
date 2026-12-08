import Codimension.MainResults
import Codimension.PaperStatements

/-! The full-paper acceptance gate. The named proof declarations must
unconditionally establish the independently transcribed manuscript statements. -/

example : Codimension.Paper.expected11 :=
  Codimension.Paper.theorem11_statement.mp Codimension.theorem11

example : Codimension.Paper.expected12 :=
  Codimension.Paper.theorem12_statement.mp Codimension.theorem12

example : Codimension.Paper.expected13 :=
  Codimension.Paper.corollary13_statement.mp Codimension.corollary13

#print axioms Codimension.theorem11
#print axioms Codimension.theorem12
#print axioms Codimension.corollary13
