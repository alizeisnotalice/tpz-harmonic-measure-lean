import LeanTheoremAudit
import Codimension

open Codimension

def audited11 : Prop :=
  GeometricImplication → FisherFixedSourceBound → Paper.expected11

def audited12 : Prop :=
  GeometricImplication → SpectralFixedSourceBound → Paper.expected12

def audited13 : Prop :=
  Paper.expected11 → Paper.expected12 → Paper.expected13

theorem bridge11 :
    (GeometricImplication → FisherFixedSourceBound → Theorem11) ↔ audited11 :=
  ⟨fun h hg hf => Paper.theorem11_statement.mp (h hg hf),
    fun h hg hf => Paper.theorem11_statement.mpr (h hg hf)⟩

theorem bridge12 :
    (GeometricImplication → SpectralFixedSourceBound → Theorem12) ↔ audited12 :=
  ⟨fun h hg hs => Paper.theorem12_statement.mp (h hg hs),
    fun h hg hs => Paper.theorem12_statement.mpr (h hg hs)⟩

theorem bridge13 : (Theorem11 → Theorem12 → Corollary13) ↔ audited13 :=
  ⟨fun h h11 h12 => Paper.corollary13_statement.mp
      (h (Paper.theorem11_statement.mpr h11) (Paper.theorem12_statement.mpr h12)),
    fun h h11 h12 => Paper.corollary13_statement.mpr
      (h (Paper.theorem11_statement.mp h11) (Paper.theorem12_statement.mp h12))⟩

#audit_theorem Codimension.theorem11_of_fixedSource against audited11 via bridge11
#audit_theorem Codimension.theorem12_of_fixedSource against audited12 via bridge12
#audit_theorem Codimension.corollary13_of_theorems against audited13 via bridge13
