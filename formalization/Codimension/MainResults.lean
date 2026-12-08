module

public import Codimension.FisherFixedSourceProof
public import Codimension.SpectralFixedSourceProof
public import Codimension.PaperStatements

@[expose] public section

namespace Codimension

/-- TPZ v1.0, Theorem 1.1, with no unproved analytic or geometric argument. -/
theorem theorem11 : Theorem11 :=
  theorem11_fisher_unconditional

/-- TPZ v1.0, Theorem 1.2, with its original arbitrary-domain hypotheses. -/
theorem theorem12 : Theorem12 :=
  theorem12_of_fixedSource geometricImplication_proved spectralFixedSourceBound_proved

/-- TPZ v1.0, Corollary 1.3, with the original low- and high-dimensional bounds. -/
theorem corollary13 : Corollary13 :=
  corollary13_of_theorems theorem11 theorem12

end Codimension
