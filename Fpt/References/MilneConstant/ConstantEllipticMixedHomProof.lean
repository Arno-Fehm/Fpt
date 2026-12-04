import Fpt.References.MilneConstant.ConstantEllipticThetaAssembly
import Fpt.References.MilneConstant.ThetaGroundKernelGaloisCompatibility

namespace Fpt.MilneConstant

/-- Every equivariant mixed Tate map in the characteristic-three application
is rationally realized by ground-field homomorphisms. -/
theorem constantEllipticMixedHom : ConstantEllipticMixedHom := by
  apply constantEllipticMixedHom_of_linearizesIsotropicTheta
  intro k K _ _ _ _ _ _ _ _
  exact TateGraph.linearizesIsotropicTheta_canonical (k := k) (K := K)

end Fpt.MilneConstant
