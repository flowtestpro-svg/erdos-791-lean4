import ScopeTopology.Obstruction
import Erdos791.FiniteModelTransfer
namespace Erdos791.Astra
theorem lambdaStar_le_82989 : lambdaStar≤(82989/200000 : ℝ) :=
  lambda_82989_of_model_obstruction AstraKernel.ScopeTopology.finite_model_false
theorem lambdaStar_lt_41495 : lambdaStar<(41495/100000 : ℝ) :=
  lambdaStar_le_82989.trans_lt target_coefficient_strict
theorem shifted_basis_upper_82989 {A : Finset Nat} {n : Nat} (hA : isAdd2Basis A n) :
    (n : ℝ)+1≤(82989/200000 : ℝ)*((A.card : ℝ)+1000000000)^2 :=
  shifted_of_model_obstruction (by norm_num) (by norm_num) (by norm_num)
    AstraKernel.ScopeTopology.finite_model_false n A hA
theorem basis_upper_82989 {A : Finset Nat} {n : Nat} (hA : isAdd2Basis A n) :
    (n : ℝ)≤(82989/200000 : ℝ)*(A.card : ℝ)^2+
      (4661185557845430000/5591630587 : ℝ)*(A.card : ℝ) :=
  uniform_82989_of_model_obstruction AstraKernel.ScopeTopology.finite_model_false hA
theorem basis_upper_82989_combined {A : Finset Nat} {n : Nat} (hA : isAdd2Basis A n) :
    (n : ℝ) ≤ min
      ((82989/200000 : ℝ)*(A.card : ℝ)^2+
        (4661185557845430000/5591630587 : ℝ)*(A.card : ℝ))
      (min ((2241/5000 : ℝ)*(A.card : ℝ)^2+(17/10 : ℝ)*(A.card : ℝ)-1)
        (min ((422777/1000000 : ℝ)*(A.card : ℝ)^2+
            (574648445543/4721000000 : ℝ)*(A.card : ℝ))
          ((422399/1000000 : ℝ)*(A.card : ℝ)^2+
            (583073249441/4721000000 : ℝ)*(A.card : ℝ)))) :=
  combined_82989_of_model_obstruction AstraKernel.ScopeTopology.finite_model_false hA
end Erdos791.Astra
