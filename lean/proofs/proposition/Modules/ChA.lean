import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Chammam, arXiv:2611.33244v1, Question 7.4.
   See also the trureturing module D5.S3.Analytic.ChammamCauchyPositivity
   on Question 7.5 for the monomial basis convention. -/
noncomputable section
namespace CauchyInterval
open PowerSeries Finset
abbrev PS := PowerSeries ℝ
abbrev Pol := Polynomial ℝ
def L (f : PS) : Pol →ₗ[ℝ] ℝ :=
  (Polynomial.basisMonomials ℝ).constr ℝ (fun n => coeff n f)
def Good (f : PS) := constantCoeff f = 1 ∧ ∀ p : Pol, 0 ≤ L f (p^2)
@[simp] theorem lx (f : PS) (n : ℕ) :
    L f (Polynomial.X^n) = coeff n f := by
  simpa [L,Polynomial.coe_basisMonomials,Polynomial.monomial_one_right_eq_X_pow]
    using (Polynomial.basisMonomials ℝ).constr_basis ℝ (fun i => coeff i f) n
def P (r : PS) (n : ℕ) : Pol :=
  ∑ i ∈ range (n+1), coeff i r • (Polynomial.X ^ (n-i) : Pol)
def T (r : PS) : Pol →ₗ[ℝ] Pol :=
  (Polynomial.basisMonomials ℝ).constr ℝ (P r)
@[simp] theorem tx (r : PS) (n : ℕ) : T r (Polynomial.X^n) = P r n := by
  simpa [T,Polynomial.coe_basisMonomials,Polynomial.monomial_one_right_eq_X_pow]
    using (Polynomial.basisMonomials ℝ).constr_basis ℝ (P r) n
theorem lp (r f : PS) (n : ℕ) : L f (P r n) = coeff n (r*f) := by
  simp [P,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
theorem psucc (r : PS) (n : ℕ) :
    P r (n+1) = P r n * Polynomial.X + coeff (n+1) r • (1:Pol) := by
  unfold P
  rw [sum_range_succ, sum_mul]
  simp only [Nat.sub_self, pow_zero]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1-i=n-i+1 by omega,pow_succ,smul_mul_assoc]

theorem basisGram {f g r s h : PS} (hr : r*f=h) (hs : s*g=h) (he : r+s=1+1)
    (i j : ℕ) :
    L f (P r i * P r j) + L g (P s i * P s j) = 2 * coeff (i+j) h := by
  induction i generalizing j with
  | zero =>
    have e : coeff 0 r + coeff 0 s = 2 := by
      rw [← map_add,he,coeff_zero_eq_constantCoeff_apply,map_add,map_one]; norm_num
    have p (a : PS) : P a 0 = coeff 0 a • (1:Pol) := by simp [P]
    rw [p,p,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,map_smul,map_smul,
        lp,lp,hr,hs,zero_add,smul_eq_mul,smul_eq_mul,← add_mul,e]
  | succ i ih =>
    have e (k : ℕ) : coeff (k+1) r + coeff (k+1) s = 0 := by
      rw [← map_add,he,map_add]; simp
    have aux (a b : PS) (hab : b*a=h) :
        L a (P b (i+1) * P b j) =
        L a (P b i * P b (j+1)) + coeff (i+1) b * coeff j h -
          coeff (j+1) b * coeff i h := by
      rw [psucc,psucc,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
        one_mul,mul_one,map_add,map_add,map_smul,map_smul,lp,lp,hab,
        smul_eq_mul,smul_eq_mul,show P b i * Polynomial.X * P b j =
          P b i * (P b j * Polynomial.X) by ring]
      ring
    rw [aux f r hr, aux g s hs,show i.succ+j=i+(j+1) by omega]
    linear_combination ih (j+1) + coeff j h * e i - coeff i h * e j
end CauchyInterval
