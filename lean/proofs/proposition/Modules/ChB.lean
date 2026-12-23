import ChA
noncomputable section
namespace CauchyInterval
open PowerSeries
theorem gram {f g r s h : PS} (hr : r*f=h) (hs : s*g=h) (he : r+s=1+1)
    (p q : Pol) :
    L f (T r p * T r q) + L g (T s p * T s q) = 2 * L h (p*q) := by
  induction p using Polynomial.induction_on' with
  | add p p' h1 h2 =>
    simp only [map_add,add_mul]; linarith
  | monomial i a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,← Polynomial.smul_eq_C_mul]
    simp only [map_smul,smul_mul_assoc,smul_eq_mul,tx]
    induction q using Polynomial.induction_on' with
    | add q q' h1 h2 =>
      simp only [map_add,mul_add]; linarith
    | monomial j b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,← Polynomial.smul_eq_C_mul]
      simp only [map_smul,mul_smul_comm,smul_eq_mul,tx,← pow_add,lx]
      linear_combination a*b*basisGram hr hs he i j

def avg (f g : PS) : PS := (1/2:ℝ) • (f+g)
theorem twice (f g : PS) : avg f g + avg f g = f+g := by
  unfold avg
  rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]

theorem goodAvg {f g : PS} (hf : Good f) (hg : Good g) : Good (avg f g) := by
  have e : ∀ p, L (avg f g) p + L (avg f g) p = L f p + L g p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; linarith
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,← Polynomial.smul_eq_C_mul]
      simp only [map_smul,smul_eq_mul,lx]
      rw [← mul_add,← mul_add,← map_add,twice,map_add]
  constructor
  · have k := congrArg (constantCoeff (R := ℝ)) (twice f g)
    rw [map_add,map_add,hf.1,hg.1] at k
    linarith
  · intro p
    linarith [e (p^2),hf.2 p,hg.2 p]

theorem goodHarmonic {f g : PS} (hf : Good f) (hg : Good g) :
    ∃ b : PS, Good b ∧ avg f g * b = f*g := by
  let a := avg f g
  have ha : constantCoeff a = 1 := (goodAvg hf hg).1
  have hi := PowerSeries.mul_inv_cancel a (by rw [ha]; norm_num)
  let b := f*g*a⁻¹
  have e : g*a⁻¹ + f*a⁻¹ = 1+1 := by
    rw [← add_mul,add_comm g,← twice,add_mul]
    exact congrArg (fun x : PS => x+x) hi
  refine ⟨b,⟨?_,?_⟩,?_⟩
  · simp [b,hf.1,hg.1,constantCoeff_inv,ha]
  · intro p
    have k := gram (h:=b) (f:=f) (g:=g) (by unfold b; ring) (by unfold b; ring) e p p
    simp only [← pow_two] at k
    linarith [hf.2 (T (g*a⁻¹) p),hg.2 (T (f*a⁻¹) p)]
  · change a*(f*g*a⁻¹) = f*g
    rw [show a*(f*g*a⁻¹)= f*g*(a*a⁻¹) by ring,hi,mul_one]
end CauchyInterval
