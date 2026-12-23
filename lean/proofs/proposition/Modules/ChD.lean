import ChC
import Mathlib.Topology.Order.IsLUB
noncomputable section
namespace CauchyInterval
open PowerSeries Finset
def E (z : PS) (s : ℝ) : PS := (exp ℝ).subst (s • z)
variable {z : PS}
theorem ez (hz : constantCoeff z=0) (s : ℝ) : constantCoeff (E z s) = 1 := by
  have h : constantCoeff (s • z)=0 := by rw [constantCoeff_smul,hz,smul_zero]
  unfold E
  rw [constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero h,constantCoeff_exp,map_one]

theorem scale (hz : constantCoeff z=0) (s : ℝ) :
    E z s = subst z (rescale s (exp ℝ)) := by
  have hs := HasSubst.of_constantCoeff_zero' hz
  rw [rescale_eq_subst,subst_comp_subst_apply (HasSubst.smul_X' s) hs,subst_smul hs,
    subst_X hs]
  rfl

theorem prodE (hz : constantCoeff z=0) (a b : ℝ) : E z a*E z b=E z (a+b) := by
  rw [scale hz a,scale hz b,scale hz (a+b),
    ← subst_mul (HasSubst.of_constantCoeff_zero' hz),exp_mul_exp_eq_exp_add]

theorem cm (hz : constantCoeff z=0) (n : ℕ) : Continuous (fun s : ℝ => coeff n (E z s)) := by
  have e (s : ℝ) : coeff n (E z s) =
      ∑ j ∈ range (n+1), (s^j * coeff j (exp ℝ)) * coeff n (z^j) := by
    rw [scale hz,coeff_subst' (HasSubst.of_constantCoeff_zero' hz)]
    simp only [coeff_rescale,smul_eq_mul]
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra h
    have lt : n < i := by simpa [mem_range] using h
    have nul := coeff_of_lt_order n (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr lt)
        (le_order_pow_of_constantCoeff_eq_zero i hz))
    exact hi (by simp [nul])
  simp only [e]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_id.pow i).mul continuous_const).mul continuous_const

theorem cont (hz : constantCoeff z=0) (p : Pol) :
    Continuous (fun s : ℝ => L (E z s) p) := by
  induction p using Polynomial.induction_on' with
  | add p q h k => simp only [map_add]; exact h.add k
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
    simp only [map_smul,smul_eq_mul,lx]
    exact continuous_const.mul (cm hz n)

theorem between {S : Set ℝ} (hs : IsClosed S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, (x+y)/2 ∈ S)
    {a b c : ℝ} (ha : a ∈ S) (hc : c ∈ S) (hab : a ≤ b) (hbc : b ≤ c) :
    b ∈ S := by
  by_contra hb
  obtain ⟨x,⟨xs,xb⟩,mx⟩ := (isCompact_Icc.inter_right hs).exists_isMaxOn
    (s:=Set.Icc a b ∩ S) ⟨a,⟨le_rfl,hab⟩,ha⟩ continuousOn_id
  obtain ⟨y,⟨ys,yb⟩,my⟩ := (isCompact_Icc.inter_right hs).exists_isMinOn
    (s:=Set.Icc b c ∩ S) ⟨c,⟨hbc,le_rfl⟩,hc⟩ continuousOn_id
  have u := xs.2.lt_of_ne (by rintro rfl; contradiction)
  have v := ys.1.lt_of_ne (by rintro rfl; contradiction)
  have k := hm x xb y yb
  rcases le_total ((x+y)/2) b with e|e
  · have l : (x+y)/2 ≤ x := mx (show (x+y)/2 ∈ Set.Icc a b ∩ S from
      ⟨⟨by linarith [xs.1],e⟩,k⟩)
    linarith
  · have l : y ≤ (x+y)/2 := my (show (x+y)/2 ∈ Set.Icc b c ∩ S from
      ⟨⟨e,by linarith [ys.2]⟩,k⟩)
    linarith

theorem result (hz : constantCoeff z=0) {a b c : ℝ}
    (ha : ∀ p : Pol, 0 ≤ L (E z a) (p^2)) (hc : ∀ p : Pol, 0 ≤ L (E z c) (p^2))
    (hab : a ≤ b) (hbc : b ≤ c) : ∀ p : Pol, 0 ≤ L (E z b) (p^2) := by
  let S := {x : ℝ | ∀ p : Pol, 0 ≤ L (E z x) (p^2)}
  have closed : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_le continuous_const (cont hz (p^2))
  apply between closed _ ha hc hab hbc
  intro x hx y hy
  exact (geometric (f:=E z x) (g:=E z y) ⟨ez hz x,hx⟩ ⟨ez hz y,hy⟩
    (ez hz ((x+y)/2)) (by rw [prodE hz,prodE hz];congr 1;ring)).2
end CauchyInterval
