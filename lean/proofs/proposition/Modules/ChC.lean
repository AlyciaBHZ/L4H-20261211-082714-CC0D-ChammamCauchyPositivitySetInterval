import ChB
noncomputable section
namespace CauchyInterval
open PowerSeries

lemma dropUnit {u v z : PS} (h : constantCoeff u ≠ 0) (d : z ∣ u*v) : z ∣ v := by
  have e : (u*v)*u⁻¹=v := by rw [mul_comm u,mul_assoc,PowerSeries.mul_inv_cancel u h,mul_one]
  exact e ▸ dvd_mul_of_dvd_left d u⁻¹

lemma approx {f g : PS} (hf : Good f) (hg : Good g) (n : ℕ) :
    ∃ a b : PS, Good a ∧ Good b ∧ a*b=f*g ∧ X^(n+1) ∣ a-b := by
  induction n with
  | zero =>
    refine ⟨f,g,hf,hg,rfl,?_⟩
    rw [zero_add,pow_one,X_dvd_iff,map_sub,hf.1,hg.1,sub_self]
  | succ n ih =>
    obtain ⟨a,b,ha,hb,eq,d⟩ := ih
    obtain ⟨v,hv,ev⟩ := goodHarmonic ha hb
    let u := avg a b
    have hu : Good u := goodAvg ha hb
    have e : u+u=a+b := twice a b
    change u*v=a*b at ev
    refine ⟨u,v,hu,hv,ev.trans eq,?_⟩
    apply dropUnit (u:=u+u+u+u) (by simp only [map_add,hu.1];norm_num)
    have id : (u+u+u+u)*(u-v) = (a-b)*(a-b) := by
      linear_combination (2*u+a+b)*e - 4*ev
    rw [id, pow_succ X (n+1)]
    exact mul_dvd_mul d (X_dvd_iff.mpr (by rw [map_sub,ha.1,hb.1,sub_self]))

theorem geometric {f g h : PS} (hf : Good f) (hg : Good g)
    (hc : constantCoeff h=1) (hprod : h*h=f*g) : Good h := by
  have app (n : ℕ) : ∃ a : PS, Good a ∧ X^(n+1) ∣ a-h := by
    obtain ⟨a,b,ha,hb,e,d⟩ := approx hf hg n
    refine ⟨a,ha,?_⟩
    apply dropUnit (u:=a+h) (by rw [map_add,ha.1,hc];norm_num)
    rw [show (a+h)*(a-h)=a*(a-b) by linear_combination e-hprod]
    exact dvd_mul_of_dvd_right d a
  refine ⟨hc,fun p => ?_⟩
  have bound (q : Pol) : ∃ n : ℕ, ∀ a : PS, X^(n+1) ∣ a-h → L a q=L h q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨i,u⟩ := hp
      obtain ⟨j,v⟩ := hq
      refine ⟨i+j,fun a d => ?_⟩
      rw [map_add,map_add,u a (dvd_trans (pow_dvd_pow _ (by omega)) d),
        v a (dvd_trans (pow_dvd_pow _ (by omega)) d)]
    | monomial n c =>
      refine ⟨n,fun a d => ?_⟩
      have eq := X_pow_dvd_iff.mp d n (by omega)
      rw [map_sub,sub_eq_zero] at eq
      rw [← Polynomial.C_mul_X_pow_eq_monomial,← Polynomial.smul_eq_C_mul,
          map_smul,map_smul,lx,lx,eq]
  obtain ⟨n,u⟩ := bound (p^2)
  obtain ⟨a,ha,d⟩ := app n
  rw [← u a d]
  exact ha.2 p
end CauchyInterval
