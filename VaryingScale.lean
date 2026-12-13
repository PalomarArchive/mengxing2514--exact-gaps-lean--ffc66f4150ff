module

public import FixedCover

@[expose] public section

/-!
An explicit sufficient growth condition for the finite covering data.
This makes the block depth a parameter of the estimate, not a constant
hidden inside an eventual quantifier.
-/
open Finset Filter
noncomputable section
namespace ExactGaps.Fixed

/-- The tower in the layout can be bounded by 2^(16 D²). -/
lemma bounded_layout (D : ℕ) (hD : 2 ≤ D) :
    ∃ d : Layout, d.D = D ∧ d.R = 2^(16*D^2) := by
  let V := (2^D)^2
  let c := 2^(8*D)
  let τ (i : Fin D) := 16*c^(D-1-i.val)
  let u (i : Fin D) := V*(8*D*τ i+10)
  let R := 2^(16*D^2)
  have hpd := Nat.lt_two_pow_self (n := D)
  have hd2 : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have hp : 0 < V := by unfold V; positivity
  have hc : 0 < c := by unfold c; positivity
  have hR : 32*(D+1) ≤ R := by
    calc
      _ ≤ 2^5 * 2^D := Nat.mul_le_mul_left _ hpd
      _ = 2^(5+D) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5+D ≤ 16*D^2)
  have ht (i : Fin D) : 16 ≤ τ i := Nat.le_mul_of_pos_right _ (pow_pos hc _)
  have hbase : V*(8*D+10)+6 ≤ c := by
    calc
      _ ≤ V*(8*D+16) := by nlinarith only [hp]
      _ ≤ V*(2^5 * 2^D) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^(D*2+(5+D)) := by unfold V; rw [←pow_mul,←pow_add,←pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : D*2+(5+D) ≤ 8*D)
  have huc (i : Fin D) : u i + 6 ≤ τ i * c := by
    apply le_trans _ (Nat.mul_le_mul_left (τ i) hbase)
    unfold u
    nlinarith only [ht i,Nat.mul_le_mul_left V (ht i),Nat.zero_le V]
  have hn (i j : Fin D) (hij : i < j) : u j + 6 ≤ τ i := by
    apply le_trans (huc j)
    unfold τ
    rw [mul_assoc,←pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc (by omega))
  have hr (i : Fin D) : D*(u i+6) ≤ R := by
    have hx : u i + 6 ≤ 16*c^D := by
      apply le_trans (huc i)
      rw [show τ i = 16*c^(D-1-i.val) from rfl,mul_assoc,←pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc (by omega))
    apply le_trans (Nat.mul_le_mul hpd.le hx)
    unfold c R
    change (2:ℕ)^D * (2^4 * (2^(8*D))^D) ≤ 2^(16*D^2)
    rw [←pow_mul,←pow_add,←pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    nlinarith only [hd2,hD]
  exact ⟨⟨D,R,u,τ,by omega,hR,ht,fun _ => le_rfl,hn,hr⟩,rfl,rfl⟩

/-- Quantify the minimum size of the base W needed for the prime supply
and the integer rounding of the number of slots. -/
lemma width_bounds {L : ℝ} (hL : 1 < L) (d : Layout) (hD : 2 ≤ d.D)
    (hR : d.R = 2^(16*d.D^2)) (hA : 1000*(d.D:ℝ)^2 ≤ Real.log (Real.log L)) :
    ∃ W : ℕ, W = ⌊Real.exp (Real.log L / d.R)⌋₊ ∧
      4*(2^d.D+d.D) ≤ W ∧ 100*(2*d.R+4) ≤ W ∧ 256 ≤ Real.log W ∧
      2000 * (d.R:ℝ) * (↑(2^d.D : ℕ) : ℝ) * Real.log W ≤ W := by
  have hr : 0 < d.R := by rw [hR]; positivity
  have hr1 : (1:ℝ) ≤ d.R := by exact_mod_cast hr
  have hrp : (0:ℝ) < d.R := by linarith
  have hv : (2:ℕ)^d.D ≤ d.R := by
    rw [hR]
    apply Nat.pow_le_pow_right (by decide)
    have : d.D ≤ d.D^2 := Nat.le_self_pow (by decide) _
    omega
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hLlog : 0 < Real.log L := Real.log_pos hL
  have hJ : 100000*(d.R:ℝ)^3 ≤ Real.log L := by
    apply (Real.log_le_log_iff (by positivity) hLlog).mp
    have h100 : Real.log 100000 ≤ 17 := by
      have h := Real.log_le_log (by norm_num : 0 < (100000:ℝ))
        (by norm_num : (100000:ℝ) ≤ 2^17)
      rw [Real.log_pow, Nat.cast_ofNat] at h
      linarith
    have hd : (2:ℝ) ≤ d.D := by exact_mod_cast hD
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,hR,Nat.cast_pow,
      Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
    nlinarith only [h100,hA,hd,mul_le_mul_of_nonneg_left hlog2 (sq_nonneg (d.D:ℝ))]
  let t := Real.log L / d.R
  let W := ⌊Real.exp t⌋₊
  have ht : 100000*(d.R:ℝ)^2 ≤ t := (le_div_iff₀ hrp).mpr (by linarith only [hJ])
  have hr2 : (d.R:ℝ) ≤ (d.R:ℝ)^2 := by nlinarith
  have ht' : 100000 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hf : Real.exp t < (W:ℝ) + 1 := Nat.lt_floor_add_one _
  have he : t*t/4 ≤ Real.exp t := by
    have ha := Real.add_one_le_exp (t/2)
    have hb : Real.exp t = Real.exp (t/2) * Real.exp (t/2) := by
      rw [← Real.exp_add, add_halves]
    rw [hb]
    nlinarith only [ha, ht0, Real.exp_pos (t/2)]
  have hw : 10000*(d.R:ℝ)^2 * t ≤ W := by
    nlinarith only [he,hf,mul_le_mul_of_nonneg_right ht ht0.le,ht']
  have hwt : t ≤ W := by nlinarith only [he,hf,ht']
  have hwp : 0 < (W:ℝ) := ht0.trans_le hwt
  have hwR : 100*(2*d.R+4) ≤ W := by
    have : 100*(2*(d.R:ℝ)+4) ≤ W := by linarith only [hr1,ht,hr2,hwt]
    exact_mod_cast this
  have hwv : 4*(2^d.D+d.D) ≤ W := by
    have := Nat.lt_two_pow_self (n := d.D)
    omega
  have huw : Real.log W ≤ t :=
    (Real.log_le_log hwp (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have hlw : 256 ≤ Real.log W := by
    have hu : Real.exp t ≤ 2*(W:ℝ) := by linarith
    have hb := Real.log_le_log (Real.exp_pos _) hu
    rw [Real.log_exp,Real.log_mul (by norm_num) hwp.ne'] at hb
    linarith
  refine ⟨W,rfl,hwv,hwR,hlw,?_⟩
  have hv' : (↑(2^d.D : ℕ) : ℝ) ≤ d.R := by exact_mod_cast hv
  have hmul : 2000 * (d.R:ℝ) * (↑(2^d.D : ℕ) : ℝ) ≤ 10000 * (d.R:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hv' hrp.le,sq_nonneg (d.R:ℝ)]
  exact (mul_le_mul hmul huw (by linarith) (by positivity)).trans hw

lemma scales_vary {L K : ℝ} (hL : 1 < L) {D : ℕ} (hd : 2 ≤ D)
    (hk : 4000*K ≤ D) (hA : 1000*(D:ℝ)^2 ≤ Real.log (Real.log L)) :
    ∃ s : Scale, Valid s K L := by
  obtain ⟨d,he,hR⟩ := bounded_layout D hd
  subst D
  obtain ⟨W,hW,hw,hw',hl,hsmall⟩ := width_bounds hL d hd hR hA
  let v := 2^d.D
  have hv : (0:ℕ) < v := by unfold v; positivity
  have hr : 0 < d.R := by have := d.hR; omega
  have hr' : 0 < (d.R:ℝ) := by exact_mod_cast hr
  have hK := hk
  have kw : 2*K ≤ (W:ℝ) := by
    have hdw : (d.D:ℝ) ≤ W := by exact_mod_cast (show d.D ≤ W by omega)
    linarith
  have hL0 : 0 < L := by linarith
  have hw1 : 1 ≤ W := by omega
  obtain ⟨lo,hi⟩ := power_window hr (by linarith : 0 < L) (by omega : 2*d.R ≤ W) hW
  obtain ⟨l,h1,hs,he,hf⟩ := round_slots hr hv hw1 hl hsmall
  have hx : d.D * (v*l) ≤ (W)^d.R := by
    have h0 : (d.D:ℝ) ≤ d.R := by exact_mod_cast (show d.D ≤ d.R by have := d.hR; omega)
    have hm : (d.D:ℝ) ≤ 1000 * d.R * Real.log (W) := by
      nlinarith only [h0,hr',hl]
    have hn := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (v*l))
    have hc : (d.D:ℝ) * (↑(v*l:ℕ):ℝ) ≤ (W:ℝ)^d.R := by linarith only [he,hn]
    exact_mod_cast hc
  exact ⟨⟨d,W,l,h1,hw,hw',hl,hs,hx⟩,hd,hK,lo,hi,kw,he,hf⟩

end ExactGaps.Fixed
end

#print axioms ExactGaps.Fixed.scales_vary
