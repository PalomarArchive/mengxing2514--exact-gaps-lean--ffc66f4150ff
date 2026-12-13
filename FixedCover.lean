module

public import FCPools

@[expose] public section
open Finset Filter
noncomputable section
namespace ExactGaps.Fixed

/-! ### Choosing the scales for every large X

The depth D and all exponents are fixed before X. If L = log X,
choose W = floor(exp((log L)/R)), so W^R ≤ L ≤ 2 W^R. The number
of slots per band is the largest multiple of 2^D not exceeding
W^R / (1000 R log W).
-/

lemma choose_layout (K : ℝ) :
    ∃ d : Layout, 2 ≤ d.D ∧ 4000*K ≤ d.D := by
  obtain ⟨D,hD'⟩ := exists_nat_gt (max 2 (4000*K))
  have hD : 2 ≤ D := by exact_mod_cast (le_max_left 2 (4000*K)).trans hD'.le
  let V := (2^D)^2
  let c := V*(8*D+10)+6
  let τ (i : Fin D) := 16*c^(D-1-i.val)
  let u (i : Fin D) := V*(8*D*τ i+10)
  let R := 32*(D+1) + ∑ i, D*(u i+6)
  have hc : 0 < c := by unfold c; omega
  have ht (i : Fin D) : 16 ≤ τ i := Nat.le_mul_of_pos_right _ (pow_pos hc _)
  have h (i j : Fin D) (hij : i < j) : u j + 6 ≤ τ i := by
    have hb : u j + 6 ≤ τ j * c := by
      have e := Nat.mul_le_mul_left V (ht j)
      unfold c u
      nlinarith only [e,ht j,Nat.zero_le V]
    apply hb.trans
    unfold τ
    rw [mul_assoc,←pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc (by omega))
  have hR (i : Fin D) : D*(u i+6) ≤ R :=
    le_trans (single_le_sum (f := fun j => D*(u j+6)) (fun _ _ => Nat.zero_le _) (mem_univ i))
      (Nat.le_add_left _ _)
  exact ⟨⟨D,R,u,τ,by omega,Nat.le_add_right _ _,ht,fun i => le_rfl,h,hR⟩,hD,
    (le_max_right _ _).trans hD'.le⟩

lemma log_vanish (C : ℝ) (hc : 0 < C) : ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound (show 0 < 1/C by positivity),
    eventually_ge_atTop (1:ℝ)] with x hx h1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id_eq,abs_of_nonneg (Real.log_nonneg h1),
    abs_of_nonneg (by linarith : 0 ≤ x),one_div,le_inv_mul_iff₀ hc] at hx
  exact hx

lemma power_window {W R : ℕ} {L : ℝ} (hr : 0 < R) (hl : 0 < L) (hw : 2*R ≤ W)
    (defw : W = ⌊Real.exp (Real.log L / R)⌋₊) :
    (W:ℝ)^R ≤ L ∧ L ≤ 2*(W:ℝ)^R := by
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have hw' : 2*(R:ℝ) ≤ W := by exact_mod_cast hw
  have hw0 : 0 < (W:ℝ) := by linarith
  have he : (Real.exp (Real.log L/R))^R = L := by
    rw [←Real.exp_nat_mul,mul_div_cancel₀ _ hr'.ne',Real.exp_log hl]
  constructor
  · apply le_trans _ he.le
    exact pow_le_pow_left₀ hw0.le (by rw [defw]; exact Nat.floor_le (Real.exp_pos _).le) _
  · have h1 : Real.exp (Real.log L/R) ≤ (W:ℝ)+1 := by rw [defw]; exact (Nat.lt_floor_add_one _).le
    have h2 : (((W:ℝ)+1)/W)^R ≤ 2 := by
      apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
      rw [Real.log_pow]
      refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity))
        hr'.le) (le_trans ?_ ln2b)
      field_simp
      linarith
    rw [div_pow,div_le_iff₀ (by positivity)] at h2
    exact he.symm.le.trans ((pow_le_pow_left₀ (Real.exp_pos _).le h1 _).trans h2)

lemma round_slots {W R v : ℕ} (hr : 0 < R) (hv : 0 < v)
    (hw : 1 ≤ W) (hln : 256 ≤ Real.log W)
    (hsmall : 2000 * (R:ℝ) * v * Real.log W ≤ W) :
    ∃ l : ℕ, 1 ≤ l ∧ W^(R-1) ≤ v*l ∧
      1000 * (R:ℝ) * (↑(v*l:ℕ):ℝ) * Real.log W ≤ (W:ℝ)^R ∧
      (W:ℝ)^R ≤ 2000 * R * (↑(v*l:ℕ):ℝ) * Real.log W := by
  let c := 1000 * (R:ℝ) * v * Real.log W
  have hL : 0 < Real.log W := by linarith
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hw' : 1 ≤ (W:ℝ) := by exact_mod_cast hw
  have hw0 : 0 < (W:ℝ) := by linarith
  have hc : 0 < c := by unfold c; positivity
  have hb : 2 * c ≤ W := by unfold c; linarith
  let l := ⌊(W:ℝ)^R / c⌋₊
  have h1 : (l:ℝ) * c ≤ (W:ℝ)^R :=
    (le_div_iff₀ hc).mp (Nat.floor_le (by positivity))
  have h2 : (W:ℝ)^R < ((l:ℝ)+1)*c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one _)
  have hg : (W:ℝ) ≤ (W:ℝ)^R := le_self_pow₀ hw' hr.ne'
  have hp : 1 ≤ (l:ℝ) := by
    by_contra! he
    nlinarith only [he,hc,hb,h2,hg]
  have h3 : (W:ℝ)^R ≤ 2*l*c := by nlinarith only [hp,h2,hc]
  have hs : (W:ℝ)^(R-1) ≤ l := by
    apply le_of_mul_le_mul_right _ hw0
    rw [←pow_succ,Nat.sub_add_cancel hr]
    nlinarith only [hb,h3,Nat.cast_nonneg (α := ℝ) l]
  have hl : 1 ≤ l := by exact_mod_cast hp
  have hb' : W^(R-1) ≤ l := by exact_mod_cast hs
  refine ⟨l,hl,hb'.trans (Nat.le_mul_of_pos_left _ hv),?_,?_⟩
  · rw [Nat.cast_mul]
    unfold c at h1
    linarith only [h1]
  · rw [Nat.cast_mul]
    unfold c at h3
    linarith only [h3]

structure Valid (s : Scale) (K L : ℝ) : Prop where
  depth : 2 ≤ s.D
  size : 4000*K ≤ s.D
  lower : (s.W:ℝ)^s.R ≤ L
  upper : L ≤ 2*(s.W:ℝ)^s.R
  width : 2*K ≤ s.W
  room : 1000 * (s.R:ℝ) * s.b * Real.log s.W ≤ (s.W:ℝ)^s.R
  hosts : (s.W:ℝ)^s.R ≤ 2000 * s.R * (s.b:ℝ) * Real.log s.W

lemma big_scales (K : ℝ) : ∀ᶠ L : ℝ in atTop, ∃ s : Scale, Valid s K L := by
  obtain ⟨d,hd,hK⟩ := choose_layout K
  let v := 2^d.D
  let W := fun L : ℝ => ⌊Real.exp (Real.log L / d.R)⌋₊
  have hv : (0:ℕ) < v := by unfold v; positivity
  have hr : 0 < d.R := by have := d.hR; omega
  have hr' : 0 < (d.R:ℝ) := by exact_mod_cast hr
  have tw : Tendsto W atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
      (Real.tendsto_log_atTop.atTop_div_const hr'))
  have tc : Tendsto (fun L => (W L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tw
  have tl : Tendsto (fun L => Real.log (W L)) atTop atTop := Real.tendsto_log_atTop.comp tc
  filter_upwards [eventually_gt_atTop (0:ℝ),tw.eventually (eventually_ge_atTop (4*(v+d.D))),
    tw.eventually (eventually_ge_atTop (100*(2*d.R+4))),tc.eventually (eventually_ge_atTop (2*K)),
    tl.eventually (eventually_ge_atTop 256),
    tc.eventually (log_vanish (2000*d.R*v) (by positivity))] with L hL hw hw' kw hl hsmall
  have hw1 : 1 ≤ W L := by omega
  obtain ⟨lo,hi⟩ := power_window hr hL (by omega : 2*d.R ≤ W L) rfl
  obtain ⟨l,h1,hs,he,hf⟩ := round_slots hr hv hw1 hl hsmall
  have hx : d.D * (v*l) ≤ (W L)^d.R := by
    have h0 : (d.D:ℝ) ≤ d.R := by exact_mod_cast (show d.D ≤ d.R by have := d.hR; omega)
    have hm : (d.D:ℝ) ≤ 1000 * d.R * Real.log (W L) := by
      nlinarith only [h0,hr',hl]
    have hn := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (v*l))
    have hc : (d.D:ℝ) * (↑(v*l:ℕ):ℝ) ≤ (W L:ℝ)^d.R := by linarith only [he,hn]
    exact_mod_cast hc
  exact ⟨⟨d,W L,l,h1,hw,hw',hl,hs,hx⟩,hd,hK,lo,hi,kw,he,hf⟩

namespace Valid
variable {s : Scale} {K L : ℝ} (h : Valid s K L)

include h in
lemma size_bound (hK : 0 < K) {S : Finset ℕ}
    (hc : S.card * Real.log L ≤ K * L) : S.card ≤ s.D*s.b := by
  have hy : 0 < (s.W:ℝ)^s.R := pow_pos s.wp' _
  have hlog := Real.log_le_log hy h.lower
  rw [Real.log_pow] at hlog
  have hr : 0 < (s.R:ℝ) := by exact_mod_cast s.rpos
  have hl : 0 < Real.log s.W := by linarith [s.hlog]
  have hp := mul_pos hr hl
  have hb : 0 ≤ (s.b:ℝ) := by positivity
  have hh : (S.card:ℝ) * (s.R * Real.log s.W) ≤
      (s.D:ℝ) * s.b * (s.R * Real.log s.W) := calc
    _ ≤ K * L := (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans hc
    _ ≤ K * (2*(s.W:ℝ)^s.R) := mul_le_mul_of_nonneg_left h.upper hK.le
    _ ≤ K * (2*(2000*s.R*s.b*Real.log s.W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.hosts (by norm_num)) hK.le
    _ = (4000*K) * s.b * (s.R * Real.log s.W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.size hb) hp.le
  exact_mod_cast le_of_mul_le_mul_right hh hp

include h in
lemma label_bound (hK : 0 < K) {t : ℕ} (ht : t ≤ K*L) : t ≤ s.W^(s.R+1) := by
  have he : (t:ℝ) ≤ (s.W:ℝ)^(s.R+1) := calc
    _ ≤ K * (2*(s.W:ℝ)^s.R) := ht.trans (mul_le_mul_of_nonneg_left h.upper hK.le)
    _ = (2*K)*(s.W:ℝ)^s.R := by ring
    _ ≤ (s.W:ℝ)*(s.W:ℝ)^s.R := mul_le_mul_of_nonneg_right h.width (by positivity)
    _ = _ := (pow_succ' _ _).symm
  exact_mod_cast he

include h in
lemma number_bound {M : ℕ} (hm : 0 < M) (hc : Real.log M ≤ L/8) :
    M.primeFactors.card ≤ s.W^s.R := by
  have he : (M.primeFactors.card:ℝ) ≤ (s.W:ℝ)^s.R := by
    linarith only [avoid_cost hm,h.upper,hc,pow_nonneg s.wp'.le s.R]
  exact_mod_cast he

include h in
lemma modulus_bound {M X : ℕ} (hm : 0 < M) (hx : 0 < X) (he : L = Real.log X)
    (hc : Real.log M ≤ L/8) (hbig : 2*Real.log 100 < L) : 100*M*s.N < X := by
  have hn : 0 < (s.N:ℝ) := by rw [Scale.castN]; exact pow_pos s.gp _
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have hl : Real.log s.N ≤ L/4 := by
    rw [Scale.castN,Real.log_pow,Scale.G,Real.log_pow]
    rw [Nat.cast_mul (128:ℕ) s.R, Nat.cast_ofNat]
    have hy : 0 < L := (pow_pos s.wp' _).trans_le h.lower
    linarith only [h.room,h.lower,hy]
  have H : (100:ℝ)*M*s.N < X := by
    apply (Real.log_lt_log_iff (by positivity) hx').mp
    rw [Real.log_mul (by positivity) hn.ne',Real.log_mul (by norm_num) hm'.ne',←he]
    linarith only [hl,hbig,hc,(pow_pos s.wp' _).trans_le h.lower]
  exact_mod_cast H
end Valid

/-- The full uniform covering statement: no sparsity, primality or size
restrictions on divisors of the odd progression modulus are needed beyond
the logarithmic bound in FixedCover. -/
theorem uniform : FixedCover := by
  intro K hK
  have tl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tl.eventually (big_scales K), eventually_gt_atTop (0:ℕ),
    tl.eventually (eventually_gt_atTop (2*Real.log 100))] with X hs hX hbig
  obtain ⟨s,h⟩ := hs
  intro M hm hM S ht hc
  exact cover_of_scale s S hm h.depth (h.number_bound hm.pos hM)
    (h.modulus_bound hm.pos hX rfl hM hbig) (h.size_bound hK hc)
    (fun t hu => h.label_bound hK (ht t hu).2)

end ExactGaps.Fixed

namespace ExactGaps

/-- Uniform inert-prime exact cover, with the original quantifiers. -/
theorem fixedCover : FixedCover := Fixed.uniform

/-- For each fixed positive k, the original gap inequality without
a covering hypothesis. -/
theorem eventual_gap_unconditional (k : ℕ) (hk : 0 < k) :
    ∀ᶠ X : ℕ in atTop, (k:ℝ) / 1024 * Real.log X ≤ maxGap X :=
  eventual_gap fixedCover k hk

/-- Erdős #222: the dyadic maximum, normalized by log X, tends to infinity.
No covering or recurrence conjecture is assumed. -/
theorem superlog :
    Tendsto (fun X : ℕ => (maxGap X:ℝ) / Real.log X) atTop atTop :=
  superlog_of_fixedCover fixedCover

end ExactGaps
end
