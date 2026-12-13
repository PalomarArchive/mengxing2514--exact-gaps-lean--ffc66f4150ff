module

public import GapWitnesses
public import SplitSupply
public import TranslatedCover

@[expose] public section

/-!
Many distinct large gaps. A prime p ≡ 1 (mod 4) has an integral square
multiple y in (X/2,3X/5]. We use one translated empty window just to the
right of each y. Distinct large primes give distinct y, and each resulting
gap has at most W possible anchors y, where W is the window length.
-/

open Finset Filter
noncomputable section
namespace ExactGaps

/-- Different pairs are counted once each, regardless of representations. -/
def longPairs (X T : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (realPairs X).filter fun p => T < (p.2 : ℝ) - (p.1 : ℝ)

theorem mem_longPairs {X T : ℝ} {a b : ℕ} :
    (a,b) ∈ longPairs X T ↔ X / 2 < (a : ℝ) ∧ (b : ℝ) < X ∧ Gap a b ∧
      T < (b : ℝ) - (a : ℝ) := by
  classical
  simp only [longPairs, mem_filter, mem_realPairs, and_assoc]

namespace Fixed

def anchor (N p : ℕ) := p * (Nat.sqrt (3*N / (5*p)))^2

lemma anchor_spec {N p : ℕ} (hp : SplitPrime p) (h : 10000*p ≤ N) :
    N < 2 * anchor N p ∧ 5 * anchor N p ≤ 3 * N ∧
    p ∣ anchor N p ∧ TwoSquares (anchor N p) := by
  let t := Nat.sqrt (3*N / (5*p))
  have hpos := hp.1.pos
  have h₁ := (Nat.le_div_iff_mul_le (by omega : 0 < 5*p)).mp
    (Nat.sqrt_le (3*N / (5*p)))
  have h₂ := (Nat.div_lt_iff_lt_mul (by omega : 0 < 5*p)).mp
    (Nat.lt_succ_sqrt (3*N / (5*p)))
  change t*t*(5*p) ≤ 3*N at h₁
  change 3*N < (t+1)*(t+1)*(5*p) at h₂
  have ht : 50 ≤ t := by
    apply Nat.le_sqrt.mpr
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 5*p)).mpr (by omega)
  have hu : 5*(t+1)*(t+1) ≤ 6*t^2 := by nlinarith
  have : Fact p.Prime := ⟨hp.1⟩
  obtain ⟨u,v,he⟩ := Nat.Prime.sq_add_sq (p := p) (by have := hp.2; omega)
  refine ⟨?_,?_,dvd_mul_right p _,u*t,v*t,?_⟩
  · change N < 2 * (p*t^2)
    nlinarith only [h₂,Nat.mul_le_mul_right p hu]
  · change 5 * (p*t^2) ≤ 3*N
    nlinarith only [h₁]
  · change p*t^2 = (u*t)^2 + (v*t)^2
    rw [← he]
    ring

lemma anchor_ne {N p q : ℕ} (hp : SplitPrime p) (hq : SplitPrime q)
    (h : 10000*p ≤ N) (h' : 10000*q ≤ N) (hpq : N ≤ p*q) (hne : p ≠ q) :
    anchor N p ≠ anchor N q := by
  intro e
  obtain ⟨h₁,h₂,hp',_⟩ := anchor_spec hp h
  have hq' : q ∣ anchor N p := by rw [e]; exact (anchor_spec hq h').2.2.1
  have hd := ((Nat.coprime_primes hp.1 hq.1).mpr hne).mul_dvd_of_dvd_of_dvd hp' hq'
  have := Nat.le_of_dvd (by omega : 0 < anchor N p) hd
  omega

lemma right_square {N : ℕ} (hn : 10000 ≤ N) :
    ∃ b : ℕ, 4*N ≤ 5*b ∧ b < N ∧ TwoSquares b := by
  let j := Nat.sqrt N
  have hj : 100 ≤ j := Nat.le_sqrt.mpr hn
  have hj₁ : j*j ≤ N := Nat.sqrt_le N
  have hj₂ : N < (j+1)*(j+1) := Nat.lt_succ_sqrt N
  let b := j-1
  have hb : b+1 = j := by unfold b; omega
  refine ⟨b^2,?_,?_,b,0,by simp⟩
  · rw [← hb] at hj₂ hj
    nlinarith
  · rw [← hb] at hj₁
    nlinarith

/-- A represented anchor before a hole determines the left endpoint up to
an interval of length less than W, even if the gap itself is much longer. -/
lemma from_anchor {W N y : ℕ} {T : ℝ} (hW : 100*W ≤ N) (hN : 10000 ≤ N)
    (hy : N < 2*y) (hy' : 5*y ≤ 3*N) (hyS : TwoSquares y)
    (hole : ∃ n d : ℕ, y+d ≤ n ∧ n < y+W ∧ 0 < d ∧ T < d ∧ EmptyInterior n d) :
    ∃ a b : ℕ, N < 2*a ∧ b < N ∧ Gap a b ∧ T < (b:ℝ)-a ∧ y ≤ a ∧ a < y+W := by
  classical
  obtain ⟨n,d,hdn,hn,hd,hl,he⟩ := hole
  obtain ⟨r,hr,hr',hrS⟩ := right_square hN
  let U := (Icc y (n-d)).filter TwoSquares
  let V := (Icc n r).filter TwoSquares
  have hu : U.Nonempty := ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,hyS⟩⟩
  have hv : V.Nonempty := ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,hrS⟩⟩
  let a := U.max' hu
  let b := V.min' hv
  obtain ⟨ha,has⟩ := mem_filter.mp (show a ∈ U from max'_mem U hu)
  obtain ⟨hb,hbs⟩ := mem_filter.mp (show b ∈ V from min'_mem V hv)
  obtain ⟨hal,hau⟩ := mem_Icc.mp ha
  obtain ⟨hbl,hbu⟩ := mem_Icc.mp hb
  have hab : Gap a b := by
    refine ⟨by omega,has,hbs,?_⟩
    intro m hm hm' hmB
    by_cases h₁ : m ≤ n-d
    · have hmU : m ∈ U := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h₁⟩,hmB⟩
      exact hm.not_ge (le_max' U m hmU)
    by_cases h₂ : n ≤ m
    · have hmV : m ∈ V := mem_filter.mpr ⟨mem_Icc.mpr ⟨h₂,by omega⟩,hmB⟩
      exact hm'.not_ge (min'_le V m hmV)
    have ht := he (n-m) (mem_Ico.mpr (by omega))
    rw [Nat.sub_sub_self (by omega : m ≤ n)] at ht
    exact ht hmB
  have hag : (d:ℝ) + a ≤ b := by exact_mod_cast (show d + a ≤ b by omega)
  exact ⟨a,b,by omega,by omega,hab,by linarith only [hl,hag],hal,by omega⟩

lemma count_finite {r W : ℕ} {X T : ℝ}
    (hr : 2 ≤ r) (hw : 100*(r+1+4) ≤ W) (hl : 256 ≤ Real.log W)
    (hx : (W:ℝ)^(r+7) ≤ X) (hx' : X ≤ (W:ℝ)^(r+8))
    (holes : ∀ y : ℕ, ∃ n d : ℕ, y+d ≤ n ∧ n < y+W ∧ 0 < d ∧ T < d ∧ EmptyInterior n d) :
    W^r ≤ (longPairs X T).card := by
  classical
  let N := ⌊X⌋₊
  let P := splitBin (W^(r+1+2)) (W^(r+1+4))
  have hwp : 0 < W := by omega
  have hw2 : 10000 ≤ W^2 := by nlinarith [show 100 ≤ W by omega]
  have hN : W^(r+7) ≤ N := Nat.le_floor (by push_cast; exact hx)
  have h0 : 0 ≤ X := le_trans (by positivity) hx
  have hN' : N ≤ W^(r+8) := by exact_mod_cast (Nat.floor_le h0).trans hx'
  have ht : 10000*W ≤ N := by
    apply le_trans (Nat.mul_le_mul_right _ hw2)
    rw [←pow_succ]
    exact (Nat.pow_le_pow_right hwp (by omega : 2+1 ≤ r+7)).trans hN
  have hbig : 10000 ≤ N := by omega
  have hp (p : ↥P) : SplitPrime p.val := (splitBin_mem.mp p.property).2
  have hps (p : ↥P) : 10000 * p.val ≤ N := by
    have ha := (splitBin_mem.mp p.property).1.2
    apply le_trans (Nat.mul_le_mul hw2 ha)
    rw [←pow_add]
    exact (Nat.pow_le_pow_right hwp (by omega : 2 + (r+1+4) ≤ r+7)).trans hN
  have hi : Function.Injective (fun p : ↥P => anchor N p.val) := by
    intro p q he
    by_contra hpq
    have hpq' : N ≤ p.val * q.val := by
      have hp' := (splitBin_mem.mp p.property).1.1.le
      have hq' := (splitBin_mem.mp q.property).1.1.le
      apply le_trans _ (Nat.mul_le_mul hp' hq')
      rw [←pow_add]
      exact hN'.trans (Nat.pow_le_pow_right hwp (by omega))
    exact anchor_ne (hp p) (hp q) (hps p) (hps q) hpq' (fun e => hpq (Subtype.ext e)) he
  let y := fun p : ↥P => anchor N p.val
  have choose_pair (p : ↥P) :
      ∃ a b : ℕ, N < 2*a ∧ b < N ∧ Gap a b ∧ T < (b:ℝ)-a ∧
         y p ≤ a ∧ a < y p+W := by
    obtain ⟨h₁,h₂,_,hs⟩ := anchor_spec (hp p) (hps p)
    exact from_anchor (by omega) hbig h₁ h₂ hs (holes (y p))
  choose a b ha hb hg hd hy hy' using choose_pair
  let f := fun p : ↥P => (a p,b p)
  have hmap : ∀ p ∈ (univ : Finset ↥P), f p ∈ longPairs X T := by
    intro p _
    have hal : X < ((2*a p:ℕ):ℝ) := (Nat.floor_lt h0).mp (ha p)
    have hbl : (b p:ℝ) < (⌊X⌋₊:ℝ) := by exact_mod_cast hb p
    push_cast at hal
    exact mem_longPairs.mpr ⟨by linarith only [hal],hbl.trans_le (Nat.floor_le h0),hg p,hd p⟩
  have hfib (z : ℕ × ℕ) (_ : z ∈ longPairs X T) :
      (univ.filter (fun p : ↥P => f p = z)).card ≤ W := by
    let B := univ.filter (fun p : ↥P => f p = z)
    have hz (p : ↥P) (h : p ∈ B) : y p ≤ z.1 ∧ z.1 < y p+W := by
      rw [← (mem_filter.mp h).2]
      exact ⟨hy p,hy' p⟩
    rw [← card_range W]
    apply card_le_card_of_injOn (fun p : ↥P => z.1 - y p)
    · intro p h
      apply mem_range.mpr
      change z.1 - y p < W
      have := hz p h
      omega
    · intro p h q h' he
      apply hi
      change y p = y q
      change z.1 - y p = z.1 - y q at he
      have := (hz p h).1
      have := (hz q h').1
      omega
  have hcount := card_le_mul_card_image_of_maps_to hmap W hfib
  rw [card_univ,Fintype.card_coe] at hcount
  have hresult : W^(r+1) ≤ W * (longPairs X T).card :=
    (manySplit (by omega : 2 ≤ r+1) hw hl).trans hcount
  rw [pow_succ'] at hresult
  exact Nat.le_of_mul_le_mul_left hresult hwp

end Fixed

/-- For each fixed C and every ε > 0, every sufficiently large real X
contains at least X^(1-ε) distinct consecutive pairs with gap > C log X.
There is no requirement that the gap have a prescribed exact length. -/
theorem many_superlog (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (1 - ε) ≤ (longPairs X (C * Real.log X)).card := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 2 (8/ε))
  have hr2 : 2 ≤ r := by exact_mod_cast (le_max_left _ _).trans hr.le
  have her : 8 ≤ (r:ℝ) * ε := ((div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hr)).le
  let R := r+7
  have hrp : 0 < R := by unfold R; omega
  have hrp' : 0 < (R:ℝ) := by exact_mod_cast hrp
  let W := fun X : ℝ => ⌊Real.exp (Real.log X / R)⌋₊
  have tw : Tendsto W atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
      (Real.tendsto_log_atTop.atTop_div_const hrp'))
  have tl : Tendsto (fun X : ℝ => Real.log (W X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tw)
  let K := max C 0 * ((r:ℝ)+8)
  filter_upwards [eventually_gt_atTop (1:ℝ), tw.eventually (eventually_ge_atTop (2*R)),
    tw.eventually (eventually_ge_atTop (100*(r+1+4))),
    tl.eventually (eventually_ge_atTop 256), tw.eventually (Fixed.empty_everywhere K)]
    with X hX hw' hw hlog hempty
  have hx : 0 < X := by linarith
  have hw0 : 2 ≤ (W X : ℝ) := by exact_mod_cast (by omega : 2 ≤ W X)
  have hw1 : 0 < (W X : ℝ) := by linarith
  obtain ⟨h₁,h₂⟩ := Fixed.power_window hrp hx hw' rfl
  have h₃ : X ≤ (W X:ℝ)^(r+8) := by
    rw [show r+8 = R+1 by unfold R; omega, pow_succ']
    exact h₂.trans (mul_le_mul_of_nonneg_right hw0 (by positivity))
  have hlo : ((r:ℝ)+7)*Real.log (W X) ≤ Real.log X := by
    simpa only [R,Real.log_pow,Nat.cast_add,Nat.cast_ofNat] using
      Real.log_le_log (pow_pos hw1 R) h₁
  have hhi : Real.log X ≤ ((r:ℝ)+8)*Real.log (W X) := by
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] using Real.log_le_log hx h₃
  have ht : C * Real.log X ≤ K * Real.log (W X) := by
    have m := mul_le_mul (le_max_left C 0) hhi (Real.log_pos hX).le (le_max_right _ _)
    unfold K
    rwa [mul_assoc]
  have holes (y : ℕ) : ∃ n d : ℕ, y+d ≤ n ∧ n < y+W X ∧ 0 < d ∧
      C * Real.log X < d ∧ EmptyInterior n d := by
    obtain ⟨n,d,h1,h2,h3,h4,h5⟩ := hempty y
    exact ⟨n,d,h1,h2,h3,ht.trans_lt h4,h5⟩
  have hcount := Fixed.count_finite hr2 hw hlog h₁ h₃ holes
  have hupper : X ^ (1-ε) ≤ (W X:ℝ)^r := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx _) (pow_pos hw1 _)).mp
    rw [Real.log_rpow hx,Real.log_pow]
    have hlogw : 0 ≤ Real.log (W X) := by linarith
    have hε' : 8 ≤ ((r:ℝ)+7) * ε := by linarith
    linarith only [hhi,mul_le_mul_of_nonneg_right hε' hlogw,
      mul_le_mul_of_nonneg_left hlo hε.le]
  exact hupper.trans (by exact_mod_cast hcount)

end ExactGaps
end

#print axioms ExactGaps.many_superlog
