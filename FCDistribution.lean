module

public import FCBox

@[expose] public section
open Finset Filter
noncomputable section
namespace ExactGaps.Fixed
open scoped ArithmeticFunction
open scoped BigOperators
attribute [local instance] prNZ

section Deterministic
variable {A : Type} [DecidableEq A]

lemma deterministic (s : Finset A) (q : A → Pr) (hq : Set.InjOn q s)
    {B : ℝ} (hb : 0 ≤ B) {Q : ℕ}
    (hsize : ∀ a ∈ s, (q a).val^2 ≤ Q)
    (f : (a : A) → Res (q a) → ℝ) (hs : ∀ a ∈ s, ∀ z, |f a z| ≤ B)
    (N : ℕ) [NeZero N] :
    |(𝔼 x : Fin N, ∏ a ∈ s, f a x.val) - ∏ a ∈ s, 𝔼 z, f a z| ≤
      defect B Q 1 s.card N := by
  let r := fun a : s => q a
  let F := fun z : Model r Unit => ∏ a : s, f a (z a ())
  have hF (z : Model r Unit) : |F z| ≤ B ^ s.card := by
    apply le_trans (prod_bound (fun a : s => hs a a.property (z a ())))
    simp
  have hr : Function.Injective r :=
    fun a b h => Subtype.ext (hq a.property b.property h)
  have hu : (𝔼 z, F z) = ∏ a ∈ s, 𝔼 z, f a z := by
    unfold F
    rw [mean_pi (fun (a : s) (z : Unit → Res (r a)) => f a (z ()))]
    rw [← prod_attach s (fun a => 𝔼 z, f a z)]
    exact prod_congr rfl (fun _ _ => mean_coord () _)
  have hv : (𝔼 x : Unit → Fin N, F (castModel r (fun i => (x i).val))) =
      𝔼 x : Fin N, ∏ a ∈ s, f a x.val := by
    apply Eq.trans (mean_coord () (fun x : Fin N => ∏ a : s, f a x.val))
    exact expect_congr rfl (fun x _ => prod_attach s (fun a => f a x.val))
  have h := model_transfer hr (by positivity) univ F hF
    (fun z z' he => congrArg F (funext (fun a => he a (mem_univ _)))) N
  rw [hv,hu,Fintype.card_unit] at h
  have ht : period r univ ≤ Q ^ s.card := by
    apply le_trans (prod_le_pow_card univ (fun a : s => (q a).val^2) Q (fun a _ => hsize a a.property))
    simp
  apply le_trans h
  unfold defect
  push_cast
  simp only [mul_one]
  gcongr
  exact_mod_cast ht

end Deterministic

/-! ### A fixed-depth choice of scales

Keep D fixed (depending only on the constant in the covering problem).
Write v = 2^D and b = v·l.  The block in band i has at most b slots.
Each slot has W^u(i) prime choices.  The hierarchy pays for *all* later
periodic factors by their supremum norms, eliminating a Fourier estimate.
-/

structure Layout where
  D : ℕ
  R : ℕ
  u : Fin D → ℕ
  τ : Fin D → ℕ
  hD : 0 < D
  hR : 32 * (D + 1) ≤ R
  ht : ∀ i, 16 ≤ τ i
  hs : ∀ i, (2^D)^2 * (8 * D * τ i + 10) ≤ u i
  hn : ∀ i j, i < j → u j + 6 ≤ τ i
  hr : ∀ i, D * (u i + 6) ≤ R

structure Scale extends Layout where
  W : ℕ
  l : ℕ
  hl : 1 ≤ l
  hw : 4 * (2^D + D) ≤ W
  hw' : 100 * (2 * R + 4) ≤ W
  hlog : 256 ≤ Real.log W
  small : W^(R-1) ≤ 2^D * l
  slots : D * (2^D*l) ≤ W^R

lemma pay {x w : ℝ} {a m t : ℕ} (hw : 1 ≤ w) (hc : x ≤ w^a)
    (h : a + t ≤ m) : x / w^m ≤ 1 / w^t := by
  have hw' : 0 < w := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hw'.le t))
  rw [←pow_add]
  exact pow_le_pow_right₀ hw h

lemma half_pay {w : ℝ} (hw : 2 ≤ w) (t : ℕ) :
    1 / w^(t+1) + 1 / w^(t+1) ≤ 1 / w^t := by
  have hw' : 0 < w := by linarith
  rw [pow_succ,←add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hw (pow_nonneg hw'.le t)]

namespace Scale
variable (s : Scale)

abbrev I := Fin s.D
abbrev v := 2^s.D
abbrev b := s.v * s.l
def Q := s.W ^ (4*s.R)
def H := (s.W^s.b) ^ (64*s.R)
def N := (s.W^s.b) ^ (128*s.R)
def J := (s.W^s.b) ^ (12*s.R)
def G := (s.W:ℝ)^s.b
def B (i : s.I) := (s.W:ℝ)^(s.u i+6)
def ε (i : s.I) := 1 / s.G^(4*s.D*s.τ i)
def err := 1 / s.G^(10*s.D)

lemma bpos : 1 ≤ s.b := Nat.mul_pos (pow_pos (by decide) _) s.hl
lemma wp : 0 < s.W := by have := s.hw'; omega
lemma wp' : 0 < (s.W:ℝ) := by exact_mod_cast s.wp
lemma w2 : 2 ≤ (s.W:ℝ) := by exact_mod_cast (show 2 ≤ s.W by have := s.hw'; omega)
lemma w1 : 1 ≤ (s.W:ℝ) := by exact_mod_cast s.wp
lemma wn : 1 ≤ s.W := s.wp
lemma wg : (s.W:ℝ) ≤ s.G := le_self_pow₀ s.w1 (Nat.ne_of_gt s.bpos)
lemma g2 : 2 ≤ s.G := s.w2.trans s.wg
lemma g1 : 1 ≤ s.G := s.w1.trans s.wg
lemma gp : 0 < s.G := s.wp'.trans_le s.wg
lemma rpos : 0 < s.R := by have := s.hR; omega
lemma qpos : 1 ≤ s.Q := pow_pos s.wp _
lemma ep (i : s.I) : 0 < s.ε i := one_div_pos.mpr (pow_pos s.gp _)
lemma err_pos : 0 < s.err := one_div_pos.mpr (pow_pos s.gp _)
lemma cap : (s.D : ℝ)*4 ≤ s.G := by
  apply le_trans _ s.wg
  exact_mod_cast (show s.D * 4 ≤ s.W by linarith [s.hw,Nat.zero_le (2^s.D)])
lemma vmax : (s.v:ℝ) ≤ s.W := by
  exact_mod_cast (show s.v ≤ s.W by have := s.hw; unfold v; omega)

local instance nonemptyI : Nonempty s.I := ⟨⟨0,s.hD⟩⟩
local instance nzH : NeZero s.H := ⟨ne_of_gt (pow_pos (pow_pos s.wp _) _)⟩
local instance nzN : NeZero s.N := ⟨ne_of_gt (pow_pos (pow_pos s.wp _) _)⟩

lemma vk : s.D ≤ s.v := (Nat.lt_two_pow_self).le
lemma hU (i : s.I) : s.u i + 6 ≤ s.R :=
  le_trans (Nat.le_mul_of_pos_left _ s.hD) (s.hr i)
lemma hpay (i : s.I) : 4*s.D*s.τ i*s.v + 1 ≤ s.R := by
  have hv : 1 ≤ s.v := pow_pos (by decide : 0 < (2:ℕ)) _
  have h := (s.hs i).trans ((Nat.le_add_right _ 6).trans (s.hU i))
  change s.v^2 * _ ≤ s.R at h
  have hx : s.v * (8 * s.D * s.τ i + 10) ≤ s.R := by
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)) h
  nlinarith only [hx,hv, Nat.zero_le (s.D*s.τ i*s.v)]

lemma castH : (s.H:ℝ) = s.G^(64*s.R) := by simp [H,G]
lemma castN : (s.N:ℝ) = s.G^(128*s.R) := by simp [N,G]
lemma castJ : (s.J:ℝ) = s.G^(12*s.R) := by simp [J,G]
lemma castQ : (s.Q:ℝ) = (s.W:ℝ)^(4*s.R) := by simp [Q]

lemma B_le (i : s.I) : s.B i ≤ (s.W:ℝ)^s.R :=
  pow_le_pow_right₀ s.w1 (s.hU i)
lemma B_ge (i : s.I) : 2 * (↑(s.W^s.u i : ℕ):ℝ) ≤ s.B i := by
  simp only [B,Nat.cast_pow,pow_add]
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (s.w2.trans (le_self_pow₀ s.w1 (by decide : (6:ℕ) ≠ 0)))
    (by positivity)
lemma B_pos (i : s.I) : 0 < s.B i := pow_pos s.wp' _

lemma defect_est {B : ℝ} (hb : 0 ≤ B) (hb' : B ≤ (s.W:ℝ)^s.R)
    {n t M : ℕ} (hn : 2 * (n:ℝ) ≤ s.G) (ht : t ≤ 2*s.b)
    (hm : s.G^(64*s.R) ≤ (M:ℝ)) :
    defect B s.Q n t M ≤ 1 / s.G^(32*s.R) := by
  have hg := s.gp
  let u := 2 * B^t * (n:ℝ) * (s.Q:ℝ)^t
  have hu : u ≤ s.G^(10*s.R + 1) := by
    calc
      u = 2 * (n:ℝ) * (B^t * (s.Q:ℝ)^t) := by unfold u; ring
      _ ≤ s.G * (((s.W:ℝ)^s.R)^(2*s.b) * ((s.W:ℝ)^(4*s.R))^(2*s.b)) := by
        rw [s.castQ]
        refine mul_le_mul hn (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity) hg.le
        · exact (pow_le_pow_left₀ hb hb' _).trans
            (pow_le_pow_right₀ (one_le_pow₀ s.w1) ht)
        · exact pow_le_pow_right₀ (one_le_pow₀ s.w1) ht
      _ = _ := by
        unfold G
        simp only [←pow_mul,←pow_add]
        congr 1; ring
  exact le_trans (div_le_div_of_nonneg_left (by positivity)
      (pow_pos hg (64*s.R)) hm : u / (M:ℝ) ≤ _) (pay s.g1 hu (by have := s.rpos; omega))

lemma early_defect {t : ℕ} (ht : t ≤ 2*s.b) :
    defect ((s.W:ℝ)^s.R) s.Q 1 t s.N ≤ 1 / s.G^(32*s.R) := by
  apply s.defect_est (by positivity) le_rfl (by simpa using s.g2) ht
  rw [s.castN]
  exact pow_le_pow_right₀ s.g1 (by omega)

lemma cut (i : s.I) :
    saving (s.B i) (s.W^s.u i) s.v ^ s.l ≤
    1 / s.G ^ (4*s.D*s.τ i*s.v+1) := by
  have p := s.wp'
  have hv : 1 ≤ s.v := pow_pos (by decide : 0 < (2:ℕ)) _
  have hb : saving (s.B i) (s.W^s.u i) s.v ≤
      (s.W:ℝ) ^ (8*s.v) / (s.W:ℝ) ^ (s.u i) := by
    unfold saving B
    rw [Nat.cast_pow,pow_add,mul_div_cancel_left₀ _ (pow_pos p _).ne',
      ←mul_div_assoc,←pow_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (s.W:ℝ)^(6*s.v) * (s.W:ℝ)^(s.v+1) := by gcongr; exact_mod_cast s.vmax
      _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ s.w1 (by omega)
  apply le_trans (pow_le_pow_left₀ (by unfold saving B; positivity) hb _)
  unfold G
  rw [div_pow,←pow_mul,←pow_mul,←pow_mul]
  apply pay s.w1 le_rfl
  have h := s.hs i
  change s.v ^ 2 * _ ≤ _ at h
  unfold b
  have hv2 : s.v ≤ s.v^2 := Nat.le_self_pow (by decide) _
  have hx : 8*s.v + s.v * (4*s.D*s.τ i*s.v+1) ≤ s.u i := by
    nlinarith only [h,hv2,Nat.zero_le (s.D*s.τ i*s.v^2),Nat.zero_le s.v]
  convert Nat.mul_le_mul_right s.l hx using 1
  ring

lemma box_est (i : s.I) :
    defect (s.B i) s.Q (s.D * 2) (s.v * s.l) s.H +
      saving (s.B i) (s.W^s.u i) s.v ^ s.l ≤ s.ε i ^ s.v := by
  have hd := s.defect_est (s.B_pos i).le (s.B_le i) (n := s.D*2) (t := s.v*s.l)
    (by push_cast; linarith only [s.cap]) (by unfold b; omega) s.castH.ge
  have he : 1 / s.G^(32*s.R) ≤ 1 / s.G ^ (4*s.D*s.τ i*s.v+1) :=
    one_div_le_one_div_of_le (pow_pos s.gp _) (pow_le_pow_right₀ s.g1 (by
      have := s.hpay i; omega))
  unfold ε
  rw [div_pow,one_pow,←pow_mul]
  exact (add_le_add (hd.trans he) (s.cut i)).trans (half_pay s.g2 _)

lemma tail_est (i : s.I) :
    s.G^3 * (s.ε i * (s.G^(s.τ i))^s.D) ≤ 1 / s.G^(10*s.D+1) := by
  have h : 3 + s.τ i*s.D + (10*s.D+1) ≤ 4*s.D*s.τ i := by
    nlinarith only [Nat.mul_le_mul_left s.D (s.ht i),s.hD]
  unfold ε
  rw [←pow_mul,div_mul_eq_mul_div,one_mul,←mul_div_assoc,←pow_add]
  exact pay s.g1 le_rfl h

lemma shift_est :
    2 * s.G^s.R * (↑(s.D * (s.J * s.H)):ℝ) / s.N ≤ 1 / s.G^(10*s.D+1) := by
  push_cast
  rw [s.castH,s.castJ,s.castN]
  refine pay s.g1 (a := 1+s.R+12*s.R+64*s.R) ?_ (by have := s.hR; omega)
  rw [pow_add,pow_add,pow_add,pow_one]
  calc
    _ = (2*(s.D:ℝ))*s.G^s.R*s.G^(12*s.R)*s.G^(64*s.R) := by ring
    _ ≤ _ := by have := s.gp; gcongr; linarith [s.cap, Nat.cast_nonneg (α := ℝ) s.D]

lemma early_est {t : ℕ} (ht : t ≤ 2*s.b) :
    1 / s.G^(32*s.R) + (2:ℝ)^t ≤ s.G^3 := by
  have h1 : 1 / s.G^(32*s.R) ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ s.g1) (pow_nonneg s.gp.le _)
  have h2 : (2:ℝ)^t ≤ s.G^2 := by
    unfold G
    rw [←pow_mul,mul_comm s.b]
    exact (pow_le_pow_left₀ (by norm_num) s.w2 _).trans (pow_le_pow_right₀ s.w1 ht)
  nlinarith only [h1,h2,s.g2,mul_le_mul_of_nonneg_right s.g2 (sq_nonneg s.G)]

end Scale

abbrev Signal := (p : Pr) → Res p → ℝ

def block {A : Type} (f : Signal) (r : A → Pr) (E : Finset A) (x : ℕ) :=
  ∏ a ∈ E, f (r a) x

lemma periodic_block {A : Type} (f : Signal) (r : A → Pr) {E : Finset A} {d : ℕ}
    (h : period r E ∣ d) : Periodic d (block f r E) := by
  intro x k
  refine prod_congr rfl fun a ha => ?_
  apply congrArg (f (r a))
  have hd : (r a).val^2 ∣ d := dvd_trans (dvd_prod_of_mem (fun b => (r b).val^2) ha) h
  have hz : (d : Res (r a)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp [hz]

lemma expect_attach {α : Type} (t : Finset α) (f : α → ℝ) :
    (𝔼 x ∈ t, f x) = 𝔼 x : t, f x := by
  simp only [expect_eq_sum_div_card, card_univ,Fintype.card_coe]
  rw [← sum_attach t f]; rfl

lemma prod_bound' {A : Type} {E : Finset A} {f : A → ℝ} {B : ℝ} (h : ∀ i ∈ E, |f i| ≤ B) :
    |∏ i ∈ E, f i| ≤ B ^ E.card := by
  rw [abs_prod,←prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) h

lemma mean_abs' {A : Type} {s : Finset A} (hne : s.Nonempty) {f : A → ℝ} {B : ℝ}
    (h : ∀ a ∈ s, |f a| ≤ B) : |𝔼 a ∈ s, f a| ≤ B :=
  (abs_expect_le _ _).trans (expect_le hne h)

lemma card_bands {A I : Type} [Fintype I] [DecidableEq I]
    (j : A → I) (E : Finset A) (n : I → ℕ)
    (h : ∀ i, (E.filter (fun a => j a = i)).card ≤ n i) :
    E.card ≤ ∑ i, n i := by
  have ht := sum_card_fiberwise_eq_card_filter E univ j
  rw [filter_true_of_mem (fun _ _ => mem_univ _)] at ht
  exact ht.ge.trans (sum_le_sum (fun i _ => h i))

structure Rack (s : Scale) (A : Type) [Fintype A] where
  band : A → s.I
  cap : ∀ i, (univ.filter (fun a => band a = i)).card ≤ s.b
  pool : A → Finset Pr
  count : ∀ a, (pool a).card = s.W ^ s.u (band a)
  disj : ∀ a b p, p ∈ pool a → p ∈ pool b → a = b
  small : ∀ a p, p ∈ pool a → p.val^2 ≤ s.Q

namespace Rack
variable {s : Scale} {A : Type} [Fintype A] (r : Rack s A)

def event (f : Signal) (E : Finset A) (x : ℕ) :=
  ∏ a ∈ E, 𝔼 p ∈ r.pool a, f p x

structure Good (f : Signal) : Prop where
  bounded : ∀ a p, p ∈ r.pool a → ∀ z, |f p z| ≤ s.B (r.band a)
  zero : ∀ a p, p ∈ r.pool a → (𝔼 z, f p z) = 0
  l1 : ∀ a p, p ∈ r.pool a → (𝔼 z, |f p z|) ≤ 2

lemma nonempty (a : A) : (r.pool a).Nonempty := by
  rw [← card_pos,r.count]
  exact pow_pos s.wp _

include r in
lemma total : Fintype.card A ≤ s.D * s.b := by
  simpa [Scale.I] using card_bands r.band univ (fun _ => s.b) r.cap

lemma bound {E : Finset A} {i : s.I} (h : ∀ a ∈ E, r.band a = i) : E.card ≤ s.b :=
  le_trans (card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ a,h a ha⟩)) (r.cap i)

def Pick (p : A → Pr) := ∀ a, p a ∈ r.pool a

lemma injective {p : A → Pr} (hp : r.Pick p) : Function.Injective p := by
  intro a b e
  exact r.disj a b (p b) (e ▸ hp a) (hp b)

lemma picked {p : A → Pr} (hp : r.Pick p) (E : Finset A) :
    period p E ≤ s.Q ^ E.card :=
  prod_le_pow_card _ _ _ (fun a _ => r.small a _ (hp a))

lemma expand [DecidableEq A] (f : Signal) (E : Finset A) (x : ℕ) :
    r.event f E x = 𝔼 p ∈ Fintype.piFinset r.pool, block f p E x := by
  let G := fun a (p : Pr) => if a ∈ E then f p x else 1
  have hh (p : A → Pr) : block f p E x = ∏ a, G a (p a) := by
    dsimp [G,block]
    rw [← prod_filter]
    simp
  have ht : r.event f E x = ∏ a, 𝔼 p ∈ r.pool a, G a p := by
    have hg (a : A) : (𝔼 p ∈ r.pool a, G a p) =
        if a ∈ E then (𝔼 p ∈ r.pool a, f p x) else 1 := by
      by_cases ha : a ∈ E
      · simp [G,ha]
      · simp [G,ha,expect_const (r.nonempty a)]
    simp_rw [hg]
    rw [←prod_filter]
    simp [event]
  simp_rw [hh, ht, expect_eq_sum_div_card]
  rw [prod_div_distrib,prod_univ_sum,Fintype.card_piFinset,Nat.cast_prod]

attribute [local instance] Scale.nonemptyI Scale.nzH Scale.nzN
variable [DecidableEq A]

lemma small_sums {p : A → Pr} (hp : r.Pick p) {E : Finset A} (he : E.card ≤ 2*s.b)
    {f : Signal} (hs : ∀ a z, |f (p a) z| ≤ (s.W:ℝ)^s.R) :
    |(𝔼 x : Fin s.N, block f p E x.val) - ∏ a ∈ E, 𝔼 z, f (p a) z| ≤
      1 / s.G^(32*s.R) := by
  exact (deterministic E p (r.injective hp).injOn (by positivity)
    (fun a _ => r.small a _ (hp a)) (fun a => f (p a)) (fun a _ => hs a) s.N).trans
      (s.early_defect he)

lemma light {E : Finset A} (he : E.card ≤ 2*s.b) (hne : E.Nonempty)
    {f : Signal} (hf : r.Good f) :
    |𝔼 x : Fin s.N, r.event f E x.val| ≤ s.err := by
  simp_rw [r.expand]
  rw [expect_comm]
  apply mean_abs' (Fintype.piFinset_nonempty.mpr r.nonempty)
  intro p hp
  have hr : r.Pick p := Fintype.mem_piFinset.mp hp
  have h := r.small_sums hr he (f := f)
    (fun a z => (hf.bounded a _ (hr a) z).trans (s.B_le _))
  obtain ⟨a,ha⟩ := hne
  rw [prod_eq_zero ha (hf.zero a _ (hr a)), sub_zero] at h
  exact h.trans (one_div_le_one_div_of_le (pow_pos s.gp _)
    (pow_le_pow_right₀ s.g1 (by have := s.hR; omega)))

lemma early {p : A → Pr} (hp : r.Pick p) {E : Finset A} (he : E.card ≤ 2*s.b)
    {f : Signal} (hf : r.Good f) :
    (𝔼 x : Fin s.N, |block f p E x.val|) ≤ s.G^3 := by
  let g : Signal := fun q z => |f q z|
  have h := r.small_sums hp he (f := g)
    (fun a z => by
      rw [show |g (p a) z| = |f (p a) z| by simp [g]]
      exact (hf.bounded a _ (hp a) z).trans (s.B_le _))
  simp only [block,abs_prod]
  apply le_trans (le_abs_self _)
  apply le_trans _ (s.early_est he)
  apply abs_total h
  apply prod_bound'
  intro a _
  unfold g
  rw [abs_of_nonneg (expect_nonneg (fun _ _ => abs_nonneg _))]
  exact hf.l1 a _ (hp a)

lemma box {i : s.I} {C : Finset A} (hc : C.card = s.l) (hi : ∀ a ∈ C, r.band a = i)
    (d : s.I → ℕ) (hd : ∀ a ∈ C, ∀ p ∈ r.pool a, ∀ j, (d j).Coprime p.val)
    {f : Signal} (hf : r.Good f) (c : ℕ) :
    |𝔼 h : s.I → Fin s.H × Fin s.H, cube univ
        (fun t => r.event f C (c + move d t)) h| ≤ s.ε i ^ vertices s.I := by
  let P := fun a : C => ↥(r.pool a)
  let q := fun (a : C) (p : P a) => p.val
  let F := fun (a : C) (p : P a) => f (q a p)
  have : ∀ a, Nonempty (P a) := fun a => (r.nonempty _).to_subtype
  have hq : Function.Injective (Sigma.uncurry q) := by
    rintro ⟨a,p⟩ ⟨b,t⟩ h
    change p.val = t.val at h
    have ha : a = b := Subtype.ext (r.disj a b t.val (h ▸ p.property) t.property)
    subst b
    rw [show p = t from Subtype.ext h]
  have hG : r.event f C = center q F := by
    funext x
    unfold event center
    rw [←prod_attach C (fun a => 𝔼 p ∈ r.pool a, f p x)]
    exact prod_congr rfl fun a _ => expect_attach _ (fun p => f p x)
  rw [hG]
  have hh := center_box (H := s.H) c d q hq
    (fun a p => hd a a.property _ p.property) s.qpos
    (fun a p => r.small a _ p.property)
    (m := s.W ^ s.u i)
    (fun a => by dsimp [P]; rw [Fintype.card_coe,r.count,hi a a.property])
    F (s.B_ge i)
    (fun a p z => by simpa only [hi a a.property] using hf.bounded a _ p.property z)
    (fun a p => hf.zero a _ p.property) (fun a p => hf.l1 a _ p.property)
  rw [Fintype.card_coe,hc,Fintype.card_fin] at hh
  exact hh.trans (by simpa only [vertices,Scale.I,Scale.v,Fintype.card_fin] using s.box_est i)

omit [DecidableEq A] in
lemma outside {p : A → Pr} (hp : r.Pick p) {C : Finset A}
    (E : Finset A) (hx : Disjoint C E) {a : A} (ha : a ∈ C)
    {q : Pr} (hq : q ∈ r.pool a) :
    (period p E).Coprime q.val := by
  apply Nat.Coprime.prod_left
  intro b hb
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_primes (p b).property q.property]
  intro he
  have he' : p b = q := Subtype.ext he
  have h : b = a := r.disj b a q (he' ▸ hp b) hq
  exact Finset.disjoint_left.mp hx ha (h ▸ hb)

lemma price (i : s.I) :
    s.B i ≤ (s.W:ℝ)^(s.R/s.D) := by
  apply pow_le_pow_right₀ s.w1
  rw [Nat.le_div_iff_mul_le s.hD,mul_comm]
  exact s.hr i

omit [DecidableEq A] in
lemma simultaneous {p : A → Pr} (hp : r.Pick p) {C E T : Finset A}
    (h : E.card + (C.card + T.card) ≤ s.D*s.b)
    {f : Signal} (hf : r.Good f) (x : ℕ) :
    |block f p E x * (r.event f C x * block f p T x)| ≤ s.G^s.R := by
  have hp1 (F : Finset A) : |block f p F x| ≤ ((s.W:ℝ)^(s.R/s.D))^F.card :=
    prod_bound' fun a _ => (hf.bounded a _ (hp a) x).trans (price _)
  have hp2 : |r.event f C x| ≤ ((s.W:ℝ)^(s.R/s.D))^C.card := by
    apply prod_bound'
    intro a _
    exact mean_abs' (r.nonempty a) (fun q hq => (hf.bounded a _ hq x).trans (price _))
  rw [abs_mul,abs_mul]
  apply le_trans (mul_le_mul (hp1 E) (mul_le_mul hp2 (hp1 T) (by positivity)
    (by positivity)) (by positivity) (by positivity))
  rw [←pow_add,←pow_add,←pow_mul,Scale.G,←pow_mul]
  apply pow_le_pow_right₀ s.w1
  apply le_trans (Nat.mul_le_mul_left _ h)
  rw [←mul_assoc,mul_comm s.b s.R]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

lemma heavy {p : A → Pr} (hp : r.Pick p) {i : s.I} {C E T : Finset A}
    (hc : C.card = s.l) (hi : ∀ a ∈ C, r.band a = i)
    (he : E.card ≤ 2*s.b) (ht : ∀ a ∈ T, i < r.band a)
    (hx : Disjoint C E) (hx' : Disjoint C T)
    (hsize : E.card + (C.card + T.card) ≤ s.D*s.b)
    {f : Signal} (hf : r.Good f) :
    |𝔼 x : Fin s.N, block f p E x.val * (r.event f C x.val * block f p T x.val)| ≤ s.err := by
  let U := fun j => T.filter (fun a => r.band a = j)
  let d := fun j => period p E * period p (U j)
  let g := fun j => block f p (U j)
  have hU (j : s.I) : (U j).card ≤ s.b := r.bound (i := j) (fun a h => (mem_filter.mp h).2)
  have ha (j : s.I) : d j ≤ s.J := by
    apply le_trans (Nat.mul_le_mul (r.picked hp E) (r.picked hp (U j)))
    rw [←pow_add,Scale.Q,Scale.J,←pow_mul,←pow_mul]
    apply Nat.pow_le_pow_right s.wp
    nlinarith only [Nat.mul_le_mul_left s.R he,Nat.mul_le_mul_left s.R (hU j)]
  have hd (a : A) (ha : a ∈ C) (q : Pr) (hq : q ∈ r.pool a) (j : s.I) :
      (d j).Coprime q.val := by
    exact Nat.Coprime.mul_left (r.outside hp E hx ha hq)
      (r.outside hp (U j) (hx'.mono_right (filter_subset _ _)) ha hq)
  have hg (j : s.I) (x : ℕ) : |g j x| ≤ s.G ^ (s.τ i) := by
    apply le_trans (b := ((s.W:ℝ) ^ (s.τ i)) ^ (U j).card)
    · apply prod_bound'
      intro a h
      apply le_trans (hf.bounded a _ (hp a) _)
      exact pow_le_pow_right₀ s.w1 (s.hn _ _ (ht a (mem_filter.mp h).1))
    · rw [Scale.G,←pow_mul,←pow_mul,mul_comm s.b]
      exact pow_le_pow_right₀ s.w1 (Nat.mul_le_mul_left _ (hU j))
  have e (x : ℕ) : ∏ j, g j x = block f p T x := prod_fiberwise T r.band (fun a => f (p a) x)
  have hz (x : ℕ) : |block f p E x * (r.event f C x * ∏ j, g j x)| ≤ s.G^s.R := by
    rw [e]
    exact r.simultaneous hp hsize hf x
  have h := shift_bound d (r.event f C) (block f p E) g (pow_pos s.gp _) (s.ep i).le ha
    (pow_nonneg s.gp.le _) hz (r.early hp he hf)
    (fun _ => periodic_block _ _ (dvd_mul_right _ _)) hg
    (fun _ => periodic_block _ _ (dvd_mul_left _ _))
    (r.box hc hi d hd hf)
  simp_rw [e] at h
  rw [Fintype.card_fin] at h
  exact h.trans ((add_le_add s.shift_est (s.tail_est i)).trans (half_pay s.g2 _))

/-- Uniform smallness for every nonempty set of centred slots. -/
lemma centered {f : Signal} (hf : r.Good f) (S : Finset A) (hs : S.Nonempty) :
    |𝔼 x : Fin s.N, r.event f S x.val| ≤ s.err := by
  let bandSet := fun i => S.filter (fun a => r.band a = i)
  let hot := univ.filter (fun i => s.l ≤ (bandSet i).card)
  have cold (E : Finset A) (h : E ⊆ S) (hc : ∀ a ∈ E, r.band a ∉ hot) :
      E.card ≤ s.b := by
    apply le_trans (card_bands r.band E (fun _ => s.l) ?_)
    · simp only [sum_const,card_univ,Scale.I,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_right _ s.vk
    · intro j
      by_cases hj : j ∈ hot
      · have hh : E.filter (fun a => r.band a = j) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro a ha
          obtain ⟨h1,h2⟩ := mem_filter.mp ha
          exact hc a h1 (h2.symm ▸ hj)
        simp [hh]
      · have ht : (bandSet j).card < s.l := lt_of_not_ge
          (fun he => hj (mem_filter.mpr ⟨mem_univ _,he⟩))
        exact (card_le_card (filter_subset_filter _ h)).trans ht.le
  by_cases hh : hot.Nonempty
  case neg =>
    have hc := cold S (Subset.refl _) (fun a _ h => hh ⟨_,h⟩)
    exact r.light (by omega) hs hf
  let i := hot.min' hh
  have hi : i ∈ hot := hot.min'_mem hh
  obtain ⟨C,hc,hcard⟩ := exists_subset_card_eq (show s.l ≤ (bandSet i).card from
    (mem_filter.mp hi).2)
  have hcs : C ⊆ S := hc.trans (filter_subset _ _)
  have hic : ∀ a ∈ C, r.band a = i := fun a ha => (mem_filter.mp (hc ha)).2
  let small := S.filter (fun a => r.band a < i)
  have hsmall : small.card ≤ s.b := by
    refine cold small (filter_subset _ _) ?_
    intro a ha h
    exact (not_lt_of_ge (hot.min'_le _ h)) (mem_filter.mp ha).2
  let B := S \ C
  let E := B.filter (fun a => r.band a ≤ i)
  let T := B.filter (fun a => ¬r.band a ≤ i)
  have he : E.card ≤ 2*s.b := by
    have sub : E ⊆ small ∪ bandSet i := by
      intro a ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      have h' := (mem_sdiff.mp ha).1
      rcases lt_or_eq_of_le h with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨h',h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h',h⟩)
    have hb : (bandSet i).card ≤ s.b := r.bound (i := i) (fun _ h => (mem_filter.mp h).2)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
  have ht : ∀ a ∈ T, i < r.band a := fun _ h => lt_of_not_ge (mem_filter.mp h).2
  have ds : Disjoint C B := disjoint_sdiff_self_right
  have hsize : E.card + (C.card + T.card) ≤ s.D*s.b := by
    have hET : E.card + T.card = B.card := card_filter_add_card_filter_not _
    have hB : B.card = S.card - C.card := card_sdiff_of_subset hcs
    have h1 := card_le_card hcs
    have h2 := (card_le_univ S).trans r.total
    omega
  let G := fun (p : A → Pr) (x : Fin s.N) =>
    block f p E x.val * (r.event f C x.val * block f p T x.val)
  have eq (x : Fin s.N) : r.event f S x.val =
      𝔼 p ∈ Fintype.piFinset r.pool, G p x := by
    have h : r.event f S x.val = r.event f B x.val * r.event f C x.val :=
      (prod_sdiff hcs).symm
    rw [h,r.expand f B,expect_mul]
    apply expect_congr rfl
    intro p _
    have hb : block f p B x.val = block f p E x.val * block f p T x.val :=
      (prod_filter_mul_prod_filter_not _ _ _).symm
    rw [hb]
    unfold G
    ring
  simp_rw [eq]
  rw [expect_comm]
  apply mean_abs' (Fintype.piFinset_nonempty.mpr r.nonempty)
  intro p hp
  exact r.heavy (Fintype.mem_piFinset.mp hp) hcard hic he ht
    (ds.mono_right (filter_subset _ _)) (ds.mono_right (filter_subset _ _)) hsize hf

end Rack

lemma sum_error {I : Type} {s : Finset I} {f : I → ℝ} {B : ℝ}
    (h : ∀ i ∈ s, |f i| ≤ B) : |∑ i ∈ s, f i| ≤ s.card * B :=
  (abs_sum_le_sum_abs f s).trans (by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul s (fun i => |f i|) B h)

namespace Rack
attribute [local instance] Scale.nonemptyI Scale.nzH Scale.nzN
variable {s : Scale} {A : Type} [Fintype A] [DecidableEq A] (r : Rack s A)

/-- Finite distribution estimate for the label-union functions.  A
first-moment bound replaces all support assumptions on individual slots. -/
theorem distribution (g : Signal) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1)
    (hg : ∀ a p, p ∈ r.pool a → ∀ z, 0 ≤ g p z ∧ g p z ≤ s.B (r.band a))
    (hm : ∀ a p, p ∈ r.pool a → (𝔼 z, g p z) = μ) :
    |(𝔼 x : Fin s.N, r.event g univ x.val) - μ ^ Fintype.card A| ≤
      2 ^ Fintype.card A * s.err := by
  let f : Signal := fun p z => g p z - μ
  have hf : r.Good f := by
    constructor
    · intro a p hp z
      have hb : 1 ≤ s.B (r.band a) := one_le_pow₀ s.w1
      obtain ⟨hu,hv⟩ := hg a p hp z
      unfold f; rw [abs_le]; constructor <;> linarith
    · intro a p hp
      simp only [f,expect_sub_distrib,Fintype.expect_const,hm a p hp,sub_self]
    · intro a p hp
      apply le_trans (b := 𝔼 z, (g p z + μ))
      · apply expect_le_expect
        intro z _
        apply le_trans (abs_sub _ _)
        rw [abs_of_nonneg (hg a p hp z).1,abs_of_nonneg h0]
      rw [expect_add_distrib,Fintype.expect_const,hm a p hp]
      linarith
  let b := fun S : Finset A => μ ^ (univ \ S).card
  let terms := fun S : Finset A => (𝔼 x : Fin s.N, r.event f S x.val) * b S
  have ex (n : ℕ) : r.event g univ n =
      ∑ S : Finset A, r.event f S n * b S := by
    have e (a : A) : (𝔼 p ∈ r.pool a, g p n) = (𝔼 p ∈ r.pool a, f p n) + μ := by
      rw [show (𝔼 p ∈ r.pool a, f p n) = (𝔼 p ∈ r.pool a, g p n) - μ by
        simp only [f,expect_sub_distrib,expect_const (r.nonempty a)]]
      ring
    unfold event b
    simp_rw [e]
    rw [prod_add,powerset_univ]
    simp only [prod_const]
  have he : (𝔼 x : Fin s.N, r.event g univ x.val) = ∑ S, terms S := by
    simp_rw [ex]
    rw [expect_sum_comm]
    exact sum_congr rfl (fun S _ => (expect_mul _ _ _).symm)
  rw [he,←sum_erase_add _ _ (mem_univ (∅ : Finset A)),
    show terms ∅ = μ ^ Fintype.card A by simp [terms,b,event], add_sub_cancel_right]
  apply le_trans (b := (↑((univ.erase (∅ : Finset A)).card):ℝ) * s.err)
  · apply sum_error
    intro S hS
    have hn := nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1
    unfold terms b
    rw [abs_mul,abs_of_nonneg (pow_nonneg h0 _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1)).trans (r.centered hf S hn)
  · apply mul_le_mul_of_nonneg_right _ s.err_pos.le
    exact_mod_cast (show (univ.erase (∅ : Finset A)).card ≤ 2 ^ Fintype.card A by
      simp)
end Rack

end ExactGaps.Fixed
end
