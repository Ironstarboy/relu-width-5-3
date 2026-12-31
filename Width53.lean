import Mathlib
import TauCeti.AlgebraicTopology.Sphere.Suspension
import AtlasOfSpheres.Theory.Classical.SecondStemValue

/-!
# Exact minimal width for ReLU approximation from ℝ⁵ to ℝ³

The target is Left to Solve g-relu-minimal-width-5-3. This file includes the
problem definitions verbatim. It proves the negative answer to universality at
width seven, the constructive width-eight upper bound, and the full threshold.

* Width53.uniform_gap gives a single norm-preserving target on the closed
  max-norm ball of radius four, with uniform error at least one half.
* OMA.S_g_relu_minimal_width_5_3.main is the problem's Lean statement.
* Width53.sharp and Width53.minimum_width give the exact threshold.
* Width53.Explicit.realFormula is a specified quartic polynomial.
* Width53.Explicit.real_formula_gap verifies its error bound of 1/2 on
  [-4,4]^5, and unit_cube_gap gives 1/18 for the centered polynomial on
  [0,1]^5. The scaled version unit_cube_step proves R1.H2 directly.

The explicit example uses the pointed Hopf map twice. All three real
coordinate formulas are matched to the topological construction in Lean.
The lower bound uses a nonzero double suspension and a complex line to isolate
the zeros of a projection. The padded linear perturbation is the argument of
Chu and Weinkove and Shmalo, now on a thick disk. The upper bound uses ordered
affine clamps, with all centers chosen in the given compact set.

External libraries used for topology (Apache-2.0):
  TauCetiProject/TauCeti, 7e5df5431275b4b4a2ed2abb835344a65ddb57ac
  konradvoelkel/spheres, a4066cc479caf855ae4785010001c57d3ff07a69
Lean 4.38.0-rc2, Mathlib 3b556f815b813d7d43e156c4ffc2c07abb413ce0.
-/

-- ComplexLine
noncomputable section
open Set Metric Topology
open scoped unitInterval ComplexConjugate
namespace Width53

/- A line in ℂ² with slope z/l, completed by the vertical line where l=0.
   We keep a redundant second equation so no division at a pole is needed. -/
namespace Line
abbrev V := ℂ × ℂ

def good (l m : ℝ) (z : ℂ) (v : V) : Prop :=
  (l : ℂ) * v.2 = z * v.1 ∧ (m : ℂ) * v.1 = 0

def op (l m : ℝ) (z : ℂ) (v : V) : V :=
  let c := (l : ℂ) * v.1 + conj z * v.2
  ((l : ℂ) * c, z * c + m * v.2)

lemma op_good {l m : ℝ} (h : l * m = 0) (z : ℂ) (v : V) :
    good l m z (op l m z v) := by
  rcases mul_eq_zero.mp h with h|h
  · simp [good, op, h]
  · simp [good, op, h, mul_left_comm]

lemma op_ne {l m : ℝ} {z : ℂ} {v : V}
    (hm : 0 ≤ m) (hp : l = 0 → z = 0 → m ≠ 0)
    (hv : v ≠ 0) (hg : good l m z v) : op l m z v ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := hg
  have hpos : 0 < l^2 + Complex.normSq z + m := by
    have hn := Complex.normSq_nonneg z
    by_contra! h
    have l0 : l = 0 := by nlinarith
    have z0 : z = 0 := Complex.normSq_eq_zero.mp (by nlinarith)
    exact hp l0 z0 (by nlinarith)
  have hc : (↑(l^2 + Complex.normSq z + m) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  intro h
  have h₃ := congrArg Prod.fst h
  have h₄ := congrArg Prod.snd h
  simp only [op, Prod.fst_zero, Prod.snd_zero] at h₃ h₄
  have h₅ := Complex.mul_conj z
  apply hv
  refine Prod.ext (mul_left_cancel₀ hc ?_) (mul_left_cancel₀ hc ?_)
  · push_cast
    simp only [Prod.fst_zero, mul_zero]
    linear_combination h₃ + h₂ - (conj z)*h₁ - v.1*h₅
  · push_cast
    simp only [Prod.snd_zero, mul_zero]
    linear_combination h₄ + (l:ℂ)*h₁ - v.2*h₅

lemma normalize {l m : ℝ} {z : ℂ} {v : V} (h : good l m z v) (c : ℝ) :
    good l m z (c • v) := by
  simp only [good, Prod.smul_fst, Prod.smul_snd, Complex.real_smul] at *
  constructor
  · rw [mul_left_comm, h.1, mul_left_comm]
  · rw [mul_left_comm, h.2, mul_zero]

/-- Sufficiently short moves of a continuous family of these lines never
    annihilate a unit section under the new projection. -/
lemma step {K : Type} [TopologicalSpace K] [CompactSpace K]
    (l m : ℝ × K → ℝ) (z : ℝ × K → ℂ)
    (hl : Continuous l) (hm : Continuous m) (hz : Continuous z)
    (hpos : ∀ p, 0 ≤ m p) (hnever : ∀ p, l p = 0 → z p = 0 → m p ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ I, ∀ k : K, ∀ v : V, ‖v‖ = 1 →
      good (l (r,k)) (m (r,k)) (z (r,k)) v →
      ∀ d : ℝ, |d| < ε → op (l (r+d,k)) (m (r+d,k)) (z (r+d,k)) v ≠ 0 := by
  let a : ℝ × ((I × K) × sphere (0 : V) 1) → ℝ × K := fun p => (p.2.1.1.val,p.2.1.2)
  let b : ℝ × ((I × K) × sphere (0 : V) 1) → ℝ × K := fun p => (p.2.1.1.val + p.1,p.2.1.2)
  let w : ℝ × ((I × K) × sphere (0 : V) 1) → V := fun p => p.2.2.val
  let U : Set (ℝ × ((I × K) × sphere (0 : V) 1)) := {p |
    (l (a p) : ℂ) * (w p).2 ≠ z (a p) * (w p).1 ∨
    (m (a p) : ℂ) * (w p).1 ≠ 0 ∨
    op (l (b p)) (m (b p)) (z (b p)) (w p) ≠ 0}
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hw : Continuous w := by unfold w; fun_prop
  have hu : IsOpen U := by
    exact IsOpen.union (isOpen_ne_fun (by fun_prop) (by fun_prop)) <|
      IsOpen.union (isOpen_ne_fun (by fun_prop) continuous_const)
        (isOpen_ne_fun (by unfold op; fun_prop) continuous_const)
  have hs : ({0} : Set ℝ) ×ˢ (univ : Set ((I × K) × sphere (0 : V) 1)) ⊆ U := by
    rintro ⟨d,⟨⟨r,k⟩,v⟩⟩ ⟨hd,_⟩
    change d = 0 at hd
    subst d
    simp only [U, Set.mem_ofPred_eq, a, b, w, add_zero]
    by_cases h₁ : (l (r.val,k) : ℂ) * v.val.2 = z (r.val,k) * v.val.1
    · by_cases h₂ : (m (r.val,k) : ℂ) * v.val.1 = 0
      · right; right
        apply op_ne (hpos _) (hnever _) _ ⟨h₁,h₂⟩
        exact ne_of_mem_sphere v.property one_ne_zero
      · exact Or.inr (Or.inl h₂)
    · exact Or.inl h₁
  obtain ⟨u,t,hu',_,h0,ht,hut⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hu hs
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hu' 0 (h0 (mem_singleton _))
  refine ⟨ε,hε,?_⟩
  intro r hr k v hv hg d hd
  let p : ((I × K) × sphere (0 : V) 1) := ((⟨r,hr⟩,k),⟨v,by simpa [mem_sphere] using hv⟩)
  have h := hut (show (d,p) ∈ u ×ˢ t from ⟨hsub (by simpa [mem_ball] using hd),ht (mem_univ _)⟩)
  exact (h.resolve_left (not_not.mpr hg.1)).resolve_left (not_not.mpr hg.2)

lemma unit_good {l m : ℝ} {z : ℂ} (hlm : l * m = 0) :
    ∃ v : V, ‖v‖ = 1 ∧ good l m z v := by
  by_cases h : l = 0
  · refine ⟨(0,1), ?_, ?_⟩
    · simp [Prod.norm_def]
    · simp [good, h]
  · let v : V := (l,z)
    have hn : v ≠ 0 := fun hv => h (Complex.ofReal_eq_zero.mp (congrArg Prod.fst hv))
    have hg : good l m z v := by
      simp only [good,v,mul_comm (z : ℂ)]
      simp [(mul_eq_zero.mp hlm).resolve_left h]
    exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, hn], normalize hg _⟩

/-- Transport a nonvanishing section outwards from a constant family. -/
theorem section_exists {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (l m : ℝ × K → ℝ) (z : ℝ × K → ℂ)
    (hl : Continuous l) (hm : Continuous m) (hz : Continuous z)
    (hpos : ∀ p, 0 ≤ m p) (hnever : ∀ p, l p = 0 → z p = 0 → m p ≠ 0)
    (hlm : ∀ p, l p * m p = 0)
    (hzero : ∀ p q : K, l (0,p) = l (0,q) ∧ m (0,p) = m (0,q) ∧ z (0,p) = z (0,q)) :
    ∃ v : K → V, Continuous v ∧ ∀ k, v k ≠ 0 ∧ good (l (1,k)) (m (1,k)) (z (1,k)) (v k) := by
  obtain ⟨ε,hε,hstep⟩ := step l m z hl hm hz hpos hnever
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  let d : ℝ := 1 / ((n : ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  have hend : ((n+1 : ℕ) : ℝ) * d = 1 := by
    push_cast
    unfold d
    field_simp
  let S (r : ℝ) := ∃ v : K → V, Continuous v ∧ ∀ k, ‖v k‖ = 1 ∧
    good (l (r,k)) (m (r,k)) (z (r,k)) (v k)
  have loop (i : ℕ) (hi : i ≤ n + 1) : S (i*d) := by
    induction i with
    | zero =>
      let q : K := Classical.arbitrary _
      obtain ⟨w,hw,hw'⟩ := unit_good (z := z (0,q)) (hlm (0,q))
      refine ⟨fun _ => w,continuous_const,fun k => ⟨hw,?_⟩⟩
      obtain ⟨h1,h2,h3⟩ := hzero k q
      simpa only [Nat.cast_zero, zero_mul,h1,h2,h3] using hw'
    | succ i ih =>
      have hi' : i ≤ n + 1 := by omega
      obtain ⟨v,hv,hvg⟩ := ih hi'
      have hr : (i:ℝ)*d ∈ I := by
        refine ⟨by positivity, ?_⟩
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi') hd.le).trans_eq hend
      have hi'' : (↑(i+1 : ℕ) : ℝ) * d = i*d + d := by push_cast; ring
      rw [hi'']
      let w (k : K) := op (l (i*d+d,k)) (m (i*d+d,k)) (z (i*d+d,k)) (v k)
      have hw : Continuous w := by unfold w op; fun_prop
      have hne (k) : w k ≠ 0 :=
        hstep _ hr _ _ (hvg k).1 (hvg k).2 d (by rw [abs_of_pos hd]; exact hn)
      refine ⟨fun k => ‖w k‖⁻¹ • w k, (hw.norm.inv₀ (fun k => norm_ne_zero_iff.mpr (hne k))).smul hw,
        fun k => ⟨?_, normalize (op_good (hlm _) _ _) _⟩⟩
      simp [norm_smul, hne k]
  have hfinal : S 1 := hend ▸ loop (n+1) le_rfl
  obtain ⟨v,hv,hg⟩ := hfinal
  refine ⟨v,hv,fun k => ⟨?_,(hg k).2⟩⟩
  exact norm_ne_zero_iff.mp ((hg k).1.trans_ne one_ne_zero)

end Line
end Width53

end

-- Exterior
noncomputable section
open Set Metric Topology
open scoped unitInterval ComplexConjugate
namespace Width53

abbrev X := Fin 5 → ℝ
abbrev Y := Fin 3 → ℝ
abbrev Z := ℝ × Y
abbrev D := X × ℂ
abbrev W := Y × Z

namespace Exterior

/-- Two overlapping charts on punctured four-space. -/
def slit (s : ℝ) : Set Z := {z | 0 < s * z.1 ∨ z.2 ≠ 0}

lemma open_slit (s : ℝ) : IsOpen (slit s) :=
  IsOpen.union (isOpen_lt (g := fun z : Z => s * z.1) (f := fun _ => (0:ℝ)) continuous_const
    (by fun_prop)) (isOpen_ne_fun (g := fun _ => (0:Y)) continuous_snd continuous_const)

lemma slit_ne (s : ℝ) : slit s ⊆ ({0}ᶜ : Set Z) := by
  intro z h hz
  change z = 0 at hz
  simp [slit, hz] at h

lemma simple_slit (s : ℝ) (hs : s ≠ 0) : IsSimplyConnected (slit s) := by
  have hsq : 0 < s*s := mul_self_pos.mpr hs
  have h : StarConvex ℝ (s,0) (slit s) := by
    intro z hz a b ha hb hab
    by_cases h : b = 0
    · have ha' : a = 1 := by linarith
      simp [slit,h,ha',hsq]
    rcases hz with hz|hz
    · left
      change 0 < s * (a*s + b*z.1)
      have hh := mul_pos (lt_of_le_of_ne hb (Ne.symm h)) hz
      nlinarith [mul_nonneg ha hsq.le]
    · right
      simpa [h] using smul_ne_zero h hz
  have : ContractibleSpace (slit s) := h.contractibleSpace ⟨(s,0),Or.inl hsq⟩
  exact inferInstanceAs (SimplyConnectedSpace (slit s))

lemma logarithm (g : Z → ℂ) (hg : ContinuousOn g {0}ᶜ) (hne : ∀ x ≠ 0, g x ≠ 0) :
    ∃ f : Z → ℂ, ContinuousOn f {0}ᶜ ∧ ∀ x ≠ 0, Complex.exp (f x) = g x := by
  classical
  have logs (s : ℝ) (hs : s ≠ 0) :=
    Complex.exists_continuousOn_eqOn_exp_comp (simple_slit s hs) (open_slit s)
      (hg.mono (slit_ne s)) (by
        rintro ⟨x,hx,hx'⟩
        exact hne x (slit_ne s hx) hx')
  obtain ⟨f,hf,hfe⟩ := logs 1 one_ne_zero
  obtain ⟨f',hf',hfe'⟩ := logs (-1) (by norm_num)
  let U : Set Z := (univ : Set ℝ) ×ˢ ({0}ᶜ : Set Y)
  have hp : IsPathConnected U :=
    isPathConnected_univ.prod (isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by simp [Y])) 0)
  have hu (s : ℝ) : U ⊆ slit s := fun _ h => Or.inr h.2
  obtain ⟨p,hp'⟩ := hp.nonempty
  let b (x : Z) := f' x + (f p - f' p)
  have hb : ContinuousOn b (slit (-1)) := hf'.add continuousOn_const
  have hbe : ∀ x ∈ slit (-1), Complex.exp (b x) = g x := by
    intro x hx
    have hp0 : g p ≠ 0 := hne p (slit_ne 1 (hu 1 hp'))
    unfold b
    rw [ Complex.exp_add, Complex.exp_sub, show Complex.exp (f p) = g p from hfe (hu 1 hp'),
      show Complex.exp (f' p) = g p from hfe' (hu (-1) hp'), div_self hp0, mul_one]
    exact hfe' hx
  have heq : EqOn f b U := by
    apply Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hp.isConnected.isPreconnected
      (hf.mono (hu 1)) (hb.mono (hu (-1))) _ hp' (by unfold b; ring)
    intro z hz
    apply Subtype.ext
    exact (hfe (hu 1 hz)).trans (hbe z (hu (-1) hz)).symm
  let F := fun z : Z => if z ∈ slit 1 then f z else b z
  have eq₁ : EqOn F f (slit 1) := fun x h => by simp [F,h]
  have eq₂ : EqOn F b (slit (-1)) := by
    intro z hz
    dsimp [F]
    split_ifs with h
    · apply heq
      refine ⟨mem_univ _, ?_⟩
      change z.2 ≠ 0
      rcases hz with hz | hz <;> rcases h with h|h <;> first | assumption | linarith
    · rfl
  have cover (z : Z) (hz : z ≠ 0) : z ∈ slit 1 ∨ z ∈ slit (-1) := by
    by_cases h : z.2 = 0
    · have h₁ : z.1 ≠ 0 := fun e => hz (Prod.ext e h)
      rcases lt_or_gt_of_ne h₁ with hl|hl
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (Or.inl (by linarith))
    · exact Or.inl (Or.inr h)
  refine ⟨F,?_,?_⟩
  · intro z hz
    rcases cover z hz with hi | hi
    · exact ((hf.congr eq₁).continuousAt ((open_slit _).mem_nhds hi)).continuousWithinAt
    · exact ((hb.congr eq₂).continuousAt ((open_slit _).mem_nhds hi)).continuousWithinAt
  · intro z hz
    rcases cover z hz with hi|hi
    · rw [eq₁ hi]; exact hfe hi
    · rw [eq₂ hi]; exact hbe _ hi

/-- A nonzero complex-valued function on a three-sphere extends without zeros. -/
theorem fill (R : ℝ) (hR : 0 < R) (g : Z → ℂ) (hg : Continuous g)
    (hne : ∀ z : Z, ‖z‖ = R → g z ≠ 0) :
    ∃ B : Z → ℂ, Continuous B ∧ (∀ z, B z ≠ 0) ∧ ∀ z, ‖z‖ = R → B z = g z := by
  let r : Z → Z := fun z => (R / ‖z‖) • z
  have hr : ContinuousOn r {0}ᶜ := by
    exact (continuousOn_const.div continuous_norm.continuousOn
      (fun _ hx => norm_ne_zero_iff.mpr hx)).smul continuousOn_id
  have hh (x : Z) (hx : x ≠ 0) : g (r x) ≠ 0 := by
    apply hne
    simp [r,norm_smul, abs_of_pos hR, hx]
  obtain ⟨f,hf,he⟩ := logarithm (g ∘ r) (hg.comp_continuousOn hr) hh
  have hs : sphere (0 : Z) R ⊆ {0}ᶜ := fun _ h => ne_of_mem_sphere h hR.ne'
  obtain ⟨F,hF⟩ := ContinuousMap.exists_extension (show IsClosed (sphere (0 : Z) R) from isClosed_sphere).isClosedEmbedding_subtypeVal (⟨_, (hf.mono hs).domRestrict⟩ : C(sphere (0 : Z) R,ℂ))
  refine ⟨fun z => Complex.exp (F z),by fun_prop,fun _ => Complex.exp_ne_zero _,?_⟩
  intro z hz
  have hzs : z ∈ sphere (0 : Z) R := by simpa [mem_sphere] using hz
  have h₁ : F z = f z := DFunLike.congr_fun hF ⟨z,hzs⟩
  change Complex.exp (F z) = g z
  rw [h₁,he z (hs hzs)]
  simp [r,hz,hR.ne']

end Exterior
section Clip
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def clip (R : ℝ) (x : E) : E := (R / max R ‖x‖) • x
lemma clip_cont {R : ℝ} (hr : 0 < R) : Continuous (clip (E:=E) R) := by
  unfold clip
  exact (continuous_const.div (continuous_const.max continuous_id.norm)
    (fun x => (lt_of_lt_of_le hr (le_max_left _ _)).ne')).smul continuous_id
lemma clip_eq {R : ℝ} (hr : 0 < R) {x : E} (hx : ‖x‖ ≤ R) : clip R x = x := by
  simp [clip,max_eq_left hx,hr.ne']
lemma clip_norm {R : ℝ} (hr : 0 < R) {x : E} (hx : R ≤ ‖x‖) : ‖clip R x‖ = R := by
  have hn := (hr.trans_le hx).ne'
  rw [clip,norm_smul,max_eq_right hx,Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact div_mul_cancel₀ _ hn
lemma clip_le {R : ℝ} (hr : 0 < R) (x : E) : ‖clip R x‖ ≤ R := by
  rcases le_total ‖x‖ R with h|h
  · rwa [clip_eq hr h]
  · exact (clip_norm hr h).le
end Clip

end Width53

end

-- Factor
noncomputable section
open Set Metric Topology
open scoped unitInterval ComplexConjugate
namespace Width53

/-- The first three coordinates approximate a norm-preserving (not necessarily
    linear) cone all across a thickened disk. -/
def Close (F : X → Y) (H : D ≃ₜ W) : Prop :=
  ∀ p : D, ‖p‖ ≤ 4 → ‖(H p).1 - F p.1‖ < 1/2

namespace Separation

def leftWeight (r : ℝ) := min 1 (max 0 (3 - r))
def rightWeight (r : ℝ) := max 0 (r - 3)

lemma weights (r : ℝ) : leftWeight r * rightWeight r = 0 := by
  rcases le_total r 3 with hr|hr
  · simp [rightWeight, max_eq_left (sub_nonpos.mpr hr)]
  · simp [leftWeight,max_eq_left (sub_nonpos.mpr hr)]

lemma left_zero (r : ℝ) (hr : leftWeight r = 0) : 3 ≤ r := by
  by_contra! h
  exact (lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr h))).ne' hr

lemma left_one (r : ℝ) (hr : r ≤ 1) : leftWeight r = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

lemma no_shell {F : X → Y} {H : D ≃ₜ W} (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H)
    (p : D) (hy : ‖(H p).1‖ ≤ 2) (ht : p.2 = 0) (hx : ‖p.1‖ = 3) : False := by
  have h := hc p (by rw [Prod.norm_def,hx,ht,norm_zero]; norm_num)
  have hb := norm_sub_norm_le (F p.1) (H p).1
  rw [hn,hx,norm_sub_rev] at hb
  linarith

/-- The section is pulled back to the entire ambient space, clamping each
    block at its outer radius. -/
def cut (R : ℝ) (w : W) : W := (clip 2 w.1, clip R w.2)

lemma cut_cont (R : ℝ) (hR : 0 < R) : Continuous (cut R) :=
  ((clip_cont (by norm_num : (0 : ℝ) < 2)).comp continuous_fst).prodMk
    ((clip_cont hR).comp continuous_snd)

lemma transport {F : X → Y} {H : D ≃ₜ W} (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H)
    (R : ℝ) (hR : 2 < R) :
    ∃ v : W → Line.V, Continuous v ∧ ∀ w : W,
      let q := H.symm (cut R w)
      v w ≠ 0 ∧ Line.good (leftWeight ‖q.1‖) (rightWeight ‖q.1‖) q.2 (v w) := by
  have hr : 0 < R := by linarith
  let K := closedBall (0 : W) R
  have hi : (0 : W) ∈ K := mem_closedBall_self hr.le
  have : Nonempty K := ⟨⟨0,hi⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let p : ℝ × K → D := fun u => H.symm (cut R (u.1 • u.2.val))
  have hp : Continuous p :=
    H.symm.continuous.comp ((cut_cont R hr).comp
      (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)))
  let l : ℝ × K → ℝ := fun u => leftWeight ‖(p u).1‖
  let m : ℝ × K → ℝ := fun u => rightWeight ‖(p u).1‖
  let z : ℝ × K → ℂ := fun u => (p u).2
  have hl : Continuous l := by unfold l leftWeight; fun_prop
  have hm : Continuous m := by unfold m rightWeight; fun_prop
  have hs (u : ℝ × K) (h1 : l u = 0) (h2 : z u = 0) (h3 : m u = 0) : False := by
    have h4 := left_zero _ h1
    have h5 : ‖(p u).1‖ - 3 ≤ 0 := le_trans (le_max_right _ _) h3.le
    apply no_shell hn hc (p u) _ h2 (by linarith)
    simp only [p,Homeomorph.apply_symm_apply,cut]
    exact clip_le (by norm_num) _
  obtain ⟨s,hsc,hsg⟩ := Line.section_exists l m z hl hm hp.snd
    (fun _ => le_max_left _ _) hs (fun u => weights _) (by
      intro u v
      simp [l,m,z,p])
  let j : W → K := fun w => ⟨cut R w, mem_closedBall_zero_iff.mpr (norm_prod_le_iff.mpr
    ⟨(clip_le (by norm_num : (0:ℝ)<2) _).trans hR.le, clip_le hr _⟩)⟩
  refine ⟨s ∘ j,hsc.comp ((cut_cont R hr).subtype_mk _),?_⟩
  intro w
  have hc' : cut R (cut R w) = cut R w := by
    unfold cut
    simp only [clip_eq (by norm_num : (0:ℝ) < 2) (clip_le (by norm_num) w.1),
      clip_eq hr (clip_le hr w.2)]
  simpa only [p,l,m,z,j,one_smul,hc',Function.comp_apply] using hsg (j w)

lemma small_out {F : X → Y} {H : D ≃ₜ W} (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H)
    {p : D} (hp : ‖p‖ ≤ 1) : ‖(H p).1‖ ≤ 2 := by
  have h := hc p (by linarith)
  have hb := norm_sub_norm_le (H p).1 (F p.1)
  rw [hn] at hb
  linarith [(norm_prod_le_iff.mp hp).1]

lemma zero_in {F : X → Y} {H : D ≃ₜ W} (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H)
    {p : D} (hy : (H p).1 = 0) (hz : p.2 = 0) (hx : ‖p.1‖ ≤ 3) : ‖p‖ < 1 := by
  have h := hc p (by rw [Prod.norm_def,hz,norm_zero]; exact max_le (by linarith) (by norm_num))
  rw [hy,zero_sub,norm_neg,hn] at h
  rw [Prod.norm_def,hz,norm_zero]
  exact max_lt (by linarith) zero_lt_one

lemma line_zero {p : D} {v : Line.V}
    (hne : v ≠ 0) (hg : Line.good (leftWeight ‖p.1‖) (rightWeight ‖p.1‖) p.2 v)
    (hb : v.2 = 0) : p.2 = 0 ∧ ‖p.1‖ ≤ 3 := by
  have ha : v.1 ≠ 0 := fun h => hne (Prod.ext h hb)
  have h₁ := hg.1
  rw [hb,mul_zero] at h₁
  have h₂ : rightWeight ‖p.1‖ = 0 := Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp hg.2).resolve_right ha)
  exact ⟨(mul_eq_zero.mp h₁.symm).resolve_right ha,
    sub_nonpos.mp (le_trans (le_max_right _ _) h₂.le)⟩

lemma at_zero {F : X → Y} {H : D ≃ₜ W} (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H)
    {R : ℝ} (hR : 2 < R) (v : W → Line.V)
    (hv : ∀ w : W, let q := H.symm (cut R w)
                   v w ≠ 0 ∧ Line.good (leftWeight ‖q.1‖) (rightWeight ‖q.1‖) q.2 (v w))
    {z : Z} (hz : ‖z‖ ≤ R) (hb : (v (0,z)).2 = 0) : ‖H.symm (0,z)‖ < 1 := by
  have he : cut R (0,z) = (0,z) :=
    Prod.ext (clip_eq (by norm_num) (by simp)) (clip_eq (by linarith) hz)
  have hh := hv (0,z)
  rw [he] at hh
  obtain ⟨ht,hx⟩ := line_zero hh.1 hh.2 hb
  exact zero_in hn hc (by simp) ht hx

/-- Separating the inner zeros from the exterior ones. The second component
    becomes a unit multiple of the normal coordinate on the small disk, and
    is identically 1 on the far part of the zero slice. -/
theorem factor {F : X → Y} {H : D ≃ₜ W} (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H) :
    ∃ (R : ℝ) (a : D → ℂ) (b : W → ℂ), Continuous a ∧ Continuous b ∧
      (∀ p, ‖p‖ ≤ 1 → a p ≠ 0 ∧ b (H p) = p.2 * a p) ∧
      (∀ z : Z, b (0,z) = 0 → ‖H.symm (0,z)‖ < 1) ∧
      (∀ z : Z, R ≤ ‖z‖ → b (0,z) = 1) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : D) 1).exists_bound_of_continuousOn
    H.continuous.snd.continuousOn
  let R := max 3 (M+1)
  have hR : 2 < R := lt_max_of_lt_left (by norm_num)
  have hr : 0 < R := by linarith
  have bound (p : D) (hp : ‖p‖ ≤ 1) : ‖(H p).2‖ < R :=
    lt_max_of_lt_right (lt_of_le_of_lt (hM p (mem_closedBall_zero_iff.mpr hp)) (by linarith))
  obtain ⟨v,hv,hg⟩ := transport hn hc R hR
  have nz (z : Z) (h : ‖z‖ = R) : (v (0,z)).2 ≠ 0 := by
    intro hz
    have ha := at_zero hn hc hR v hg h.le hz
    have hb := bound (H.symm (0,z)) ha.le
    simp [h] at hb
  obtain ⟨B,hB,hBne,hBext⟩ := Exterior.fill R hr (fun z => (v (0,z)).2) (by fun_prop) nz
  let a : D → ℂ := fun p => (v (H p)).1 / B (H p).2
  let b : W → ℂ := fun w => (v (w.1,clip R w.2)).2 / B (clip R w.2)
  have hclip : Continuous (clip (E:=Z) R) := clip_cont hr
  have far (z : Z) (hz : R ≤ ‖z‖) : b (0,z) = 1 := by
    change (v (0,clip R z)).2 / B (clip R z) = 1
    rw [← hBext _ (clip_norm hr hz),div_self (hBne _)]
  refine ⟨R,a,b,(hv.fst.comp H.continuous).div (hB.comp H.continuous.snd) (fun _ => hBne _),
    ?_,?_,?_,far⟩
  · unfold b
    exact (hv.snd.comp (continuous_fst.prodMk (hclip.comp continuous_snd))).div
      (hB.comp (hclip.comp continuous_snd)) (fun _ => hBne _)
  · intro p hp
    have hy := small_out hn hc hp
    have hz := (bound p hp).le
    have he : cut R (H p) = H p :=
      Prod.ext (clip_eq (by norm_num) hy) (clip_eq hr hz)
    have hvp := hg (H p)
    rw [he,Homeomorph.symm_apply_apply] at hvp
    have h₁ := hvp.2.1
    rw [left_one _ (norm_prod_le_iff.mp hp).1, Complex.ofReal_one,one_mul] at h₁
    have h₂ : (v (H p)).1 ≠ 0 := by
      intro h
      exact hvp.1 (Prod.ext h (by rw [h₁,h,mul_zero]; rfl))
    refine ⟨div_ne_zero h₂ (hBne _),?_⟩
    unfold b a
    rw [clip_eq hr hz,Prod.mk.eta,h₁,mul_div_assoc]
  · intro z h
    rcases le_total R ‖z‖ with hz|hz
    · exact (one_ne_zero ((far z hz).symm.trans h)).elim
    · change (v (0,clip R z)).2 / B (clip R z) = 0 at h
      rw [clip_eq hr hz] at h
      apply at_zero hn hc hR v hg hz
      exact (div_eq_zero_iff.mp h).resolve_right (hBne _)

end Separation
end Width53

end

-- Escape
noncomputable section
open Set Metric Topology
open scoped unitInterval ComplexConjugate
namespace Width53

abbrev Out := Y × ℂ
abbrev Punct (E : Type) [Zero E] := {v : E // v ≠ 0}

/-- Homotopies in the complement of the origin, with endpoints written as
    functions to the vector space, to keep the algebra of the coordinates visible. -/
def Moves {A E : Type} [TopologicalSpace A] [TopologicalSpace E] [Zero E]
    (a b : A → E) : Prop :=
  ∃ f g : C(A,Punct E), (∀ x, (f x).val = a x) ∧ (∀ x, (g x).val = b x) ∧
    f.Homotopic g

namespace Moves
variable {A E : Type} [TopologicalSpace A] [TopologicalSpace E] [Zero E]
    {a b c : A → E}

lemma trans (h : Moves a b) (h' : Moves b c) : Moves a c := by
  obtain ⟨f,g,hf,hg,hfg⟩ := h
  obtain ⟨u,v,hu,hv,huv⟩ := h'
  have e : g = u := ContinuousMap.ext fun x => Subtype.ext ((hg x).trans (hu x).symm)
  subst u
  exact ⟨f,v,hf,hv,hfg.trans huv⟩

lemma of_path (H : I × A → E) (hH : Continuous H)
    (h0 : ∀ x, H (0,x) = a x) (h1 : ∀ x, H (1,x) = b x)
    (hne : ∀ s x, H (s,x) ≠ 0) : Moves a b := by
  let F : C(I × A,Punct E) := ⟨fun p => ⟨H p,hne p.1 p.2⟩,hH.subtype_mk _⟩
  let f (t : I) : C(A,Punct E) := ⟨fun x => F (t,x),by fun_prop⟩
  exact ⟨f 0, f 1, h0, h1, ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩⟩

lemma linear {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a b : A → U} (ha : Continuous a) (hb : Continuous b)
    (hne : ∀ s : I, ∀ x, a x + (s:ℝ) • (b x - a x) ≠ 0) : Moves a b := by
  exact of_path (fun p => a p.2 + (p.1 : ℝ) • (b p.2 - a p.2))
    (by fun_prop) (by simp) (by simp) hne

end Moves

def conePair (F : X → Y) (p : D) : Out := (F p.1,p.2)

def Essential (F : X → Y) : Prop :=
  ¬ ∃ c : Out, Moves (fun p : Punct D => conePair F p.val) (fun _ => c)

namespace Escape
abbrev S := sphere (0 : D) 1

lemma nn {F : X → Y} (hn : ∀ x, ‖F x‖ = ‖x‖) (p : D) (hp : p ≠ 0) :
    conePair F p ≠ 0 := by
  intro h
  have he : F p.1 = 0 := congrArg Prod.fst h
  have he' := hn p.1
  rw [he,norm_zero] at he'
  exact hp (Prod.ext (norm_eq_zero.mp he'.symm) (show p.2 = 0 from congrArg Prod.snd h))

lemma from_cone {A : Type} [TopologicalSpace A] {u : A → D} (hu : Continuous u)
    (hs : ∀ x, ‖u x‖ = 1)
    {F : X → Y} {H : D ≃ₜ W} (hf : Continuous F) (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H)
    {a : D → ℂ} {b : W → ℂ} (ha : Continuous a)
    (hi : ∀ p, ‖p‖ ≤ 1 → a p ≠ 0 ∧ b (H p) = p.2 * a p) :
    Moves (fun x => conePair F (u x)) (fun x => ((H (u x)).1, b (H (u x)) / a 0)) := by
  have ha0 := (hi 0 (by simp)).1
  let G : I × A → Out := fun p =>
    (F (u p.2).1 + (p.1 : ℝ) • ((H (u p.2)).1 - F (u p.2).1),
      (u p.2).2 * (a ((p.1 : ℝ) • u p.2) / a 0))
  refine Moves.of_path G (by unfold G; fun_prop) ?_ ?_ ?_
  · intro x
    simp [G,conePair,ha0]
  · intro x
    simp [G,(hi (u x) (hs x).le).2,mul_div_assoc]
  · intro t x he
    have hp : ‖(t:ℝ) • u x‖ ≤ 1 := by
      rw [norm_smul,hs,mul_one,Real.norm_eq_abs,abs_of_nonneg t.property.1]
      exact t.property.2
    have hz : (u x).2 = 0 := (mul_eq_zero.mp
      (show (u x).2 * (a ((t:ℝ) • u x) / a 0) = 0 from congrArg Prod.snd he)).resolve_right
        (div_ne_zero (hi _ hp).1 ha0)
    have hn1 := hs x
    rw [Prod.norm_def,hz,norm_zero,max_eq_left (norm_nonneg _)] at hn1
    have h₁ : F (u x).1 + (t:ℝ) • ((H (u x)).1 - F (u x).1) = 0 := congrArg Prod.fst he
    have heq := congrArg norm (eq_neg_of_add_eq_zero_left h₁)
    rw [hn,hn1,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1] at heq
    have hh := hc (u x) (by rw [hs]; norm_num)
    nlinarith [t.property.1,t.property.2,norm_nonneg ((H (u x)).1 - F (u x).1)]

lemma outside {a : D → ℂ} {b : W → ℂ} {H : D ≃ₜ W} (ha0 : a 0 ≠ 0)
    (hi : ∀ z : Z, b (0,z) = 0 → ‖H.symm (0,z)‖ < 1)
    (p : D) (hp : 1 ≤ ‖p‖) : ((H p).1, b (H p) / a 0) ≠ (0 : Out) := by
  intro h
  have hy : (H p).1 = 0 := congrArg Prod.fst h
  have hb : b (H p) = 0 := (div_eq_zero_iff.mp
    (show b (H p) / a 0 = 0 from congrArg Prod.snd h)).resolve_right ha0
  have he : (0,(H p).2) = H p := Prod.ext hy.symm rfl
  have hh := hi (H p).2 (he.symm ▸ hb)
  rw [he,Homeomorph.symm_apply_apply] at hh
  exact not_lt.mpr hp hh

lemma outwards {A : Type} [TopologicalSpace A] {u : A → D} (hu : Continuous u)
    (hs : ∀ x, ‖u x‖ = 1) {a : D → ℂ} {b : W → ℂ} {H : D ≃ₜ W}
    (ha0 : a 0 ≠ 0) (hb : Continuous b) (hi : ∀ z : Z, b (0,z) = 0 → ‖H.symm (0,z)‖ < 1)
    (R : ℝ) (hfar : ∀ z : Z, R ≤ ‖z‖ → b (0,z) = 1) :
    Moves (fun x => ((H (u x)).1, b (H (u x)) / a 0))
      (fun _ => ((0 : Y), (1 : ℂ) / a 0)) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : W) R).exists_bound_of_continuousOn
    H.symm.continuous.continuousOn
  let T : ℝ := max 0 M
  have ht : 0 ≤ T := le_max_left _ _
  let p : I × A → D := fun q => (1 + (q.1 : ℝ)*T) • u q.2
  have hp : Continuous p := by unfold p; fun_prop
  have hp' (t : I) (x : A) : ‖p (t,x)‖ = 1 + (t:ℝ)*T := by
    dsimp [p]
    rw [norm_smul,hs,mul_one,Real.norm_eq_abs,abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg t.property.1 ht))]
  let w : A → W := fun x => H (p (1,x))
  have hw : Continuous w := by unfold w; fun_prop
  have hw' (x : A) (h : (w x).1 = 0) : b (w x) = 1 := by
    have hbound : R ≤ ‖w x‖ := by
      by_contra! hh
      have hM' := hM (w x) (mem_closedBall_zero_iff.mpr hh.le)
      simp only [w, Homeomorph.symm_apply_apply,hp',show ((1:I):ℝ)=1 from rfl,one_mul] at hM'
      linarith [show M ≤ T from le_max_right _ _]
    have he : w x = (0,(w x).2) := Prod.ext h rfl
    rw [Prod.norm_def,h,norm_zero,max_eq_right (norm_nonneg _)] at hbound
    exact (congrArg b he).trans (hfar _ hbound)
  have move1 : Moves (fun x => ((H (u x)).1, b (H (u x)) / a 0))
      (fun x => ((w x).1,b (w x) / a 0)) := by
    refine Moves.of_path (fun q => ((H (p q)).1,b (H (p q)) / a 0))
      (by fun_prop (disch := exact ha0)) (by simp [p]) (fun _ => rfl) ?_
    intro t x
    apply outside ha0 hi
    rw [hp']
    exact le_add_of_nonneg_right (mul_nonneg t.property.1 ht)
  have move2 : Moves (fun x => ((w x).1,b (w x) / a 0)) (fun x => ((w x).1, (1:ℂ)/a 0)) := by
    refine Moves.linear (by fun_prop (disch := exact ha0)) (by fun_prop (disch := exact ha0)) ?_
    intro s x e
    have he := congrArg Prod.fst e
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, sub_self, smul_zero, add_zero,
      Prod.fst_zero] at he
    have he' := congrArg Prod.snd e
    simp [hw' x he,ha0] at he'
  refine (move1.trans move2).trans (Moves.linear (by fun_prop (disch := exact ha0))
    continuous_const ?_)
  intro s x h
  have hh := congrArg Prod.snd h
  simp [ha0] at hh

/-- Radial change of scale in the punctured source. -/
lemma radial {F : X → Y} (hf : Continuous F) (hn : ∀ x, ‖F x‖ = ‖x‖) :
    ∃ u : Punct D → D, Continuous u ∧ (∀ x, ‖u x‖ = 1) ∧
      Moves (fun x : Punct D => conePair F x.val) (fun x => conePair F (u x)) := by
  have hnz (x : Punct D) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  let u : Punct D → D := fun x => ‖x.val‖⁻¹ • x.val
  have hi : Continuous (fun x : Punct D => ‖x.val‖⁻¹) := continuous_subtypeVal.norm.inv₀ hnz
  refine ⟨u,hi.smul continuous_subtypeVal,?_,?_⟩
  · intro x; simp [u,norm_smul,hnz x]
  · let r : I × Punct D → ℝ := fun p => (1 - (p.1:ℝ)) + (p.1:ℝ) * ‖p.2.val‖⁻¹
    have hr : Continuous r := (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).add
      ((continuous_subtypeVal.comp continuous_fst).mul (hi.comp continuous_snd))
    refine Moves.of_path (fun p => conePair F (r p • p.2.val)) (by unfold conePair; fun_prop)
      (by simp [r]) (by simp [r,u]) ?_
    intro t x
    apply nn hn
    have hpos : 0 < r (t,x) := by
      unfold r
      dsimp
      rcases lt_or_eq_of_le t.property.2 with h|h
      · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h)
          (mul_nonneg t.property.1 (inv_nonneg.mpr (norm_nonneg _)))
      · rw [h,sub_self,zero_add,one_mul]
        exact inv_pos.mpr (norm_pos_iff.mpr x.property)
    exact smul_ne_zero hpos.ne' x.property

theorem obstruction {F : X → Y} (hf : Continuous F) (hn : ∀ x, ‖F x‖ = ‖x‖)
    (he : Essential F) (H : D ≃ₜ W) : ¬ Close F H := by
  intro hc
  obtain ⟨R,a,b,ha,hb,hi,hz,ho⟩ := Separation.factor hn hc
  obtain ⟨u,hu,hs,hr⟩ := radial hf hn
  exact he ⟨_,(hr.trans (from_cone hu hs hf hn hc ha hi)).trans
    (outwards hu hs (hi 0 (by simp)).1 hb hz R ho)⟩

end Escape
end Width53

end

-- Network
/- The declarations down to “universal” are the original problem definitions.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/g-relu-minimal-width-5-3.lean
Original formalization: @thatoneguy006. -/
namespace OMA.S_g_relu_minimal_width_5_3

abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def layer {n m : ℕ} (A : Fin m → Fin n → ℝ) (b : Vec m)
    (x : Vec n) : Vec m := fun j => b j + ∑ i, A j i * x i

/-- The last affine layer has no activation. Width counts only hidden layers. -/
inductive Net (w : ℕ) : {n m : ℕ} → (Vec n → Vec m) → Prop
  | last {n m : ℕ} (A : Fin m → Fin n → ℝ) (b : Vec m) : Net w (layer A b)
  | hidden {n k m : ℕ} (A : Fin k → Fin n → ℝ) (b : Vec k)
      (tail : Vec k → Vec m) : k ≤ w → Net w tail →
      Net w (fun x => tail fun j => max 0 (layer A b x j))

def universal (w : ℕ) : Prop :=
  ∀ f : Vec 5 → Vec 3, Continuous f → ∀ K : Set (Vec 5), IsCompact K →
    ∀ ε : ℝ, 0 < ε → ∃ g : Vec 5 → Vec 3, Net w g ∧
      ∀ x ∈ K, ∀ i : Fin 3, |g x i - f x i| < ε

end OMA.S_g_relu_minimal_width_5_3

noncomputable section
open Set Metric Topology
open scoped unitInterval ComplexConjugate
namespace Width53

open OMA.S_g_relu_minimal_width_5_3
namespace Lift

abbrev V := Vec 7
def crop {n : ℕ} (hn : n ≤ 7) (x : V) : Vec n := fun i => x (Fin.castLE hn i)

def leak (s x : ℝ) : ℝ := max 0 x + s*x

lemma leaky (s : ℝ) (hs : 0 < s) : ∃ h : V ≃ₜ V, ∀ x i, h x i = leak s (x i) := by
  have hi : StrictMono (leak s) := fun _ _ h =>
    add_lt_add_of_le_of_lt (max_le_max le_rfl h.le) (mul_lt_mul_of_pos_left h hs)
  have ho : Function.Surjective (leak s) := by
    intro y
    rcases le_total y 0 with hy|hy
    · refine ⟨y / s,?_⟩
      rw [leak,max_eq_left (div_nonpos_of_nonpos_of_nonneg hy hs.le),zero_add,mul_div_cancel₀ _ hs.ne']
    · refine ⟨y / (1+s),?_⟩
      rw [leak,max_eq_right (div_nonneg hy (by positivity))]
      field_simp
  let e := (hi.orderIsoOfSurjective _ ho).toHomeomorph
  exact ⟨Homeomorph.piCongrRight (fun _ : Fin 7 => e),fun _ _ => rfl⟩

/-- One continuous deformation, with only finitely many bad positive parameters. -/
def Deforms {n k : ℕ} (hn : n ≤ 7) (hk : k ≤ 7) (f : Vec n → Vec k) : Prop :=
  ∃ (U : ℝ → V → V) (B : Set ℝ), Continuous (fun p : ℝ × V => U p.1 p.2) ∧
    (∀ x, crop hk (U 0 x) = f (crop hn x)) ∧ B.Finite ∧
    ∀ s, 0 < s → s ∉ B → ∃ h : V ≃ₜ V, ∀ x, h x = U s x

lemma Deforms.comp {n k m : ℕ} {hn : n ≤ 7} {hk : k ≤ 7} {hm : m ≤ 7}
    {f : Vec n → Vec k} {g : Vec k → Vec m} (hf : Deforms hn hk f) (hg : Deforms hk hm g) :
    Deforms hn hm (fun x => g (f x)) := by
  obtain ⟨U,B,hU,hU0,hB,hu⟩ := hf
  obtain ⟨T,C,hT,hT0,hC,ht⟩ := hg
  refine ⟨fun s x => T s (U s x),B ∪ C,hT.comp (continuous_fst.prodMk hU),?_,hB.union hC,?_⟩
  · intro x; rw [hT0,hU0]
  · intro s hs h
    obtain ⟨u,he⟩ := hu s hs (fun hb => h (Or.inl hb))
    obtain ⟨t,he'⟩ := ht s hs (fun hc => h (Or.inr hc))
    exact ⟨u.trans t, fun x => by rw [Homeomorph.trans_apply,he,he']⟩

/-- Spectral perturbation of the zero-padded affine layer. -/
lemma affine {n k : ℕ} (hn : n ≤ 7) (hk : k ≤ 7)
    (A : Fin k → Fin n → ℝ) (b : Vec k) : Deforms hn hk (layer A b) := by
  let T : V →ₗ[ℝ] V :=
    { toFun := fun x j => if h : j.val < k then ∑ i, A ⟨j.val,h⟩ i * crop hn x i else 0
      map_add' := by
        intro x y; funext j; by_cases hj : j.val < k <;> simp [crop,hj,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x; funext j; by_cases hj : j.val < k <;> simp [crop,hj,Finset.mul_sum,mul_left_comm] }
  let c : V := fun j => if h : j.val < k then b ⟨j.val,h⟩ else 0
  have ht := T.continuous_of_finiteDimensional
  refine ⟨fun s x => c + (T x - s • x), {s | Module.End.HasEigenvalue T s},
    (by fun_prop),?_,Module.End.finite_hasEigenvalue T,?_⟩
  · intro x; funext i; simp [crop,layer,T,c,Fin.castLE]
  · intro s _ hs
    let L := T - s • LinearMap.id
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra he
      exact hs (Module.End.hasEigenvalue_of_hasEigenvector (x := x)
        ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hx),he⟩)
    let e := (LinearEquiv.ofBijective L
      ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
    exact ⟨e.toHomeomorph.trans (Homeomorph.addLeft c),fun _ => rfl⟩

lemma act {k : ℕ} (hk : k ≤ 7) : Deforms hk hk (fun x j => max 0 (x j)) := by
  refine ⟨fun s x j => leak s (x j),∅,(by unfold leak; fun_prop),?_,finite_empty,?_⟩
  · intro x; funext i; simp [crop,leak]
  · intro s hs _
    obtain ⟨e,he⟩ := leaky s hs
    exact ⟨e,fun x => funext (he x)⟩

lemma deform_net {n m : ℕ} {f : Vec n → Vec m} (hf : Net 7 f) (hn : n ≤ 7) (hm : m ≤ 7) :
    Deforms hn hm f := by
  induction hf with
  | last A b => exact affine hn hm A b
  | hidden A b tail hk _ ih =>
    exact ((affine hn hk A b).comp (act hk)).comp (ih hk hm)

def splitV (n m : ℕ) : Vec (n+m) ≃ₜ Vec n × Vec m :=
  (Homeomorph.piCongrLeft (Y := fun _ : Fin (n+m) => ℝ) finSumFinEquiv).symm.trans
    Homeomorph.sumArrowHomeomorphProdArrow

def oneReal : Vec 1 ≃ₜ ℝ :=
  { toFun := fun f => f 0
    invFun := fun r _ => r
    left_inv := fun f => funext fun i => by rw [Subsingleton.elim i 0]
    right_inv := fun _ => rfl
    continuous_toFun := continuous_apply _
    continuous_invFun := by fun_prop }

def intoD : V ≃ₜ D := (splitV 5 2).trans <| (Homeomorph.refl X).prodCongr
    ((Homeomorph.piFinTwo (fun _ => ℝ)).trans Complex.equivRealProdCLM.toHomeomorph.symm)

def intoW : V ≃ₜ W := (splitV 3 4).trans <| (Homeomorph.refl Y).prodCongr
    ((splitV 1 3).trans (oneReal.prodCongr (Homeomorph.refl Y)))

lemma cropD (x : V) : crop (by decide : 5 ≤ 7) x = (intoD x).1 := rfl
lemma cropW (x : V) : crop (by decide : 3 ≤ 7) x = (intoW x).1 := rfl

/-- Compactness permits one value of the perturbation parameter for the entire
    thick disk. All layers use this same parameter. -/
lemma thicken {F : X → Y} (hF : Continuous F) {g : X → Y} (hg : Net 7 g)
    (hfit : ∀ x : X, ‖x‖ ≤ 4 → ‖g x - F x‖ < 1/2) :
    ∃ H : D ≃ₜ W, Close F H := by
  obtain ⟨U,B,hU,hzero,hfin,hgood⟩ := deform_net hg (by decide) (by decide)
  let J : ℝ × D → Y := fun p => (intoW (U p.1 (intoD.symm p.2))).1
  have hJ : Continuous J :=
    (intoW.continuous.comp (hU.comp
      (continuous_fst.prodMk (intoD.symm.continuous.comp continuous_snd)))).fst
  have h0 (x : D) : J (0,x) = g x.1 := by
    change (intoW (U 0 (intoD.symm x))).1 = _
    rw [← cropW,hzero,cropD,Homeomorph.apply_symm_apply]
  let S : Set (ℝ × D) := {p | ‖J p - F p.2.1‖ < 1/2}
  have hS : IsOpen S :=
    isOpen_lt (hJ.sub (hF.comp continuous_snd.fst)).norm continuous_const
  have hin : ({0} : Set ℝ) ×ˢ closedBall (0 : D) 4 ⊆ S := by
    rintro ⟨s,x⟩ ⟨(hs : s = 0),hx⟩
    subst s
    change ‖J (0,x) - F x.1‖ < 1/2
    rw [h0]
    exact hfit _ (norm_prod_le_iff.mp (mem_closedBall_zero_iff.mp hx)).1
  obtain ⟨u,v,hu,_,h0u,hv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) hS hin
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hu _ (h0u (mem_singleton _))
  obtain ⟨s,⟨hs,hs'⟩,hsB⟩ := (Set.Ioo_infinite hδ).exists_notMem_finite hfin
  obtain ⟨e,he⟩ := hgood s hs hsB
  have hsu : s ∈ u := hsub (by simpa [mem_ball,abs_of_pos hs] using hs')
  refine ⟨(intoD.symm.trans e).trans intoW, ?_⟩
  intro p hp
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,he]
  exact huv (a := (s,p)) ⟨hsu,hv (mem_closedBall_zero_iff.mpr hp)⟩

end Lift

def SphereInput : Prop := ∃ F : X → Y, Continuous F ∧ (∀ x, ‖F x‖ = ‖x‖) ∧ Essential F

theorem gap {F : X → Y} (hf : Continuous F) (hn : ∀ x, ‖F x‖ = ‖x‖)
    (he : Essential F) {g : X → Y} (hg : Net 7 g) :
    ∃ x : X, ‖x‖ ≤ 4 ∧ 1/2 ≤ ‖g x - F x‖ := by
  by_contra! h
  obtain ⟨H,hH⟩ := Lift.thicken hf hg h
  exact Escape.obstruction hf hn he H hH

theorem reduction (ht : SphereInput) : ¬ universal 7 := by
  obtain ⟨F,hf,hn,he⟩ := ht
  intro hu
  obtain ⟨g,hg,hfit⟩ := hu F hf (closedBall 0 4) (isCompact_closedBall _ _)
    (1/2) (by norm_num)
  obtain ⟨x,hx,hge⟩ := gap hf hn he hg
  apply not_lt_of_ge hge
  apply (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/2)).mpr
  intro i
  exact hfit x (mem_closedBall_zero_iff.mpr hx) i

end Width53

end

-- Coordinates
noncomputable section
open Set Metric Topology
open scoped unitInterval ComplexConjugate
namespace Width53

open TauCeti
open scoped Topology.Homotopy
namespace Bridge
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
abbrev S (n : ℕ) := sphere (0 : E n) 1
abbrev V (n : ℕ) := Fin (n+1) → ℝ

open NormedSpace

def basis (n : ℕ) : E n ≃L[ℝ] V n := EuclideanSpace.equiv (Fin (n+1)) ℝ

def embed {n : ℕ} (x : S n) : V n := normalize (basis n x.val)

lemma basis_ne {n : ℕ} (x : S n) : basis n x.val ≠ 0 :=
  (map_ne_zero_iff _ (basis n).injective).mpr (ne_of_mem_sphere x.property one_ne_zero)

@[simp] lemma norm_embed {n : ℕ} (x : S n) : ‖embed x‖ = 1 := norm_normalize (basis_ne x)

@[fun_prop] lemma cont_embed {n : ℕ} : Continuous (embed (n:=n)) := by
  have h : Continuous (fun x : S n => basis n x.val) := by fun_prop
  exact (h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (basis_ne x))).smul h

def direction (n : ℕ) (x : V n) : S n := by
  classical
  exact if h : x = 0 then sphereNorthPole n else
    ⟨normalize ((basis n).symm x), by
      rw [mem_sphere,dist_zero_right]
      exact norm_normalize ((map_ne_zero_iff _ (basis n).symm.injective).mpr h)⟩

lemma direction_val (n : ℕ) (x : V n) (h : x ≠ 0) :
    (direction n x).val = normalize ((basis n).symm x) := by
  simp [direction, h]

lemma cont_direction (n : ℕ) {x : V n} (hx : x ≠ 0) : ContinuousAt (direction n) x := by
  have hn := (map_ne_zero_iff _ (basis n).symm.injective).mpr hx
  have hh := (basis n).symm.continuous.continuousAt (x := x)
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have hc : ContinuousAt (fun y => normalize ((basis n).symm y)) x :=
    (hh.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul hh
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne hx] with y hy
  exact direction_val n y hy

@[simp] lemma direction_embed {n : ℕ} (x : S n) : direction n (embed x) = x := by
  have h : embed x ≠ 0 := norm_ne_zero_iff.mp ((norm_embed x).trans_ne one_ne_zero)
  apply Subtype.ext
  rw [direction_val _ _ h]
  change normalize ((basis n).symm (‖basis n x.val‖⁻¹ • basis n x.val)) = _
  rw [map_smul,ContinuousLinearEquiv.symm_apply_apply,
    normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (basis_ne x)))]
  change ‖x.val‖⁻¹ • x.val = x.val
  rw [norm_eq_of_mem_sphere,inv_one,one_smul]

def cone (f : C(S 4,S 2)) (x : X) : Y := ‖x‖ • embed (f (direction 4 x))

@[simp] lemma norm_cone (f : C(S 4,S 2)) (x : X) : ‖cone f x‖ = ‖x‖ := by
  simp [cone,norm_smul]

lemma cone_cont (f : C(S 4,S 2)) : Continuous (cone f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro y hy
    have hz : cone f 0 = 0 := by simp [cone]
    simpa only [hz,dist_zero_right,norm_cone] using hy
  · have hd := cont_direction 4 hx
    exact continuousAt_id.norm.smul
      (cont_embed.continuousAt.comp (f.continuous.continuousAt.comp hd))

@[simp] lemma cone_embed (f : C(S 4,S 2)) (x : S 4) : cone f (embed x) = embed (f x) := by
  simp [cone]

/-- Read a centered suspension coordinate. Outside the interval the suspension
    lands at its base point. -/
def readI (r t : ℝ) : I := projIcc 0 1 zero_le_one ((t/r+1)/2)

lemma readI_end {r t : ℝ} (hr : 0 < r) (ht : r ≤ |t|) :
    readI r t = 0 ∨ readI r t = 1 := by
  rw [le_abs] at ht
  rcases ht with h|h
  · right
    have he : 1 ≤ t/r := (one_le_div hr).mpr h
    exact projIcc_of_right_le zero_le_one (by linarith : (1:ℝ) ≤ (t/r+1)/2)
  · left
    have he : t/r ≤ -1 := (div_le_iff₀ hr).mpr (by linarith)
    exact projIcc_of_le_left zero_le_one (by linarith : (t/r+1)/2 ≤ 0)

def code (t : I) := 2*(t:ℝ)-1
@[simp] lemma readI_code (t : I) : readI 1 (code t) = t := by
  unfold readI code
  rw [show (2*(t:ℝ)-1)/1 = 2*(t:ℝ)-1 by ring,sub_add_cancel,mul_div_cancel_left₀ _ (by norm_num)]
  exact projIcc_of_mem _ t.property

def suspend2 (x : S 2) (s t : I) : S 4 :=
  sphereSuspensionMap 3 (sphereSuspensionMap 2 (x,s),t)

lemma north2 (s t : I) : suspend2 (sphereNorthPole 2) s t = sphereNorthPole 4 := by
  simp only [suspend2,sphereSuspensionMap_sphereNorthPole]

def mag (z : ℂ) : ℝ := max |z.re| |z.im|
@[fun_prop] lemma mag_cont : Continuous mag := by unfold mag; fun_prop
@[simp] lemma mag_zero : mag 0 = 0 := by simp [mag]
lemma mag_pos (z : ℂ) (h : z ≠ 0) : 0 < mag z := by
  by_contra! hh
  obtain ⟨ha,hb⟩ := max_le_iff.mp hh
  exact h (Complex.ext (abs_nonpos_iff.mp ha) (abs_nonpos_iff.mp hb))

def decode (p : Out) : S 4 :=
  suspend2 (direction 2 p.1) (readI ‖p.1‖ p.2.re) (readI ‖p.1‖ p.2.im)

lemma decode_north {y : Y} (h : direction 2 y = sphereNorthPole 2) (t : ℂ) :
    decode (y,t) = sphereNorthPole 4 := by
  simp only [decode,h,north2]

lemma decode_edge {p : Out} (h : ‖p.1‖ ≤ mag p.2) : decode p = sphereNorthPole 4 := by
  by_cases hz : p.1 = 0
  · simp only [decode,hz,show direction 2 0 = sphereNorthPole 2 from by simp [direction],north2]
  have hn := norm_pos_iff.mpr hz
  unfold mag at h
  unfold decode suspend2
  rcases le_max_iff.mp h with h|h
  · rcases readI_end hn h with e|e <;> rw [e] <;> simp
  · rcases readI_end hn h with e|e <;> rw [e] <;> simp

lemma decode_cont {p : Out} (h : p ≠ 0) : ContinuousAt decode p := by
  by_cases hz : p.1 = 0
  · have ht : p.2 ≠ 0 := fun e => h (Prod.ext hz e)
    have hh : ‖p.1‖ < mag p.2 := by rw [hz,norm_zero]; exact mag_pos _ ht
    apply (continuousAt_const (y := sphereNorthPole 4)).congr_of_eventuallyEq
    filter_upwards [continuous_fst.norm.continuousAt.eventually_lt
      (mag_cont.comp continuous_snd).continuousAt hh] with x hx
    exact decode_edge (le_of_lt hx)
  · have h1 := (cont_direction 2 hz).comp (continuous_fst.continuousAt (x := p))
    have h2 {g : Out → ℝ} (hg : Continuous g) :
        ContinuousAt (fun q => readI ‖q.1‖ (g q)) p := by
      unfold readI
      apply continuous_projIcc.continuousAt.comp
      exact (((hg.continuousAt.div continuous_fst.norm.continuousAt
        (norm_ne_zero_iff.mpr hz)).add continuousAt_const).div_const 2)
    exact (sphereSuspensionMap 3).continuous.continuousAt.comp
      (((sphereSuspensionMap 2).continuous.continuousAt.comp
        (h1.prodMk (h2 (Complex.continuous_re.comp continuous_snd)))).prodMk
          (h2 (Complex.continuous_im.comp continuous_snd)))

def readMap : C(Punct Out,S 4) := ⟨fun p => decode p.val,
  continuous_iff_continuousAt.mpr fun p => (decode_cont p.property).comp continuous_subtypeVal.continuousAt⟩

end Bridge
end Width53

end

-- Suspended
noncomputable section
open Set Metric Topology TauCeti
open scoped unitInterval Topology.Homotopy
namespace Width53.Bridge

abbrev Loop (m n : ℕ) := Ω^ (Fin m) (S n) (sphereNorthPole n)
abbrev Box (n : ℕ) := Fin n → I

def liftLoop {n m : ℕ} [NeZero n] (q : Loop m n) : Loop (m+1) (n+1) :=
  GenLoop.map (cubeSphereReducedSuspensionHomeomorph n).toContinuousMap
    (by rw [Homeomorph.coe_toContinuousMap,cubeSphereReducedSuspensionHomeomorph_basepoint])
    (GenLoop.suspension q)

lemma liftLoop_apply {n m : ℕ} [NeZero n] (q : Loop m n) (t : Box (m+1)) :
    liftLoop q t = sphereSuspensionMap n (q (Fin.init t),t (Fin.last m)) := by
  rw [liftLoop, GenLoop.map_apply,GenLoop.suspension_apply,Homeomorph.coe_toContinuousMap,
    cubeSphereReducedSuspensionHomeomorph_mk]

lemma liftLoop_class {n m : ℕ} [NeZero n] (q : Loop (m+1) n) :
    sphereSuspensionHom n m (⟦q⟧ : π_ (m+1) (S n) (sphereNorthPole n)) =
    (⟦liftLoop q⟧ : π_ (m+2) (S (n+1)) (sphereNorthPole (n+1))) :=
  sphereSuspensionHom_mk _ _ (liftLoop_apply q)

def core (u : Box 6) : Box 4 := Fin.init (Fin.init u)
def s (u : Box 6) : I := Fin.init u (Fin.last 4)
def t (u : Box 6) : I := u (Fin.last 5)

lemma two_apply (q : Loop 4 2) (u : Box 6) : liftLoop (liftLoop q) u =
    suspend2 (q (core u)) (s u) (t u) := by
  rw [liftLoop_apply, liftLoop_apply]
  rfl

lemma init_bdry {n : ℕ} {u : Box (n+1)} (h : u ∈ Cube.boundary (Fin (n+1))) :
    Fin.init u ∈ Cube.boundary (Fin n) ∨ u (Fin.last n) = 0 ∨ u (Fin.last n) = 1 :=
  Cube.snoc_mem_boundary_iff.mp (by rw [Fin.snoc_init_self]; exact h)

lemma boundary6 {u : Box 6} (hu : u ∈ Cube.boundary (Fin 6)) :
    core u ∈ Cube.boundary (Fin 4) ∨ (s u = 0 ∨ s u = 1) ∨ (t u = 0 ∨ t u = 1) := by
  rcases init_bdry (n:=5) hu with hu|hu
  · exact (init_bdry (n:=4) hu).imp_right Or.inl
  · exact Or.inr (Or.inr hu)

def base (u : Box 6) : X := embed (cubeToSphere 4 (core u))
def pole : X := embed (sphereNorthPole 4)
def extra (u : Box 6) : ℂ := ⟨code (s u), code (t u)⟩
@[simp] lemma norm_base (u : Box 6) : ‖base u‖ = 1 := norm_embed _
@[simp] lemma norm_pole : ‖pole‖ = 1 := norm_embed _
@[fun_prop] lemma base_cont : Continuous base := by
  have hc : Continuous core := continuous_id.finInit.finInit
  exact cont_embed.comp ((cubeToSphere 4).continuous.comp hc)
@[fun_prop] lemma extra_cont : Continuous extra := by
  have h₁ : Continuous s := (continuous_apply _).comp continuous_id.finInit
  have h₂ : Continuous t := continuous_apply _
  have h : Continuous fun u => (code (s u), code (t u)) := by unfold code; fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h

lemma code_bound (v : I) : |code v| ≤ 1 := by
  unfold code
  exact abs_le.mpr ⟨by linarith [v.property.1],by linarith [v.property.2]⟩

lemma code_end {v : I} (hv : v = 0 ∨ v = 1) : |code v| = 1 := by
  rcases hv with h|h <;> norm_num [code,h]

lemma mag_bound (u : Box 6) : mag (extra u) ≤ 1 := max_le (code_bound _) (code_bound _)
lemma mag_nonneg (u : Box 6) : 0 ≤ mag (extra u) := le_max_of_le_left (abs_nonneg _)

lemma at_boundary {u : Box 6} (hu : u ∈ Cube.boundary (Fin 6)) :
    base u = pole ∨ mag (extra u) = 1 := by
  rcases boundary6 hu with h|h|h
  · left
    unfold base pole
    rw [cubeToSphere_eq_sphereNorthPole_iff.mpr h]
  · exact Or.inr (le_antisymm (mag_bound u) (le_max_of_le_left (code_end h).ge))
  · exact Or.inr (le_antisymm (mag_bound u) (le_max_of_le_right (code_end h).ge))

def point (u : Box 6) : D := (base u,extra u)

lemma decode_point (q : Loop 4 2) (u : Box 6) :
    decode (conePair (cone (GenLoop.toSphere q)) (point u)) = liftLoop (liftLoop q) u := by
  simp only [conePair,point,base,extra,decode,cone_embed,GenLoop.toSphere_cubeToSphere,
    direction_embed,norm_embed, readI_code, two_apply]

def evaluated (q : Loop 4 2) (p : D) : S 4 :=
  decode (conePair (cone (GenLoop.toSphere q)) p)

lemma evaluated_pole (q : Loop 4 2) (z : ℂ) :
    evaluated q (pole,z) = sphereNorthPole 4 := by
  unfold evaluated conePair pole
  apply decode_north
  rw [cone_embed, direction_embed, GenLoop.toSphere_sphereNorthPole]

lemma eval_cont (q : Loop 4 2) {A : Type} [TopologicalSpace A] {p : A → D}
    (hp : Continuous p) (hne : ∀ x, p x ≠ 0) : Continuous (fun x => evaluated q (p x)) := by
  have h := ((cone_cont (GenLoop.toSphere q)).comp hp.fst).prodMk hp.snd
  exact continuous_iff_continuousAt.mpr fun x =>
    ContinuousAt.comp (f := fun x => conePair (cone (GenLoop.toSphere q)) (p x)) (x := x)
      (decode_cont (Escape.nn (norm_cone (GenLoop.toSphere q)) (p x) (hne x))) h.continuousAt

end Width53.Bridge

end

-- Boundary
noncomputable section
open Set Metric Topology TauCeti
open scoped unitInterval Topology.Homotopy
namespace Width53.Bridge

/- Two deformations replace the map of the six-cube into punctured seven-space
   by a map constant on the boundary. Throughout, the decoded map on the
   boundary is the north pole. -/

def blend (r : I) (u : Box 6) : X :=
  let w := (r:ℝ) * mag (extra u)
  (1-w) • base u + w • pole

@[fun_prop] lemma blend_cont : Continuous (fun p : I × Box 6 => blend p.1 p.2) := by
  unfold blend; fun_prop

@[simp] lemma blend_zero (u : Box 6) : blend 0 u = base u := by simp [blend]

lemma blend_norm (r : I) (u : Box 6) : ‖blend r u‖ ≤ 1 := by
  let w := (r:ℝ) * mag (extra u)
  have hw : 0 ≤ w := mul_nonneg r.property.1 (mag_nonneg _)
  have hl : w ≤ 1 := (mul_le_mul r.property.2 (mag_bound u) (mag_nonneg u) zero_le_one).trans_eq (one_mul _)
  refine (norm_add_le ((1-w) • base u) (w • pole)).trans ?_
  rw [norm_smul,norm_smul,norm_base,norm_pole,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hw,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

lemma blend_pole (r : I) (u : Box 6) (h : base u = pole) : blend r u = pole := by
  dsimp [blend]
  rw [h, ← add_smul,sub_add_cancel,one_smul]

lemma blend_boundary (u : Box 6) (hu : u ∈ Cube.boundary (Fin 6)) : blend 1 u = pole := by
  rcases at_boundary hu with h|h
  · exact blend_pole _ _ h
  · simp [blend,h]

def pathA (r : I) (u : Box 6) : D := (blend r u, extra u)
def pathB (r : I) (u : Box 6) : D :=
  (blend 1 u, ((1-(r:ℝ))+(r:ℝ)*‖blend 1 u - pole‖) • extra u)

lemma pathA_cont : Continuous (fun p : I × Box 6 => pathA p.1 p.2) :=
  blend_cont.prodMk (extra_cont.comp continuous_snd)

lemma pathB_cont : Continuous (fun p : I × Box 6 => pathB p.1 p.2) := by
  have hb : Continuous (fun p : I × Box 6 => blend 1 p.2) :=
    blend_cont.comp (continuous_const.prodMk continuous_snd)
  unfold pathB; fun_prop

lemma pathA_ne (r : I) (u : Box 6) : pathA r u ≠ 0 := by
  intro he
  have he₁ : blend r u = 0 := congrArg Prod.fst he
  have he₂ : extra u = 0 := congrArg Prod.snd he
  have h := congrArg norm he₁
  simp [blend,he₂] at h

lemma pathB_ne (r : I) (u : Box 6) : pathB r u ≠ 0 := by
  intro he
  have he₁ : blend 1 u = 0 := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  simp [pathB,he₁] at he₂
  exact pathA_ne 1 u (Prod.ext he₁ he₂)

lemma boundaryA (q : Loop 4 2) (r : I) (u : Box 6) (hu : u ∈ Cube.boundary (Fin 6)) :
    evaluated q (pathA r u) = sphereNorthPole 4 := by
  rcases at_boundary hu with h|h
  · rw [pathA,blend_pole _ _ h,evaluated_pole]
  · apply decode_edge
    change ‖cone (GenLoop.toSphere q) (blend r u)‖ ≤ mag (extra u)
    rw [norm_cone,h]
    exact blend_norm _ _

lemma boundaryB (q : Loop 4 2) (r : I) (u : Box 6) (hu : u ∈ Cube.boundary (Fin 6)) :
    evaluated q (pathB r u) = sphereNorthPole 4 := by
  rw [pathB,blend_boundary u hu,evaluated_pole]

lemma aux_cont (q : Loop 4 2) : Continuous (fun u => evaluated q (pathA 1 u)) := by
  exact eval_cont q (p := pathA 1) (blend_cont.comp (continuous_const.prodMk continuous_id) |>.prodMk extra_cont) (pathA_ne 1)

def auxLoop (q : Loop 4 2) : Loop 6 4 :=
  ⟨⟨fun u => evaluated q (pathA 1 u),
    aux_cont q⟩,boundaryA q 1⟩

def anchor : Punct D := ⟨(pole,0), by
  intro he
  have h := congrArg norm (show pole = 0 from congrArg Prod.fst he)
  simp at h⟩

/-- This is a genuine based loop already before applying the cone pair. -/
def sourceLoop : Ω^ (Fin 6) (Punct D) anchor :=
  ⟨⟨fun u => ⟨pathB 1 u,pathB_ne 1 u⟩,
    (pathB_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,by
      intro u hu
      apply Subtype.ext
      change pathB 1 u = (pole,0)
      simp [pathB,blend_boundary u hu]⟩

def test (q : Loop 4 2) : C(Punct D,S 4) :=
  ⟨fun p => evaluated q p.val,eval_cont q continuous_subtypeVal (fun p => p.property)⟩

lemma test_anchor (q : Loop 4 2) : test q anchor = sphereNorthPole 4 :=
  evaluated_pole _ _

def resultLoop (q : Loop 4 2) : Loop 6 4 := GenLoop.map (test q) (test_anchor q) sourceLoop

lemma first_move (q : Loop 4 2) : GenLoop.Homotopic (liftLoop (liftLoop q)) (auxLoop q) := by
  let A (p : I × Box 6) := evaluated q (pathA p.1 p.2)
  have hA : Continuous A := eval_cont q pathA_cont (fun p => pathA_ne p.1 p.2)
  refine ⟨⟨⟨⟨A,hA⟩,?_,fun _ => rfl⟩,?_⟩⟩
  · intro u
    change evaluated q (pathA 0 u) = liftLoop (liftLoop q) u
    rw [pathA,blend_zero]
    exact decode_point q u
  · intro r u hu
    exact (boundaryA q r u hu).trans ((liftLoop (liftLoop q)).property u hu).symm

lemma second_move (q : Loop 4 2) : GenLoop.Homotopic (auxLoop q) (resultLoop q) := by
  let B (p : I × Box 6) := evaluated q (pathB p.1 p.2)
  have hB : Continuous B := eval_cont q pathB_cont (fun p => pathB_ne p.1 p.2)
  refine ⟨⟨⟨⟨B,hB⟩,?_,fun _ => rfl⟩,?_⟩⟩
  · intro u
    change evaluated q (pathB 0 u) = evaluated q (pathA 1 u)
    simp [pathB,pathA]
  · intro r u hu
    exact (boundaryB q r u hu).trans (boundaryA q 1 u hu).symm

lemma null_of_moves (q : Loop 4 2) {c : Out}
    (h : Moves (fun p : Punct D => conePair (cone (GenLoop.toSphere q)) p.val) (fun _ => c)) :
    (test q).Nullhomotopic := by
  obtain ⟨f,g,hf,hg,hfg⟩ := h
  have hh := (ContinuousMap.Homotopic.refl readMap).comp hfg
  have e : readMap.comp f = test q := by
    ext1 p
    change decode (f p).val = decode _
    rw [hf]
  have e' : readMap.comp g = ContinuousMap.const _ (decode c) := by
    ext1 p
    change decode (g p).val = decode c
    rw [hg]
  rw [e,e'] at hh
  exact ⟨_,hh⟩

abbrev Pi64 := π_ 6 (S 4) (sphereNorthPole 4)

theorem essential_of_ne (q : Loop 4 2)
    (he : (⟦liftLoop (liftLoop q)⟧ : Pi64) ≠ (1 : Pi64)) : Essential (cone (GenLoop.toSphere q)) := by
  rintro ⟨c,hc⟩
  apply he
  have hm : (⟦liftLoop (liftLoop q)⟧ : Pi64) = ⟦resultLoop q⟧ :=
    Quotient.sound ((first_move q).trans (second_move q))
  refine hm.trans ?_
  exact (HomotopyGroup.map_mk (test q) (test_anchor q) sourceLoop).symm.trans
    (HomotopyGroup.map_eq_one_of_nullhomotopic (null_of_moves q hc) _ _)

end Width53.Bridge

end

-- Solution
noncomputable section
open Set Metric Topology TauCeti
open scoped unitInterval Topology.Homotopy
namespace Width53.Bridge

open AtlasOfSpheres
abbrev Pi42 := π_ 4 (S 2) (sphereNorthPole 2)
abbrev Pi53 := π_ 5 (S 3) (sphereNorthPole 3)

/-- Choose a class with nonzero double suspension. Only surjectivity at the
    first step, nontriviality in the middle and injectivity at the second
    step are used. -/
theorem witness : ∃ q : Loop 4 2, (⟦liftLoop (liftLoop q)⟧ : Pi64) ≠ (1 : Pi64) := by
  have he : ∃ b : Pi53, b ≠ 1 := by
    by_contra! h
    exact CoverProducts.not_subsingleton_spherePi_three_five
      ⟨fun a b => (h a).trans (h b).symm⟩
  obtain ⟨b,hb⟩ := he
  obtain ⟨a,ha⟩ := SecondStem.surjective_sphereSuspensionHom_two_three b
  obtain ⟨q,rfl⟩ := Quotient.exists_rep a
  refine ⟨q,?_⟩
  have eq : sphereSuspensionHom 2 3 (⟦q⟧ : Pi42) = b := ha
  intro h
  apply hb
  apply HopfSplitting.injective_suspension_three 4
  rw [map_one,← eq, liftLoop_class, liftLoop_class]
  exact h

theorem sphere_input : SphereInput := by
  obtain ⟨q,hq⟩ := witness
  exact ⟨cone (GenLoop.toSphere q), cone_cont _, norm_cone _, essential_of_ne q hq⟩
end Width53.Bridge

open OMA.S_g_relu_minimal_width_5_3

/-- A fixed quantitative lower bound in the coordinate maximum norm. -/
theorem Width53.uniform_gap :
    ∃ F : Vec 5 → Vec 3, Continuous F ∧ (∀ x, ‖F x‖ = ‖x‖) ∧
      ∀ g : Vec 5 → Vec 3, Net 7 g → ∃ x, ‖x‖ ≤ 4 ∧ 1/2 ≤ ‖g x - F x‖ := by
  obtain ⟨F,hf,hn,he⟩ := Width53.Bridge.sphere_input
  exact ⟨F,hf,hn,fun _ hg => Width53.gap hf hn he hg⟩

/-- With the known width-eight upper bound, is seven insufficient? -/
theorem OMA.S_g_relu_minimal_width_5_3.main : ¬ universal 7 :=
  Width53.reduction Width53.Bridge.sphere_input

theorem OMA.solution : ¬ OMA.S_g_relu_minimal_width_5_3.universal 7 :=
  OMA.S_g_relu_minimal_width_5_3.main

end

-- Upper
noncomputable section
open Set Metric Topology
open scoped unitInterval ComplexConjugate
namespace Width53

open OMA.S_g_relu_minimal_width_5_3

/-!
The width-eight construction uses the max/min update of Hanin and Sellke.
The idea of processing centers in radial order also appears in Zhong and
Zhou's MinWidthReLU/UpperRelu.lean. Here the centers stay in the given
compact set. A slack in the squared radius removes the need for an outer net
or a continuous extension. We construct the exact OMA inductive networks.
-/
namespace Upper

def coord {n : ℕ} (i : Fin n) : Vec n →ᵃ[ℝ] ℝ :=
  (LinearMap.proj i : Vec n →ₗ[ℝ] ℝ).toAffineMap

lemma as_layer {n m : ℕ} (T : Vec n →ᵃ[ℝ] Vec m) :
    ∃ (A : Fin m → Vec n) (b : Vec m), ⇑T = layer A b := by
  let e := Pi.basisFun ℝ (Fin n)
  refine ⟨fun j i => T.linear (e i) j, T 0,?_⟩
  funext x j
  have h₁ : T x = T.linear x + T 0 := by simpa using T.map_vadd 0 x
  have h₂ := congrArg T.linear (e.sum_repr x)
  rw [map_sum] at h₂
  simp only [e,Pi.basisFun_repr,map_smul] at h₂
  rw [h₁,Pi.add_apply,← h₂,Finset.sum_apply,add_comm]
  unfold layer
  simp only [e,Pi.smul_apply,smul_eq_mul,mul_comm (x _)]

/-- A realizable prefix can accept any valid continuation. -/
def Prefix {k : ℕ} (g : X → Vec k) := ∀ T : Vec k → Y, Net 8 T → Net 8 (fun x => T (g x))

lemma Prefix.push {k : ℕ} {g : X → Vec k} (h : Prefix g) (T : Vec k →ᵃ[ℝ] Vec 8) :
    Prefix (fun x i => max 0 (T (g x) i)) := by
  intro L hL
  apply h (fun v => L (fun i => max 0 (T v i)))
  obtain ⟨A,b,he⟩ := as_layer T
  rw [he]
  exact Net.hidden A b L le_rfl hL

/-- The current state allows affine readout of the original input and of
    all three running output values, on the requested compact set. -/
def Stores (K : Set X) (f : X → Y) := ∃ (k : ℕ) (g : X → Vec k)
    (A : Vec k →ᵃ[ℝ] X) (B : Vec k →ᵃ[ℝ] Y), Prefix g ∧
    ∀ x ∈ K, A (g x) = x ∧ B (g x) = f x

lemma start (K : Set X) : Stores K (fun _ => 0) :=
  ⟨5,id,AffineMap.id ℝ X,AffineMap.const ℝ X 0,fun _ h => h,fun _ _ => ⟨rfl,rfl⟩⟩

lemma Stores.finish {K : Set X} {f : X → Y} (hs : Stores K f) :
    ∃ g : X → Y, Net 8 g ∧ ∀ x ∈ K, g x = f x := by
  obtain ⟨k,g,A,B,hp,hg⟩ := hs
  refine ⟨fun x => B (g x),hp B ?_,fun x hx => (hg x hx).2⟩
  obtain ⟨C,b,he⟩ := as_layer B
  rw [he]
  exact Net.last C b

lemma Stores.step {K : Set X} (hK : IsCompact K) {f : X → Y} (h : Stores K f)
    (L : X →ᵃ[ℝ] Y) (s : ℝ) :
    Stores K (fun x j => L x j + s * max 0 (s * (f x j - L x j))) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  have hb (x : X) (hx : x ∈ K) (i : Fin 5) : 0 ≤ x i + C := by
    have hu := (norm_le_pi_norm x i).trans (hC x hx)
    rw [Real.norm_eq_abs] at hu
    linarith [(abs_le.mp hu).1]
  obtain ⟨k,g,A,B,hp,hg⟩ := h
  let T : Vec k →ᵃ[ℝ] Vec 8 := AffineMap.pi fun i => Fin.addCases (m:=5) (n:=3)
    (fun i => (coord i).comp A + AffineMap.const ℝ _ C)
    (fun j => s • ((coord j).comp B - (coord j).comp (L.comp A))) i
  let P : Vec 8 →ᵃ[ℝ] X := AffineMap.pi fun i =>
    coord (Fin.castAdd 3 i) - AffineMap.const ℝ _ C
  let Q : Vec 8 →ᵃ[ℝ] Y := AffineMap.pi fun j =>
    (coord j).comp (L.comp P) + s • coord (Fin.natAdd 5 j)
  let g' : X → Vec 8 := fun x i => max 0 (T (g x) i)
  refine ⟨8,g',P,Q,hp.push T,?_⟩
  intro x hx
  obtain ⟨ha,hb'⟩ := hg x hx
  have he : P (g' x) = x := by
    funext i
    change max 0 (T (g x) (Fin.castAdd 3 i)) - C = x i
    have ht : T (g x) (Fin.castAdd 3 i) = x i + C := by
      simp only [T,AffineMap.pi_apply,Fin.addCases_left]
      change A (g x) i + C = _
      rw [ha]
    rw [ht,max_eq_right (hb x hx i)]
    ring
  refine ⟨he,?_⟩
  funext j
  change L (P (g' x)) j + s * max 0 (T (g x) (Fin.natAdd 5 j)) = _
  have ht : T (g x) (Fin.natAdd 5 j) = s * (f x j - L x j) := by
    simp only [T,AffineMap.pi_apply,Fin.addCases_right]
    change s * (B (g x) j - L (A (g x)) j) = _
    rw [ha,hb']
  rw [he,ht]

lemma Stores.clamp {K : Set X} (hK : IsCompact K) {f : X → Y} (h : Stores K f)
    (L U : X →ᵃ[ℝ] Y) :
    Stores K (fun x j => min (max (f x j) (L x j)) (U x j)) := by
  have h₁ (x y : ℝ) : y + 1 * max 0 (1 * (x-y)) = max x y := by
    rw [one_mul,one_mul]
    rcases le_total x y with h|h
    · rw [max_eq_right h,max_eq_left (sub_nonpos.mpr h),add_zero]
    · rw [max_eq_left h,max_eq_right (sub_nonneg.mpr h)]; ring
  have h₂ (x y : ℝ) : y + (-1) * max 0 ((-1) * (x-y)) = min x y := by
    rw [neg_one_mul,neg_one_mul,neg_sub]
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]; ring
  simpa only [h₁,h₂] using ((h.step hK L 1).step hK U (-1))

/-- Squared Euclidean radius in the original coordinate type. -/
def energy (x : X) : ℝ := ∑ i, (x i)^2

@[fun_prop] lemma energy_cont : Continuous energy := by unfold energy; fun_prop

lemma energy_nn (x : X) : 0 ≤ energy x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma energy_lb {x p : X} {d : ℝ} (hd : 0 < d) (hx : d ≤ dist x p) :
    d^2 ≤ energy (x-p) := by
  have h : ¬ ∀ i, ‖(x-p) i‖ < d := by
    rw [← pi_norm_lt_iff hd, ← dist_eq_norm]
    exact not_lt.mpr hx
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [Real.norm_eq_abs] at hi
  have h₁ : d^2 ≤ (x-p) i ^ 2 := by
    rw [← sq_abs ((x-p) i)]
    exact pow_le_pow_left₀ hd.le hi _
  exact h₁.trans (Finset.single_le_sum (f := fun i => (x-p) i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma modulus {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : Continuous f)
    {e : ℝ} (he : 0 < e) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∀ p ∈ K, ∀ j,
      |f x j - f p j| ≤ e + L * energy (x-p) := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf.continuousOn) e he
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let L := (2*|B|+1)/δ^2
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro x hx p hp j
  by_cases hd : dist x p < δ
  · have h := (dist_pi_lt_iff he).mp (hu x hx p hp hd) j
    rw [Real.dist_eq] at h
    exact h.le.trans (le_add_of_nonneg_right (mul_nonneg hL.le (energy_nn _)))
  · have hh := mul_le_mul_of_nonneg_left (energy_lb hδ (not_lt.mp hd)) hL.le
    have hL' : L * δ^2 = 2*|B|+1 := div_mul_cancel₀ _ (by positivity)
    have hx' := (norm_le_pi_norm (f x) j).trans (hB x hx)
    have hp' := (norm_le_pi_norm (f p) j).trans (hB p hp)
    rw [Real.norm_eq_abs] at hx' hp'
    linarith [abs_sub (f x j) (f p j),le_abs_self B]

def support (p : X) : X →ₗ[ℝ] ℝ where
  toFun x := ∑ i, 2*p i*x i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum,mul_left_comm]

/-- This affine slack is energy(x-p) + energy(p) - energy(x). -/
def sep (p : X) : X →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ X (2 * energy p) - (support p).toAffineMap

lemma sep_eval (p x : X) : sep p x = energy (x-p) + energy p - energy x := by
  change 2 * energy p - (∑ i, 2*p i*x i) = _
  simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma sep_self (x : X) : sep x x = 0 := by simp [sep_eval,energy]

def region (e L : ℝ) (p : X) : Set X :=
  {x | L * (energy x - energy p) < e ∧ L * sep p x < e}

lemma region_nhds {e : ℝ} (he : 0 < e) (L : ℝ) (p : X) : region e L p ∈ 𝓝 p := by
  have h : Continuous (sep p) := (sep p).continuous_of_finiteDimensional
  refine IsOpen.mem_nhds (s := region e L p) ?_ ?_
  · exact (isOpen_lt (f := fun x => L * (energy x - energy p))
      (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun x => L * sep p x) (by fun_prop) continuous_const)
  · simp [region,sep_self,he]

lemma clamp_correct {a b u y : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    |min (max u a) b - y| ≤ |u-y| ∧ |min (max u a) b - y| ≤ b-a := by
  have hab := ha.trans hb
  constructor
  · rw [abs_le]
    have h1 := neg_le_abs (u-y)
    have h2 := le_abs_self (u-y)
    constructor
    · rw [le_sub_iff_add_le,le_min_iff]
      exact ⟨le_max_of_le_left (by linarith),by linarith [abs_nonneg (u-y)]⟩
    · rw [sub_le_iff_le_add]
      exact min_le_of_left_le (max_le (by linarith) (by linarith [abs_nonneg (u-y)]))
  · have h1 : a ≤ min (max u a) b := le_min (le_max_right _ _) hab
    have h2 : min (max u a) b ≤ b := min_le_right _ _
    rw [abs_le]
    constructor <;> linarith

def band (e L : ℝ) (p : X) : X →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ X (2*e) + L • sep p

lemma band_eval (e L : ℝ) (p x : X) : band e L p x = 2*e + L * sep p x := rfl

/-- The error at a point covered by a previously processed center cannot grow. -/
lemma fit_centers {K : Set X} (hK : IsCompact K) {f : X → Y}
    {e L : ℝ} (hL : 0 < L)
    (hm : ∀ x ∈ K, ∀ p ∈ K, ∀ j, |f x j - f p j| ≤ e + L * energy (x-p))
    (s : Finset X) (hs : ∀ p ∈ s, p ∈ K) :
    ∃ g : X → Y, Stores K g ∧ ∀ x ∈ K, (∃ p ∈ s, x ∈ region e L p) →
      ∀ j, |g x j - f x j| ≤ 6*e := by
  classical
  induction s using Finset.induction_on_max_value energy with
  | empty => exact ⟨_,start K,fun x _ h => by simp at h⟩
  | insert p s _ hmax ih =>
    obtain ⟨g,hg,hfit⟩ := ih (fun _ h => hs _ (Finset.mem_insert_of_mem h))
    let lo : X →ᵃ[ℝ] Y := AffineMap.pi fun j =>
      AffineMap.const ℝ X (f p j) - band e L p
    let hi : X →ᵃ[ℝ] Y := AffineMap.pi fun j =>
      AffineMap.const ℝ X (f p j) + band e L p
    have hp := hs p (Finset.mem_insert_self p s)
    refine ⟨_,hg.clamp hK lo hi,?_⟩
    rintro x hx ⟨q,hq,hxq⟩ j
    have hq' : energy q ≤ energy p := by
      rcases Finset.mem_insert.mp hq with h|h
      · exact le_of_eq (congrArg energy h)
      · exact hmax q h
    have hh : |f x j - f p j| ≤ band e L p x := by
      rw [band_eval,sep_eval]
      have hc : L * (energy x - energy q) < e := hxq.1
      nlinarith [hm x hx p hp j,mul_le_mul_of_nonneg_left hq' hL.le]
    have hbr := abs_le.mp hh
    have hs' := clamp_correct (u := g x j) (y := f x j)
      (a := f p j - band e L p x) (b := f p j + band e L p x) (by linarith) (by linarith)
    rcases Finset.mem_insert.mp hq with h|h
    · subst q
      refine hs'.2.trans ?_
      have hc : L * sep p x < e := hxq.2
      rw [band_eval]
      linarith
    · exact hs'.1.trans (hfit x hx ⟨q,h,hxq⟩ j)

theorem width_eight : universal 8 := by
  intro f hf K hK ε hε
  let e : ℝ := ε/7
  have he : 0 < e := by unfold e; positivity
  obtain ⟨L,hL,hm⟩ := modulus hK hf he
  obtain ⟨s,hs,hcov⟩ := hK.elim_nhds_subcover (region e L)
    (fun p _ => region_nhds he L p)
  obtain ⟨g,hg,hfit⟩ := fit_centers hK hL hm s hs
  obtain ⟨G,hG,hg'⟩ := hg.finish
  refine ⟨G,hG,?_⟩
  intro x hx i
  rw [hg' x hx]
  obtain ⟨p,hp,hxp⟩ := Set.mem_iUnion₂.mp (hcov hx)
  exact (hfit x hx ⟨p,hp,hxp⟩ i).trans_lt (by unfold e; linarith)

end Upper

lemma Net_mono {n m w v : ℕ} {g : Vec n → Vec m} (hg : Net w g) (hw : w ≤ v) :
    Net v g := by
  induction hg with
  | last A b => exact Net.last A b
  | hidden A b tail hk _ ih => exact Net.hidden A b tail (hk.trans hw) ih

theorem universal_mono {w v : ℕ} (hw : w ≤ v) (h : universal w) : universal v := by
  intro f hf K hK ε hε
  obtain ⟨g,hg,hfit⟩ := h f hf K hK ε hε
  exact ⟨g,Net_mono hg hw,hfit⟩

theorem iff_of_lower (h : ¬ universal 7) (w : ℕ) : universal w ↔ 8 ≤ w := by
  constructor
  · intro hw
    by_contra! hlt
    exact h (universal_mono (by omega) hw)
  · exact fun hw => universal_mono hw Upper.width_eight

end Width53

end

namespace Width53
open OMA.S_g_relu_minimal_width_5_3

/-- Exact threshold in the problem's own network model. -/
theorem sharp (w : ℕ) : universal w ↔ 8 ≤ w :=
  iff_of_lower OMA.S_g_relu_minimal_width_5_3.main w

theorem minimum_width : IsLeast {w : ℕ | universal w} 8 :=
  ⟨Upper.width_eight, fun w hw => (sharp w).mp hw⟩

end Width53

/-! ## An explicit polynomial obstruction -/

-- Polynomial
noncomputable section
open Set Metric Topology TauCeti
open scoped Topology.Homotopy unitInterval ComplexConjugate
namespace Width53.Explicit
open Width53.Bridge AtlasOfSpheres AtlasOfSpheres.FirstStem NormedSpace

abbrev C2 := EuclideanSpace ℂ (Fin 2)
abbrev C3 := sphere (0 : C2) 1

def pair (a b : ℂ) : C2 := WithLp.toLp 2 ![a,b]
def cplx (x y : ℝ) : ℂ := ⟨x,y⟩

@[fun_prop] lemma pair_cont : Continuous (fun p : ℂ × ℂ => pair p.1 p.2) := by
  have h : Continuous (fun p : ℂ × ℂ => ![p.1,p.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact (PiLp.continuous_toLp 2 _).comp h

@[fun_prop] lemma cplx_cont : Continuous (fun p : ℝ × ℝ => cplx p.1 p.2) :=
  Complex.equivRealProdCLM.symm.continuous

def pack (v : C2) (t : ℝ) : X := ![(v 0).re,(v 0).im,(v 1).re,(v 1).im,t]
def vec (x : X) : C2 := pair (cplx (x 0) (x 1)) (cplx (x 2) (x 3))
def last (x : X) : ℝ := x 4

@[simp] lemma vec_pack (v : C2) (t : ℝ) : vec (pack v t) = v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

@[simp] lemma last_pack (v : C2) (t : ℝ) : last (pack v t) = t := rfl

@[simp] lemma pack_vec (x : X) : pack (vec x) (last x) = x := by
  funext i
  fin_cases i <;> rfl

@[simp] lemma vec_zero : vec 0 = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

@[simp] lemma last_zero : last 0 = 0 := rfl

@[simp] lemma pack_zero : pack 0 0 = 0 := by
  simpa only [vec_zero,last_zero] using pack_vec 0

lemma pack_eq_zero {v : C2} {t : ℝ} : pack v t = 0 ↔ v = 0 ∧ t = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg vec h,by simpa using congrArg last h⟩
  · rintro ⟨rfl,rfl⟩; exact pack_zero

@[fun_prop] lemma vec_cont : Continuous vec :=
  pair_cont.comp ((cplx_cont.comp (f := fun x : X => (x 0,x 1)) (by fun_prop)).prodMk
    (cplx_cont.comp (f := fun x : X => (x 2,x 3)) (by fun_prop)))

@[fun_prop] lemma last_cont : Continuous last := continuous_apply _

@[fun_prop] lemma pack_cont : Continuous (fun p : C2 × ℝ => pack p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [pack] <;> fun_prop

def quad (v : C2) : Y :=
  ![2 * (v 0 * conj (v 1)).im, 2 * (v 0 * conj (v 1)).re, ‖v 0‖^2 - ‖v 1‖^2]

def size (y : Y) : ℝ := ‖(basis 2).symm y‖

def join (y : Y) (t : ℝ) : C2 := pair (cplx t (y 0)) (cplx (y 1) (y 2))
def xyz (z : C2) : Y := ![(z 0).im,(z 1).re,(z 1).im]
def time (z : C2) : ℝ := (z 0).re

@[simp] lemma xyz_join (y : Y) (t : ℝ) : xyz (join y t) = y := by
  funext i
  fin_cases i <;> rfl

@[simp] lemma time_join (y : Y) (t : ℝ) : time (join y t) = t := rfl

lemma xyz_zero : xyz 0 = 0 := by funext i; fin_cases i <;> rfl
lemma time_zero : time 0 = 0 := rfl
lemma join_zero : join 0 0 = 0 := by apply PiLp.ext; intro i; fin_cases i <;> rfl

@[fun_prop] lemma quad_cont : Continuous quad := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [quad] <;> fun_prop

@[fun_prop] lemma size_cont : Continuous size := (basis 2).symm.continuous.norm

@[fun_prop] lemma join_cont : Continuous (fun p : Y × ℝ => join p.1 p.2) :=
  pair_cont.comp ((cplx_cont.comp (f := fun p : Y × ℝ => (p.2,p.1 0)) (by fun_prop)).prodMk
    (cplx_cont.comp (f := fun p : Y × ℝ => (p.1 1,p.1 2)) (by fun_prop)))

@[fun_prop] lemma xyz_cont : Continuous xyz := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [xyz] <;> fun_prop

@[fun_prop] lemma time_cont : Continuous time := by unfold time; fun_prop

lemma size_sq (y : Y) : size y ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  unfold size
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  change ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2 = _
  simp [Real.norm_eq_abs]

lemma size_pos (y : Y) (hy : y ≠ 0) : 0 < size y :=
  norm_pos_iff.mpr ((map_ne_zero_iff _ (basis 2).symm.injective).mpr hy)

@[simp] lemma size_zero : size 0 = 0 := by simp [size]

lemma complex_sq (a : ℂ) : ‖a‖^2 = a.re^2 + a.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

lemma size_quad (v : C2) : size (quad v) = ‖v‖^2 := by
  apply (sq_eq_sq₀ (norm_nonneg ((basis 2).symm (quad v))) (sq_nonneg ‖v‖)).mp
  change size (quad v) ^ 2 = _
  rw [size_sq,EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h := complex_sq (v 0 * conj (v 1))
  rw [norm_mul,Complex.norm_conj] at h
  change (2 * (v 0 * conj (v 1)).im)^2 + (2 * (v 0 * conj (v 1)).re)^2 +
      (‖v 0‖^2 - ‖v 1‖^2)^2 = _
  linear_combination -4 * h

lemma join_norm (y : Y) (t : ℝ) : ‖join y t‖^2 = size y ^ 2 + t^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,complex_sq,complex_sq,size_sq]
  change t^2 + y 0 ^ 2 + (y 1 ^ 2 + y 2 ^ 2) = _
  ring

lemma quad_smul (v : C2) (c : ℝ) : quad (c • v) = c^2 • quad v := by
  funext i
  fin_cases i <;> simp [quad,Real.norm_eq_abs,mul_pow,sq_abs,
    Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

lemma quad_unit (v : C3) : quad v.val = basis 2 (hopfPt v).val := by
  funext i
  change _ = (hopfPt v).val i
  rw [hopfPt_apply,coe_hopfSphere2_apply]
  fin_cases i <;> rfl

def inside (x : X) : C2 := join (quad (vec x)) (last x)

/-- A concrete polynomial of degree four (with cubic and quadratic terms). -/
def polynomial (x : X) : Y := quad (inside x)

@[fun_prop] lemma inside_cont : Continuous inside :=
  join_cont.comp ((quad_cont.comp vec_cont).prodMk last_cont)

@[fun_prop] lemma polynomial_cont : Continuous polynomial := quad_cont.comp inside_cont

lemma size_poly (x : X) : size (polynomial x) = ‖vec x‖^4 + (last x)^2 := by
  rw [polynomial,inside,size_quad,join_norm,size_quad]
  ring

lemma inside_ne (x : X) (hx : x ≠ 0) : inside x ≠ 0 := by
  intro he
  have hh : ‖inside x‖^2 = ‖vec x‖^4 + (last x)^2 :=
    (size_quad _).symm.trans (size_poly x)
  rw [he,norm_zero] at hh
  have h : ‖vec x‖^2 = 0 := by nlinarith [sq_nonneg (last x),sq_nonneg (‖vec x‖^2)]
  have hv := norm_eq_zero.mp (show ‖vec x‖ = 0 from by nlinarith)
  have ht : last x = 0 := by rw [hv,norm_zero] at hh; nlinarith
  exact hx ((pack_vec x).symm.trans (pack_eq_zero.mpr ⟨hv,ht⟩))

lemma polynomial_ne (x : X) (hx : x ≠ 0) : polynomial x ≠ 0 := by
  intro h
  have hh := size_quad (inside x)
  change size (polynomial x) = _ at hh
  rw [h,size_zero] at hh
  exact (sq_pos_of_pos (norm_pos_iff.mpr (inside_ne x hx))).ne hh

/-- Normalize the second complex pair. -/
def Q : C(Punct X,C3) where
  toFun x := ⟨normalize (inside x.val), by
    rw [mem_sphere,dist_zero_right]
    exact norm_normalize (inside_ne _ x.property)⟩
  continuous_toFun := by
    have hi := inside_cont.comp (continuous_subtypeVal (p := fun x : X => x ≠ 0))
    exact ((hi.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (inside_ne x.val x.property))).smul hi).subtype_mk _

def J : C(Punct X,S 2) := hopfPt.comp Q

lemma dir_smul {r : ℝ} (hr : 0 < r) (y : Y) :
    direction 2 (r • y) = direction 2 y := by
  by_cases h : y = 0
  · simp [h]
  apply Subtype.ext
  rw [direction_val _ _ (smul_ne_zero hr.ne' h),direction_val _ _ h,map_smul,
    normalize_smul_of_pos hr]

lemma dir_basis (x : S 2) : direction 2 (basis 2 x.val) = x := by
  apply Subtype.ext
  rw [direction_val _ _ (basis_ne x),ContinuousLinearEquiv.symm_apply_apply]
  change ‖x.val‖⁻¹ • x.val = x.val
  rw [norm_eq_of_mem_sphere,inv_one,one_smul]

lemma dir_quad (x : C3) : direction 2 (quad x.val) = hopfPt x :=
  (congrArg (direction 2) (quad_unit x)).trans (dir_basis _)

lemma dir_polynomial (x : Punct X) : direction 2 (polynomial x.val) = J x := by
  have hn : 0 < ‖inside x.val‖ := norm_pos_iff.mpr (inside_ne _ x.property)
  have hq : (Q x).val = ‖inside x.val‖⁻¹ • inside x.val := rfl
  have he := dir_quad (Q x)
  rw [hq,quad_smul,dir_smul (by positivity)] at he
  exact he

lemma embed_direction (x : Y) (hx : x ≠ 0) :
    embed (direction 2 x) = normalize x := by
  have h := (map_ne_zero_iff _ (basis 2).symm.injective).mpr hx
  unfold embed
  rw [direction_val _ _ hx]
  change normalize (basis 2 (‖(basis 2).symm x‖⁻¹ • (basis 2).symm x)) = _
  rw [map_smul,ContinuousLinearEquiv.apply_symm_apply,normalize_smul_of_pos (by positivity)]

lemma time_smul (c : ℝ) (w : C2) : time (c • w) = c * time w := by
  simp [time]

lemma xyz_smul (c : ℝ) (w : C2) : xyz (c • w) = c • xyz w := by
  funext i
  fin_cases i <;> simp [xyz]

lemma size_smul {r : ℝ} (hr : 0 < r) (y : Y) : size (r • y) = r * size y := by
  simp [size,norm_smul,Real.norm_eq_abs,abs_of_pos hr]

def oneRead (z : C2) : S 3 :=
  sphereSuspensionMap 2 (direction 2 (xyz z),readI (size (xyz z)) (time z))

lemma oneRead_scaled {r : ℝ} (hr : 0 < r) (z : C2) :
    oneRead (r • z) = oneRead z := by
  unfold oneRead
  rw [xyz_smul,time_smul,size_smul hr,dir_smul hr]
  simp only [readI,mul_div_mul_left _ _ hr.ne']

lemma oneRead_edge (z : C2) (h : size (xyz z) ≤ |time z|) :
    oneRead z = sphereNorthPole 3 := by
  by_cases hz : xyz z = 0
  · simp [oneRead,hz,direction]
  rcases readI_end (size_pos _ hz) h with hi|hi <;> rw [oneRead,hi] <;> simp

lemma oneRead_cont {z : C2} (hz : z ≠ 0) : ContinuousAt oneRead z := by
  by_cases hy : xyz z = 0
  · have ht : time z ≠ 0 := by
      intro he
      apply hz
      apply PiLp.ext
      intro i
      fin_cases i
      · exact Complex.ext he (congrFun hy 0)
      · exact Complex.ext (congrFun hy 1) (congrFun hy 2)
    have hh : size (xyz z) < |time z| := by rw [hy,size_zero]; exact abs_pos.mpr ht
    apply (continuousAt_const (y := sphereNorthPole 3)).congr_of_eventuallyEq
    filter_upwards [(size_cont.comp xyz_cont).continuousAt.eventually_lt
      time_cont.abs.continuousAt hh] with y h
    exact oneRead_edge _ (le_of_lt h)
  · have h₁ := (cont_direction 2 hy).comp (xyz_cont.continuousAt (x := z))
    have h₂ : ContinuousAt (fun w => readI (size (xyz w)) (time w)) z := by
      unfold readI
      apply continuous_projIcc.continuousAt.comp
      exact (((time_cont.continuousAt.div (size_cont.comp xyz_cont).continuousAt
        (size_pos _ hy).ne').add continuousAt_const).div_const 2)
    exact (sphereSuspensionMap 2).continuous.continuousAt.comp (h₁.prodMk h₂)

def reader : C(C3,S 3) := ⟨fun z => oneRead z.val,
    continuous_iff_continuousAt.mpr fun z =>
      (oneRead_cont (ne_of_mem_sphere z.property one_ne_zero)).comp continuous_subtypeVal.continuousAt⟩

lemma reader_Q (x : Punct X) : reader (Q x) =
    sphereSuspensionMap 2 (direction 2 (quad (vec x.val)),
      readI (‖vec x.val‖^2) (last x.val)) := by
  change oneRead (‖inside x.val‖⁻¹ • inside x.val) = _
  rw [oneRead_scaled (inv_pos.mpr (norm_pos_iff.mpr (inside_ne _ x.property)))]
  simp only [oneRead,inside,xyz_join,time_join,size_quad]

lemma hopf_iso {k : ℕ} (hk : 3 ≤ k) (v : C3) {x : S 2} (hx : hopfPt v = x) :
    Function.Bijective (HomotopyGroup.map (N := Fin k) hopfPt hx) := by
  let P := sphereHomeomorphOfLinearIsometryEquiv
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2))
  have hp : P (hopfSphere2 v) = x := hx
  have h := (HomotopyGroup.homeomorphEquivOfEq (N := Fin k) P hp).bijective.comp
    (bijective_homotopyGroupMap_hopfSphere2 (N := Fin k) (by simpa using hk) v)
  refine (congrArg Function.Bijective ?_).mp h
  exact HomotopyGroup.map_comp_map _ _ _ _

end Width53.Explicit

end

-- Nontrivial
noncomputable section
open Set Metric Topology TauCeti
open scoped Topology.Homotopy unitInterval ComplexConjugate
namespace Width53.Explicit
open Width53.Bridge AtlasOfSpheres AtlasOfSpheres.FirstStem NormedSpace

abbrev Test3 := Ω^ (Fin 3) C3 v₀
abbrev Pi43 := π_ 4 (S 3) (sphereNorthPole 3)

def hopLoop (q : Test3) : Loop 3 2 := GenLoop.map hopfPt hopfPt_v₀ q

lemma hop_witness : ∃ q : Test3, (⟦liftLoop (hopLoop q)⟧ : Pi43) ≠ (1 : Pi43) := by
  have he : ∃ b : Pi43, b ≠ 1 := by
    by_contra! h
    exact FirstStem.not_subsingleton_pi_four ⟨fun a b => (h a).trans (h b).symm⟩
  obtain ⟨b,hb⟩ := he
  obtain ⟨a,ha⟩ := Freudenthal.surjective_sphereSuspensionHom (n:=2) (k:=2) (by decide) b
  obtain ⟨c,hc⟩ := (hopf_iso (k:=3) le_rfl v₀ hopfPt_v₀).2 a
  obtain ⟨q,rfl⟩ := Quotient.exists_rep c
  refine ⟨q,?_⟩
  have h : sphereSuspensionHom 2 2
      (⟦hopLoop q⟧ : π_ 3 (S 2) (sphereNorthPole 2)) = b := by
    rw [hopLoop,← HomotopyGroup.map_mk,hc]
    exact ha
  rw [liftLoop_class] at h
  exact h.trans_ne hb

def polar (q : Test3) (u : Box 4) : C2 := (q (Fin.init u)).val
def level (u : Box 4) := code (u (Fin.last 3))
def slide (q : Test3) (r : I) (u : Box 4) : C2 :=
  let w := (r:ℝ) * |level u|
  (1-w) • polar q u + w • v₀.val

lemma polar_cont (q : Test3) : Continuous (polar q) :=
  continuous_subtypeVal.comp (q.val.continuous.comp continuous_id.finInit)
@[fun_prop] lemma level_cont : Continuous level := by unfold level Bridge.code; fun_prop

@[simp] lemma polar_norm (q : Test3) (u : Box 4) : ‖polar q u‖ = 1 := norm_eq_of_mem_sphere _
@[simp] lemma norm_v0 : ‖v₀.val‖ = 1 := norm_eq_of_mem_sphere _

lemma slide_cont (q : Test3) : Continuous (fun p : I × Box 4 => slide q p.1 p.2) := by
  have h := polar_cont q
  unfold slide
  fun_prop

@[simp] lemma slide_zero (q : Test3) (u : Box 4) : slide q 0 u = polar q u := by simp [slide]

lemma slide_norm (q : Test3) (r : I) (u : Box 4) : ‖slide q r u‖ ≤ 1 := by
  let w := (r:ℝ) * |level u|
  have hw : 0 ≤ w := mul_nonneg r.property.1 (abs_nonneg _)
  have hl : w ≤ 1 :=
    (mul_le_mul r.property.2 (show |level u| ≤ 1 from code_bound _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  refine (norm_add_le ((1-w) • polar q u) (w • v₀.val)).trans ?_
  rw [norm_smul,norm_smul,polar_norm,norm_v0,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hw,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

lemma slide_pole (q : Test3) (r : I) (u : Box 4) (h : Fin.init u ∈ Cube.boundary (Fin 3)) :
    slide q r u = v₀.val := by
  have hh : polar q u = v₀.val := congrArg Subtype.val (q.property _ h)
  dsimp [slide]
  rw [hh,← add_smul,sub_add_cancel,one_smul]

lemma slide_boundary (q : Test3) (u : Box 4) (hu : u ∈ Cube.boundary (Fin 4)) :
    slide q 1 u = v₀.val := by
  rcases init_bdry (n:=3) hu with h|h
  · exact slide_pole _ _ _ h
  · have hh : |level u| = 1 := code_end h
    simp [slide,hh]

def aPath (q : Test3) (r : I) (u : Box 4) : X := pack (slide q r u) (level u)
def bPath (q : Test3) (r : I) (u : Box 4) : X :=
  pack (slide q 1 u) (((1-(r:ℝ))+(r:ℝ)*‖slide q 1 u - v₀.val‖) * level u)

lemma aCont (q : Test3) : Continuous (fun p : I × Box 4 => aPath q p.1 p.2) :=
  pack_cont.comp ((slide_cont q).prodMk (level_cont.comp continuous_snd))

lemma bCont (q : Test3) : Continuous (fun p : I × Box 4 => bPath q p.1 p.2) := by
  have hb : Continuous (fun p : I × Box 4 => slide q 1 p.2) :=
    (slide_cont q).comp (f := fun p : I × Box 4 => ((1:I),p.2)) (by fun_prop)
  exact pack_cont.comp (hb.prodMk (show Continuous (fun p : I × Box 4 =>
    ((1-(p.1:ℝ))+(p.1:ℝ)*‖slide q 1 p.2 - v₀.val‖)*level p.2) by fun_prop))

lemma aNe (q : Test3) (r : I) (u : Box 4) : aPath q r u ≠ 0 := by
  intro he
  obtain ⟨h,h'⟩ := pack_eq_zero.mp he
  have hh := congrArg norm h
  simp [slide,h'] at hh

lemma bNe (q : Test3) (r : I) (u : Box 4) : bPath q r u ≠ 0 := by
  intro he
  obtain ⟨h,h'⟩ := pack_eq_zero.mp he
  simp [h] at h'
  exact aNe q 1 u (pack_eq_zero.mpr ⟨h,h'⟩)

def A (q : Test3) (r : I) (u : Box 4) : Punct X := ⟨aPath q r u,aNe q r u⟩
def B (q : Test3) (r : I) (u : Box 4) : Punct X := ⟨bPath q r u,bNe q r u⟩
def TestMap : C(Punct X,S 3) := reader.comp Q

lemma test_pack (v : C2) (t : ℝ) (h : pack v t ≠ 0) :
    TestMap ⟨pack v t,h⟩ =
    sphereSuspensionMap 2 (direction 2 (quad v),readI (‖v‖^2) t) := by
  rw [TestMap,ContinuousMap.comp_apply,reader_Q,vec_pack,last_pack]

lemma at_A (q : Test3) (r : I) (u : Box 4) :
    TestMap (A q r u) =
    sphereSuspensionMap 2 (direction 2 (quad (slide q r u)),readI (‖slide q r u‖^2) (level u)) :=
  test_pack (slide q r u) (level u) (aNe q r u)

lemma at_B (q : Test3) (r : I) (u : Box 4) :
    TestMap (B q r u) =
    sphereSuspensionMap 2 (direction 2 (quad (slide q 1 u)),readI (‖slide q 1 u‖^2)
      (((1-(r:ℝ))+(r:ℝ)*‖slide q 1 u - v₀.val‖)*level u)) :=
  test_pack (slide q 1 u) _ (bNe q r u)

lemma atStart (q : Test3) (u : Box 4) : TestMap (A q 0 u) = liftLoop (hopLoop q) u := by
  rw [at_A,slide_zero,polar_norm,one_pow,level,readI_code]
  rw [polar,dir_quad,liftLoop_apply]
  rfl

lemma bdryA (q : Test3) (r : I) (u : Box 4) (hu : u ∈ Cube.boundary (Fin 4)) :
    TestMap (A q r u) = sphereNorthPole 3 := by
  rw [at_A]
  rcases init_bdry (n:=3) hu with h|h
  · rw [slide_pole _ _ _ h,dir_quad,hopfPt_v₀]
    exact sphereSuspensionMap_sphereNorthPole _
  · by_cases h0 : slide q r u = 0
    · have eq : quad 0 = 0 := by funext i; fin_cases i <;> simp [quad]
      rw [h0,eq,show direction 2 0 = sphereNorthPole 2 by simp [direction]]
      exact sphereSuspensionMap_sphereNorthPole _
    have hx := slide_norm q r u
    have hh : |level u| = 1 := code_end h
    have hm : ‖slide q r u‖^2 ≤ |level u| := by rw [hh]; nlinarith [norm_nonneg (slide q r u)]
    rcases readI_end (sq_pos_of_pos (norm_pos_iff.mpr h0)) hm with hi | hi <;> rw [hi] <;> simp

lemma bdryB (q : Test3) (r : I) (u : Box 4) (hu : u ∈ Cube.boundary (Fin 4)) :
    TestMap (B q r u) = sphereNorthPole 3 := by
  rw [at_B,slide_boundary _ _ hu,dir_quad,hopfPt_v₀]
  exact sphereSuspensionMap_sphereNorthPole _

def origin : Punct X := ⟨pack v₀.val 0, fun h =>
  ne_of_mem_sphere v₀.property one_ne_zero (pack_eq_zero.mp h).1⟩

lemma origin_eq (q : Test3) (u : Box 4) (hu : u ∈ Cube.boundary (Fin 4)) :
    B q 1 u = origin := by
  apply Subtype.ext
  simp [B,bPath,origin,slide_boundary q u hu]

lemma AC (q : Test3) : Continuous (fun p : I × Box 4 => A q p.1 p.2) :=
  (aCont q).subtype_mk _
lemma BC (q : Test3) : Continuous (fun p : I × Box 4 => B q p.1 p.2) :=
  (bCont q).subtype_mk _

def domainLoop (q : Test3) : Ω^ (Fin 4) (Punct X) origin :=
  ⟨⟨B q 1, (BC q).comp (f := fun u : Box 4 => ((1:I),u)) (by fun_prop)⟩, origin_eq q⟩

lemma at_origin : TestMap origin = sphereNorthPole 3 := by
  have h : pack v₀.val 0 ≠ 0 := origin.property
  change TestMap ⟨pack v₀.val 0,h⟩ = _
  rw [test_pack,dir_quad,hopfPt_v₀]
  exact sphereSuspensionMap_sphereNorthPole _

def finalLoop (q : Test3) : Loop 4 3 := GenLoop.map TestMap at_origin (domainLoop q)

def middleLoop (q : Test3) : Loop 4 3 :=
  ⟨⟨fun u => TestMap (A q 1 u),
    TestMap.continuous.comp ((AC q).comp (f := fun u : Box 4 => ((1:I),u))
      (by fun_prop))⟩,bdryA q 1⟩

lemma first_step (q : Test3) : GenLoop.Homotopic (liftLoop (hopLoop q)) (middleLoop q) := by
  let H : C(I × Box 4,S 3) := ⟨fun p => TestMap (A q p.1 p.2),TestMap.continuous.comp (AC q)⟩
  refine ⟨⟨⟨H,atStart q,fun _ => rfl⟩,?_⟩⟩
  exact fun r u hu => (bdryA q r u hu).trans ((liftLoop (hopLoop q)).property u hu).symm

lemma next_step (q : Test3) : GenLoop.Homotopic (middleLoop q) (finalLoop q) := by
  let H : C(I × Box 4,S 3) := ⟨fun p => TestMap (B q p.1 p.2),TestMap.continuous.comp (BC q)⟩
  refine ⟨⟨⟨H,?_,fun _ => rfl⟩,?_⟩⟩
  · intro u
    change TestMap (B q 0 u) = TestMap (A q 1 u)
    rw [at_A,at_B]
    simp
  · exact fun r u hu => (bdryB q r u hu).trans (bdryA q 1 u hu).symm

theorem J_nontrivial : ¬ J.Nullhomotopic := by
  intro h
  obtain ⟨q,hq⟩ := hop_witness
  let a : HomotopyGroup (Fin 4) (Punct X) origin := ⟦domainLoop q⟧
  have ha : HomotopyGroup.map Q (rfl : Q origin = Q origin) a = 1 := by
    apply (hopf_iso (k:=4) (by decide) (Q origin) rfl).1
    rw [HomotopyGroup.map_one]
    exact (congrFun (HomotopyGroup.map_comp_map hopfPt rfl Q rfl) a).trans
      (HomotopyGroup.map_eq_one_of_nullhomotopic h rfl a)
  have hb : HomotopyGroup.map TestMap at_origin a = 1 := by
    have ht : reader (Q origin) = sphereNorthPole 3 := at_origin
    have hm := HomotopyGroup.map_comp_map_of_comp_eq
      (g := reader) (f := Q) (h := TestMap) (N := Fin 4) rfl ht rfl at_origin
    refine (congrFun hm a).symm.trans ?_
    rw [Function.comp_apply,ha,HomotopyGroup.map_one]
  apply hq
  have hm : (⟦liftLoop (hopLoop q)⟧ : Pi43) = ⟦finalLoop q⟧ :=
    Quotient.sound ((first_step q).trans (next_step q))
  exact hm.trans ((HomotopyGroup.map_mk TestMap at_origin (domainLoop q)).symm.trans hb)

/-- Restriction to the boundary of the coordinate max-norm ball. -/
def incl : C(S 4,Punct X) := ⟨fun u => ⟨embed u,
  norm_ne_zero_iff.mp ((norm_embed u).trans_ne one_ne_zero)⟩,cont_embed.subtype_mk _⟩

def phi : C(S 4,S 2) := J.comp incl

lemma north_value : embed (sphereNorthPole 4) = pack 0 1 := by
  have h : basis 4 (sphereNorthPole 4).val = pack 0 1 := by
    funext i
    fin_cases i <;> simp [sphereNorthPole,basis,pack,EuclideanSpace.equiv,Fin.ext_iff]
  have hs : ‖pack 0 1‖ = 1 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i; fin_cases i <;> norm_num [pack]
    · simpa [pack] using norm_le_pi_norm (pack 0 1) 4
  rw [embed,h]
  change ‖pack 0 1‖⁻¹ • pack 0 1 = pack 0 1
  rw [hs,inv_one,one_smul]

lemma phi_pole : phi (sphereNorthPole 4) = sphereNorthPole 2 := by
  let x : Punct X := ⟨embed (sphereNorthPole 4), norm_ne_zero_iff.mp
    ((norm_embed _).trans_ne one_ne_zero)⟩
  have h : inside x.val = v₀.val := by
    unfold inside
    rw [show x.val = pack 0 1 from north_value, vec_pack, last_pack]
    have hv : quad 0 = 0 := by funext i; fin_cases i <;> simp [quad]
    rw [hv]
    apply PiLp.ext; intro i
    fin_cases i <;> simp [v₀,join,pair,cplx] <;> rfl
  have eq : Q x = v₀ := by
    apply Subtype.ext
    change ‖inside x.val‖⁻¹ • inside x.val = _
    rw [h,norm_v0,inv_one,one_smul]
  change hopfPt (Q x) = _
  rw [eq]
  exact hopfPt_v₀

lemma dir_back (x : Punct X) : embed (direction 4 x.val) = normalize x.val := by
  have h := (map_ne_zero_iff _ (basis 4).symm.injective).mpr x.property
  unfold embed
  rw [direction_val _ _ x.property]
  change normalize (basis 4 (‖(basis 4).symm x.val‖⁻¹ • (basis 4).symm x.val)) = _
  rw [map_smul,ContinuousLinearEquiv.apply_symm_apply,normalize_smul_of_pos (by positivity)]

def retract : C(Punct X,S 4) := ⟨fun x => direction 4 x.val,by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (cont_direction 4 x.property).comp continuous_subtypeVal.continuousAt⟩

theorem phi_nontrivial : ¬ phi.Nullhomotopic := by
  rintro ⟨y,hy⟩
  let r : I × Punct X → ℝ := fun p => 1-p.1.val+p.1.val*‖p.2.val‖⁻¹
  have hr (p : I × Punct X) : 0 < r p := by
    unfold r
    rcases lt_or_eq_of_le p.1.property.2 with h|h
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h)
        (mul_nonneg p.1.property.1 (inv_nonneg.mpr (norm_nonneg _)))
    · rw [h,sub_self,zero_add,one_mul]
      exact inv_pos.mpr (norm_pos_iff.mpr p.2.property)
  have hc : Continuous r := by
    have hi : Continuous (fun p : I × Punct X => ‖p.2.val‖⁻¹) :=
      (continuous_subtypeVal.comp continuous_snd).norm.inv₀
        (fun p => norm_ne_zero_iff.mpr p.2.property)
    unfold r; fun_prop
  let H : C(I × Punct X,Punct X) :=
    ⟨fun p => ⟨r p • p.2.val,smul_ne_zero (hr p).ne' p.2.property⟩,
      (hc.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩
  have eq : (ContinuousMap.id (Punct X)).Homotopic (incl.comp retract) := by
    refine ⟨⟨H,?_,?_⟩⟩
    · intro x
      exact Subtype.ext (show r (0,x) • x.val = x.val by simp [r])
    · intro x
      apply Subtype.ext
      change r (1,x) • x.val = embed (direction 4 x.val)
      rw [dir_back]; simp [r,NormedSpace.normalize]
  have hcomp := (ContinuousMap.Homotopic.refl J).comp eq
  have hq : J.Homotopic (phi.comp retract) := by
    rw [ContinuousMap.comp_id,← ContinuousMap.comp_assoc] at hcomp
    exact hcomp
  exact J_nontrivial ⟨y,hq.trans (hy.comp (ContinuousMap.Homotopic.refl retract))⟩

lemma inj42 : Function.Injective (sphereSuspensionHom 2 3) := by
  obtain ⟨u⟩ := FirstStem.spherePi_two_four
  obtain ⟨v⟩ := SecondStem.spherePi_three_five
  let f : ZMod 2 → ZMod 2 :=
    fun z => v (Additive.ofMul (sphereSuspensionHom 2 3 (u.symm z).toMul))
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨a,ha⟩ := SecondStem.surjective_sphereSuspensionHom_two_three (v.symm z).toMul
    refine ⟨u (Additive.ofMul a),?_⟩
    simp [f,ha]
  intro a b h
  have h' : f (u (Additive.ofMul a)) = f (u (Additive.ofMul b)) := by
    simp [f,h]
  exact Additive.ofMul.injective (u.injective (hf.bijective_of_finite.1 h'))

theorem explicit_essential : Essential (cone phi) := by
  let q : Loop 4 2 := (GenLoop.sphereEquiv 4 (S 2) (sphereNorthPole 2)).symm ⟨phi,phi_pole⟩
  have hq : GenLoop.toSphere q = phi := by
    rw [← GenLoop.coe_sphereEquiv_apply]
    exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hn : (⟦q⟧ : Pi42) ≠ (1 : Pi42) := by
    intro h
    have he := (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere q).mp h
    exact phi_nontrivial (hq ▸ he)
  have hn' : (⟦liftLoop (liftLoop q)⟧ : Pi64) ≠ (1 : Pi64) := by
    intro h
    apply hn
    apply inj42
    apply HopfSplitting.injective_suspension_three 4
    rw [_root_.map_one,_root_.map_one,liftLoop_class,liftLoop_class]
    exact h
  rw [← hq]
  exact essential_of_ne q hn'

open OMA.S_g_relu_minimal_width_5_3

theorem normalized_gap (g : X → Y) (hg : Net 7 g) :
    ∃ x, ‖x‖ ≤ 4 ∧ 1/2 ≤ ‖g x - cone phi x‖ :=
  gap (cone_cont _) (norm_cone _) explicit_essential hg

lemma cone_formula (x : X) (hx : x ≠ 0) :
    cone phi x = ‖x‖ • normalize (polynomial (normalize x)) := by
  let a : Punct X := ⟨x,hx⟩
  let v : Punct X := incl (direction 4 x)
  have hv : v.val = normalize x := dir_back a
  have hb : embed (J v) = normalize (polynomial v.val) := by
    rw [← dir_polynomial,embed_direction _ (polynomial_ne _ v.property)]
  change ‖x‖ • embed (J v) = _
  rw [hb,hv]

end Width53.Explicit

end

-- Dilation
noncomputable section
open Set Metric Topology TauCeti
open scoped Topology.Homotopy unitInterval ComplexConjugate
namespace Width53.Explicit
open Width53.Bridge AtlasOfSpheres AtlasOfSpheres.FirstStem NormedSpace

def headSize (x : X) : ℝ := ‖pack (vec x) 0‖
def rho (x : X) : ℝ := max ((headSize x)^2) |last x|

def dilate (c : ℝ) (x : X) : X := pack (Real.sqrt c • vec x) (c * last x)

@[fun_prop] lemma head_cont : Continuous headSize :=
  (pack_cont.comp (vec_cont.prodMk continuous_const)).norm

@[fun_prop] lemma rho_cont : Continuous rho := (head_cont.pow 2).max last_cont.abs

@[fun_prop] lemma dilation_cont : Continuous (fun p : ℝ × X => dilate p.1 p.2) :=
  pack_cont.comp ((continuous_fst.sqrt.smul (vec_cont.comp continuous_snd)).prodMk
    (continuous_fst.mul (last_cont.comp continuous_snd)))

lemma head_nn (x : X) : 0 ≤ headSize x := norm_nonneg _
lemma rho_nn (x : X) : 0 ≤ rho x := le_max_of_le_left (sq_nonneg _)

lemma norm_decomp (x : X) : ‖x‖ = max (headSize x) |last x| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (head_nn x))).mpr
    intro i
    have h (i : Fin 5) : ‖pack (vec x) 0 i‖ ≤ max (headSize x) |last x| :=
      le_max_of_le_left (norm_le_pi_norm (pack (vec x) 0) i)
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    · exact le_max_right _ _
  · refine max_le ?_ (norm_le_pi_norm x 4)
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    fin_cases i
    · exact norm_le_pi_norm x 0
    · exact norm_le_pi_norm x 1
    · exact norm_le_pi_norm x 2
    · exact norm_le_pi_norm x 3
    · exact (norm_zero (E := ℝ)).le.trans (norm_nonneg _)

lemma rho_zero (x : X) : rho x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hh := (le_max_left _ _).trans_eq (show max ((headSize x)^2) |last x| = 0 from h)
    have ht : |last x| ≤ 0 := (le_max_right _ _).trans_eq h
    rw [← norm_eq_zero,norm_decomp,max_eq_left (ht.trans (head_nn _))]
    nlinarith
  · rintro rfl; simp [rho,headSize]

lemma rho_pos {x : X} (hx : x ≠ 0) : 0 < rho x :=
  lt_of_le_of_ne (rho_nn x) (Ne.symm (mt (rho_zero x).mp hx))

lemma rho_unit (x : X) : rho x = 1 ↔ ‖x‖ = 1 := by
  rw [norm_decomp,rho]
  have h := head_nn x
  simp only [max_def]
  split_ifs <;> constructor <;> intro e <;> nlinarith

@[simp] lemma dilate_one (x : X) : dilate 1 x = x := by simp [dilate]
@[simp] lemma dilate_zero (x : X) : dilate 0 x = 0 := by simp [dilate]

lemma dilate_dilate {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (x : X) :
    dilate a (dilate b x) = dilate (a*b) x := by
  simp only [dilate,vec_pack,last_pack,smul_smul,Real.sqrt_mul ha,mul_assoc]

lemma pack_smul (v : C2) (c : ℝ) : pack (c • v) 0 = c • pack v 0 := by
  funext i
  fin_cases i <;> simp [pack]

lemma join_smul (y : Y) (t c : ℝ) : join (c • y) (c*t) = c • join y t := by
  apply PiLp.ext; intro i
  apply Complex.ext <;> fin_cases i <;> simp [join,pair,cplx]

lemma rho_dilate {c : ℝ} (hc : 0 ≤ c) (x : X) : rho (dilate c x) = c * rho x := by
  simp only [rho,headSize,dilate,vec_pack,last_pack,pack_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg c),mul_pow,Real.sq_sqrt hc,abs_mul,abs_of_nonneg hc]
  exact (mul_max_of_nonneg _ _ hc).symm

lemma poly_dilate {c : ℝ} (hc : 0 ≤ c) (x : X) :
    polynomial (dilate c x) = c^2 • polynomial x := by
  simp only [polynomial,inside,dilate,vec_pack,last_pack,quad_smul,Real.sq_sqrt hc,join_smul]

lemma head_le (x : X) : headSize x ≤ ‖vec x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h₀ := PiLp.norm_apply_le (vec x) (0 : Fin 2)
  have h₁ := PiLp.norm_apply_le (vec x) (1 : Fin 2)
  fin_cases i
  · exact (Complex.abs_re_le_norm _).trans h₀
  · exact (Complex.abs_im_le_norm _).trans h₀
  · exact (Complex.abs_re_le_norm _).trans h₁
  · exact (Complex.abs_im_le_norm _).trans h₁
  · exact (norm_zero (E := ℝ)).le.trans (norm_nonneg _)

lemma size_le (y : Y) : size y ≤ 2 * ‖y‖ := by
  have h (j : Fin 3) : (y j)^2 ≤ ‖y‖^2 := by
    rw [← sq_abs (y j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm y j) 2
  have hh := size_sq y
  nlinarith [h 0,h 1,h 2,norm_nonneg y,sq_nonneg ‖y‖]

lemma poly_bound (x : X) : (rho x)^2 ≤ 2 * ‖polynomial x‖ := by
  apply le_trans _ (size_le _)
  rw [size_poly,rho]
  rcases le_total (headSize x ^ 2) |last x| with h|h
  · rw [max_eq_right h,sq_abs]; nlinarith [sq_nonneg (‖vec x‖^2)]
  · rw [max_eq_left h]
    nlinarith [pow_le_pow_left₀ (head_nn x) (head_le x) 4, sq_nonneg (last x)]

lemma norm_of_poly (x : X) {r : ℝ} (hr : 0 < r)
    (h₁ : 2 * ‖polynomial x‖ < r^2) (h₂ : 2 * ‖polynomial x‖ < r^4) :
    ‖x‖ < r := by
  have hb := poly_bound x
  have h : (headSize x)^2 ≤ rho x := le_max_left _ _
  have h' : |last x| ≤ rho x := le_max_right _ _
  have hh : rho x < r^2 := by nlinarith [rho_nn x]
  rw [norm_decomp]
  exact max_lt (by nlinarith [head_nn x]) (by nlinarith [rho_nn x])

@[simp] lemma polynomial_zero : polynomial 0 = 0 := by
  by_contra h
  have hp := size_pos _ h
  rw [size_poly] at hp
  simp at hp

def gain (x : X) := Real.sqrt (‖x‖ / ‖polynomial (normalize x)‖)
def outward (x : X) : X := dilate (gain x) (normalize x)
def onShell (y : X) := dilate (rho y)⁻¹ y
def inward (y : X) := ‖polynomial y‖ • onShell y

lemma gain_pos {x : X} (hx : x ≠ 0) : 0 < gain x := by
  have hu : normalize x ≠ 0 := norm_ne_zero_iff.mp ((norm_normalize hx).trans_ne one_ne_zero)
  exact Real.sqrt_pos.mpr (div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr (polynomial_ne _ hu)))

@[simp] lemma outward_zero : outward 0 = 0 := by simp [outward,gain]
@[simp] lemma inward_zero : inward 0 = 0 := by simp [inward]

lemma poly_outward (x : X) : polynomial (outward x) = cone phi x := by
  by_cases h : x = 0
  · simp [h,cone]
  rw [cone_formula x h,outward, poly_dilate (gain_pos h).le,gain,
    Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_smul]
  rfl

lemma norm_poly_out (x : X) : ‖polynomial (outward x)‖ = ‖x‖ := by
  rw [poly_outward,norm_cone]

lemma shell_unit {y : X} (hy : y ≠ 0) : ‖onShell y‖ = 1 := by
  rw [← rho_unit,onShell,rho_dilate (inv_nonneg.mpr (rho_nn _)),inv_mul_cancel₀ (rho_pos hy).ne']

lemma norm_inward (y : X) : ‖inward y‖ = ‖polynomial y‖ := by
  by_cases h : y = 0
  · simp [h]
  rw [inward,norm_smul,norm_norm,shell_unit h,mul_one]

lemma inward_outward (x : X) : inward (outward x) = x := by
  by_cases h : x = 0
  · simp [h]
  have hρ : rho (outward x) = gain x := by
    rw [outward,rho_dilate (gain_pos h).le,(rho_unit _).mpr (norm_normalize h),mul_one]
  rw [inward,norm_poly_out,onShell,hρ,outward,dilate_dilate (inv_nonneg.mpr (gain_pos h).le),
    inv_mul_cancel₀ (gain_pos h).ne',dilate_one]
  change ‖x‖ • ‖x‖⁻¹ • x = x
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

lemma shell_cancel {y : X} (hy : y ≠ 0) : dilate (rho y) (onShell y) = y := by
  rw [onShell,dilate_dilate (rho_nn _),mul_inv_cancel₀ (rho_pos hy).ne',dilate_one]

lemma outward_inward (y : X) : outward (inward y) = y := by
  by_cases h : y = 0
  · simp [h]
  have hh := norm_pos_iff.mpr (polynomial_ne y h)
  have hu := shell_unit h
  have hu' : onShell y ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hq := norm_pos_iff.mpr (polynomial_ne _ hu')
  have hu1 : normalize (inward y) = onShell y := by
    rw [inward,normalize_smul_of_pos hh]
    change ‖onShell y‖⁻¹ • onShell y = _
    rw [hu,inv_one,one_smul]
  have hq1 : ‖polynomial y‖ = rho y ^ 2 * ‖polynomial (onShell y)‖ := by
    calc ‖polynomial y‖ = ‖polynomial (dilate (rho y) (onShell y))‖ := by rw [shell_cancel h]
         _ = _ := by
           rw [poly_dilate (rho_nn _),norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [outward,gain,hu1,norm_inward,hq1,mul_div_cancel_right₀ _ hq.ne',
    Real.sqrt_sq (rho_nn y),shell_cancel h]

lemma outward_cont : Continuous outward := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (ε^2/2) (ε^4/2),by positivity,?_⟩
    intro z hz
    rw [outward_zero,dist_zero_right]
    rw [dist_zero_right,lt_min_iff] at hz
    apply norm_of_poly _ hε <;> rw [norm_poly_out] <;> linarith [hz.1,hz.2]
  · have hc : ContinuousAt NormedSpace.normalize x :=
      (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id
    have hu : normalize x ≠ 0 := norm_ne_zero_iff.mp ((norm_normalize h).trans_ne one_ne_zero)
    have hd := (continuousAt_id (x := x)).norm.div (polynomial_cont.continuousAt.comp hc).norm
      (norm_ne_zero_iff.mpr (polynomial_ne _ hu))
    have hg : ContinuousAt gain x := hd.sqrt
    have hcomp := dilation_cont.continuousAt.comp (hg.prodMk hc)
    exact hcomp

lemma inward_cont : Continuous inward := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hsub⟩ := Metric.continuousAt_iff.mp
      (polynomial_cont.continuousAt (x:=0)) ε hε
    refine ⟨δ,hδ,?_⟩
    intro z hz
    simpa only [inward_zero,polynomial_zero,dist_zero_right,norm_inward] using hsub hz
  · have hh := (rho_cont.continuousAt (x := x)).inv₀ (rho_pos h).ne'
    have hcomp := dilation_cont.continuousAt.comp (hh.prodMk continuousAt_id)
    have hc : ContinuousAt onShell x := hcomp
    have hi := (polynomial_cont.continuousAt (x := x)).norm.smul hc
    exact hi

def changeInput : X ≃ₜ X :=
  { toFun := outward
    invFun := inward
    left_inv := inward_outward
    right_inv := outward_inward
    continuous_toFun := outward_cont
    continuous_invFun := inward_cont }

lemma disk_bound {x : X} (hx : ‖x‖ ≤ 4) : ‖outward x‖ ≤ 4 := by
  exact (norm_of_poly (outward x) (r:=4) (by norm_num)
    (by rw [norm_poly_out]; linarith) (by rw [norm_poly_out]; linarith)).le

open OMA.S_g_relu_minimal_width_5_3

/-- The polynomial itself is separated from every width-seven network. -/
theorem polynomial_gap (g : X → Y) (hg : Net 7 g) :
    ∃ x : X, ‖x‖ ≤ 4 ∧ 1/2 ≤ ‖g x - polynomial x‖ := by
  by_contra! h
  obtain ⟨H,hH⟩ := Lift.thicken polynomial_cont hg h
  let T : D ≃ₜ D := changeInput.prodCongr (Homeomorph.refl ℂ)
  apply Escape.obstruction (cone_cont _) (norm_cone _) explicit_essential (T.trans H)
  intro p hp
  obtain ⟨h₁,h₂⟩ := norm_prod_le_iff.mp hp
  have hh := hH (outward p.1,p.2) (norm_prod_le_iff.mpr ⟨disk_bound h₁,h₂⟩)
  change ‖(H (outward p.1,p.2)).1 - polynomial (outward p.1)‖ < 1/2 at hh
  rw [poly_outward] at hh
  exact hh

end Width53.Explicit

end

-- CubeExample
noncomputable section
open Set Metric Topology TauCeti
open scoped Topology.Homotopy unitInterval ComplexConjugate
namespace Width53.Explicit
open Width53.Bridge AtlasOfSpheres AtlasOfSpheres.FirstStem NormedSpace

open OMA.S_g_relu_minimal_width_5_3 Lift

/-- The obstruction also holds after arbitrary ambient changes of the input
    and output coordinates. These changes are made on the homeomorphism, so
    they consume no neurons. -/
lemma remapped_gap {F : X → Y} (hf : Continuous F) (hn : ∀ x, ‖F x‖ = ‖x‖) (hE : Essential F)
    (g : X → Y) (hg : Net 7 g) (A : X ≃ₜ X) (B : Y ≃ₜ Y) :
    ∃ x : X, ‖x‖ ≤ 4 ∧ 1/2 ≤ ‖B (g (A x)) - F x‖ := by
  by_contra! hfit
  obtain ⟨U,bad,hU,hzero,hfin,hgood⟩ := deform_net hg (by decide) (by decide)
  let P := (A.prodCongr (Homeomorph.refl ℂ)).trans intoD.symm
  let R := intoW.trans (B.prodCongr (Homeomorph.refl Z))
  let J' : ℝ × D → Y := fun p => (R (U p.1 (P p.2))).1
  have hJ : Continuous J' :=
    (R.continuous.comp (hU.comp (continuous_fst.prodMk (P.continuous.comp continuous_snd)))).fst
  have h0 (x : D) : J' (0,x) = B (g (A x.1)) := by
    change B ((intoW (U 0 (P x))).1) = _
    rw [← cropW,hzero,cropD]
    change B (g (intoD (intoD.symm (A x.1,x.2))).1) = _
    rw [Homeomorph.apply_symm_apply]
  let S' : Set (ℝ × D) := {p | ‖J' p - F p.2.1‖ < 1/2}
  have hS : IsOpen S' :=
    isOpen_lt (hJ.sub (hf.comp continuous_snd.fst)).norm continuous_const
  have hin : ({0} : Set ℝ) ×ˢ closedBall (0 : D) 4 ⊆ S' := by
    rintro ⟨s,x⟩ ⟨(hs : s = 0),hx⟩
    subst s
    change ‖J' (0,x) - F x.1‖ < 1/2
    rw [h0]
    exact hfit _ (norm_prod_le_iff.mp (mem_closedBall_zero_iff.mp hx)).1
  obtain ⟨u,v,hu,_,h0u,hv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) hS hin
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hu _ (h0u (mem_singleton _))
  obtain ⟨s,⟨hs,hs'⟩,hsB⟩ := (Set.Ioo_infinite hδ).exists_notMem_finite hfin
  obtain ⟨e,he⟩ := hgood s hs hsB
  have hsu : s ∈ u := hsub (by simpa [mem_ball,abs_of_pos hs] using hs')
  apply Escape.obstruction hf hn hE ((P.trans e).trans R)
  intro p hp
  change ‖(R (e (P p))).1 - F p.1‖ < 1/2
  rw [he]
  exact huv (a := (s,p)) ⟨hsu,hv (mem_closedBall_zero_iff.mpr hp)⟩

def shrink : X ≃ₜ X where
  toFun := dilate (1/3)
  invFun := dilate 3
  left_inv x := by rw [dilate_dilate (by norm_num),show (3:ℝ)*(1/3)=1 by norm_num,dilate_one]
  right_inv x := by rw [dilate_dilate (by norm_num),show (1/3:ℝ)*3=1 by norm_num,dilate_one]
  continuous_toFun := dilation_cont.comp (f := fun x : X => ((1/3:ℝ),x)) (by fun_prop)
  continuous_invFun := dilation_cont.comp (f := fun x : X => ((3:ℝ),x)) (by fun_prop)

lemma small (x : X) (h : ‖x‖ ≤ 4) : ‖shrink (outward x)‖ ≤ 1 := by
  have hb := poly_bound (outward x)
  rw [norm_poly_out] at hb
  have hρ : rho (outward x) ≤ 3 := by nlinarith
  have h₁ : rho (shrink (outward x)) ≤ 1 := by
    change rho (dilate (1/3) _) ≤ 1
    rw [rho_dilate (by norm_num)]
    linarith
  rw [norm_decomp]
  exact max_le (by nlinarith [(le_max_left _ _).trans h₁]) ((le_max_right _ _).trans h₁)

def toCube : X ≃ₜ X := (changeInput.trans shrink).trans
  ((Homeomorph.addRight 1).trans (Homeomorph.smulOfNeZero (1/2:ℝ) (by norm_num)))

lemma cube_bound (x : X) (hx : ‖x‖ ≤ 4) : ∀ i, 0 ≤ toCube x i ∧ toCube x i ≤ 1 := by
  intro i
  have h := (norm_le_pi_norm (shrink (outward x)) i).trans (small x hx)
  rw [Real.norm_eq_abs,abs_le] at h
  change 0 ≤ (1/2:ℝ)*(shrink (outward x) i + 1) ∧ (1/2:ℝ)*(shrink (outward x) i+1) ≤ 1
  constructor <;> linarith

/-- The same polynomial centered on the unit cube. -/
def centered (x : X) := polynomial ((2:ℝ) • x - 1)

lemma centered_cube (x : X) : centered (toCube x) = (1/9:ℝ) • cone phi x := by
  have h : (2:ℝ) • toCube x - 1 = dilate (1/3) (outward x) := by
    change (2:ℝ) • (1/2:ℝ) • (dilate (1/3) (outward x) + 1) - 1 = _
    rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul,add_sub_cancel_right]
  rw [centered,h,poly_dilate (by norm_num),poly_outward]
  norm_num

lemma cube_gap_aux (c : ℝ) (hc : 0 < c) (g : X → Y) (hg : Net 7 g) :
    ∃ x : X, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∃ i : Fin 3, c/18 ≤ |g x i - c * centered x i| := by
  let B : Y ≃ₜ Y := Homeomorph.smulOfNeZero (9/c) (by positivity)
  obtain ⟨x,hx,hgap⟩ := remapped_gap (cone_cont _) (norm_cone _) explicit_essential g hg toCube B
  refine ⟨toCube x,cube_bound _ hx,?_⟩
  by_contra! hn
  apply not_lt_of_ge hgap
  apply (pi_norm_lt_iff (by norm_num : (0:ℝ)< 1/2)).mpr
  intro i
  have h := hn i
  have he : ‖(B (g (toCube x)) - cone phi x) i‖ =
      9/c * |g (toCube x) i - c * centered (toCube x) i| := by
    change |9/c * g (toCube x) i - cone phi x i| = _
    rw [← abs_of_pos (show 0 < 9/c by positivity),← abs_mul,centered_cube,Pi.smul_apply,smul_eq_mul]
    rw [abs_of_pos (show 0 < 9/c by positivity)]
    congr 1
    field_simp
  rw [he]
  refine (mul_lt_mul_of_pos_left h (show 0 < 9/c by positivity)).trans_eq ?_
  field_simp
  ring

theorem unit_cube_gap (g : Vec 5 → Vec 3) (hg : Net 7 g) :
    ∃ x : Vec 5, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∃ i : Fin 3, 1/18 ≤ |g x i - centered x i| := by
  simpa only [one_mul] using cube_gap_aux 1 one_pos g hg

/-- The exact R1.H2 assertion, with a specified target. -/
theorem unit_cube_step :
    ∃ f : Vec 5 → Vec 3, Continuous f ∧
      ∀ g : Vec 5 → Vec 3, Net 7 g →
        ∃ x : Vec 5, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
          ∃ i : Fin 3, 1 ≤ |g x i - f x i| := by
  refine ⟨fun x => (18:ℝ) • centered x,by unfold centered; fun_prop,?_⟩
  intro g hg
  simpa only [Pi.smul_apply,smul_eq_mul,div_self (by norm_num : (18:ℝ) ≠ 0)]
    using cube_gap_aux 18 (by norm_num) g hg

/-- The counterexample written entirely in real coordinates. -/
def realFormula (x : Vec 5) : Vec 3 :=
  let p := 2 * (x 1 * x 2 - x 0 * x 3)
  let q := 2 * (x 0 * x 2 + x 1 * x 3)
  let r := x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2
  ![2 * (p*q - x 4*r), 2 * (x 4*q + p*r), x 4 ^ 2 + p^2 - q^2 - r^2]

lemma real_formula_eq : realFormula = polynomial := by
  funext x i
  fin_cases i <;>
    simp [realFormula, polynomial, inside, quad, vec, join, pair, last, cplx,
      Complex.mul_re, Complex.mul_im, complex_sq] <;> ring

theorem real_formula_gap :
    Continuous realFormula ∧ ∀ g : Vec 5 → Vec 3, Net 7 g →
      ∃ x : Vec 5, (∀ i, |x i| ≤ 4) ∧
        ∃ j : Fin 3, 1/2 ≤ |g x j - realFormula x j| := by
  rw [real_formula_eq]
  refine ⟨polynomial_cont,?_⟩
  intro g hg
  obtain ⟨x,hx,hg'⟩ := polynomial_gap _ hg
  refine ⟨x,fun i => (norm_le_pi_norm x i).trans hx,?_⟩
  by_contra! h
  exact not_lt.mpr hg' ((pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/2)).mpr h)

end Width53.Explicit

end

#print axioms Width53.uniform_gap
#print axioms OMA.S_g_relu_minimal_width_5_3.main
#print axioms OMA.solution
#print axioms Width53.Upper.width_eight
#print axioms Width53.sharp
#print axioms Width53.minimum_width
#print axioms Width53.Explicit.normalized_gap
#print axioms Width53.Explicit.polynomial_gap
#print axioms Width53.Explicit.real_formula_gap
#print axioms Width53.Explicit.unit_cube_gap
#print axioms Width53.Explicit.unit_cube_step
