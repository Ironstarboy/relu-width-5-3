import Width53

/- Exact types of the two hypotheses of the companion reduction. Both
   are derivable here from the full proof. This file uses Lean 4.38.0-rc2. -/
open OMA.S_g_relu_minimal_width_5_3

namespace Width53.Companion
def H1 : Prop :=
  ∃ F : Vec 5 → Vec 3, Continuous F ∧ (∀ x, ‖F x‖ = ‖x‖) ∧
    ¬ ∃ c : Vec 3 × ℂ,
    ∃ f g : C({p : Vec 5 × ℂ // p ≠ 0}, {q : Vec 3 × ℂ // q ≠ 0}),
      (∀ x, (f x).val = (F x.val.1, x.val.2)) ∧ (∀ x, (g x).val = c) ∧ f.Homotopic g

def H2 : Prop :=
  ∀ F : Vec 5 → Vec 3, Continuous F → (∀ x, ‖F x‖ = ‖x‖) →
  ∀ H : (Vec 5 × ℂ) ≃ₜ (Vec 3 × ℝ × Vec 3),
    (∀ p, ‖p‖ ≤ 4 → ‖(H p).1 - F p.1‖ < 1/2) →
    ∃ c : Vec 3 × ℂ,
    ∃ f g : C({p : Vec 5 × ℂ // p ≠ 0}, {q : Vec 3 × ℂ // q ≠ 0}),
      (∀ x, (f x).val = (F x.val.1, x.val.2)) ∧ (∀ x, (g x).val = c) ∧ f.Homotopic g


theorem topology : H1 := Width53.Bridge.sphere_input

theorem separation : H2 := by
  intro F hf hn H hc
  by_contra h
  exact Width53.Escape.obstruction (F:=F) hf hn h H hc

#print axioms topology
#print axioms separation
end Width53.Companion
