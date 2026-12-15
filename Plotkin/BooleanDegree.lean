import Plotkin.FilteredExponential

/-! # Degree bounds and degree-preserving lifts of Boolean cube functions -/

namespace Plotkin.BooleanCube

noncomputable section

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def degreeFiltration (A : Type*) [AddCommGroup A] (d j : ℕ) : AddSubgroup A :=
  if j ≤ d then ⊤ else ⊥

theorem degreeFiltration_antitone (d : ℕ) : Antitone (degreeFiltration A d) := by
  intro i j hij a ha
  by_cases hi : i ≤ d
  · simp [degreeFiltration, hi]
  · have hj : ¬ j ≤ d := by omega
    simpa only [degreeFiltration, if_neg hi, if_neg hj] using ha

abbrev DegreeLE {n : ℕ} (d : ℕ) (f : Cube A n) : Prop := Filtered (degreeFiltration A d) 0 f

theorem degree_const (d n : ℕ) (a : A) : DegreeLE d (fun _ : Fin n → Bool => a) :=
  filtered_const _ n 0 (by simp [degreeFiltration])

theorem DegreeLE.mono {n d e : ℕ} (h : d ≤ e) {f : Cube A n} (hf : DegreeLE d f) :
    DegreeLE e f := Filtered.mono (by
  intro j a ha
  by_cases hj : j ≤ e
  · simp [degreeFiltration, hj]
  · have hjd : ¬ j ≤ d := by omega
    simpa only [degreeFiltration, if_neg hj, if_neg hjd] using ha) hf

theorem DegreeLE.map (φ : A →+ B) {n d : ℕ} {f : Cube A n} (hf : DegreeLE d f) :
    DegreeLE d (fun e => φ (f e)) := Filtered.map φ (by
  intro j a ha
  by_cases hj : j ≤ d
  · simp [degreeFiltration, hj]
  · simp only [degreeFiltration, if_neg hj, AddSubgroup.mem_bot] at ha ⊢
    rw [ha, map_zero]) hf

theorem Filtered.reflect_map {F : ℕ → AddSubgroup A} {H : ℕ → AddSubgroup B}
    (φ : A →+ B) (hφ : ∀ i a, φ a ∈ H i → a ∈ F i)
    {n k : ℕ} {f : Cube A n} (hf : Filtered H k (fun e => φ (f e))) : Filtered F k f := by
  induction n generalizing k with
  | zero => exact hφ k _ hf
  | succ n ih =>
    refine ⟨ih hf.1, ?_⟩
    apply ih
    convert hf.2 using 1
    ext e
    exact map_sub φ _ _

theorem DegreeLE.of_map (φ : A →+ B) (hφ : Function.Injective φ)
    {n d : ℕ} {f : Cube A n} (hf : DegreeLE d (fun e => φ (f e))) : DegreeLE d f := by
  apply hf.reflect_map φ
  intro j a ha
  by_cases hj : j ≤ d
  · simp [degreeFiltration, hj]
  · simp only [degreeFiltration, if_neg hj, AddSubgroup.mem_bot] at ha ⊢
    exact hφ (ha.trans (map_zero φ).symm)

theorem exists_degree_lift (φ : A →+ B) (hφ : Function.Surjective φ)
    {n d k : ℕ} {f : Cube B n} (hf : Filtered (degreeFiltration B d) k f) :
    ∃ g : Cube A n, Filtered (degreeFiltration A d) k g ∧ ∀ e, φ (g e) = f e := by
  classical
  induction n generalizing k with
  | zero =>
    by_cases hk : k ≤ d
    · obtain ⟨a, ha⟩ := hφ (f Fin.elim0)
      refine ⟨fun _ => a, ?_, ?_⟩
      · simp [Filtered, degreeFiltration, hk]
      · intro e
        simpa only [Subsingleton.elim e Fin.elim0] using ha
    · have hz : f Fin.elim0 = 0 := by simpa [Filtered, degreeFiltration, hk] using hf
      refine ⟨0, filtered_zero _ _ _, ?_⟩
      intro e
      simpa only [Subsingleton.elim e Fin.elim0, Pi.zero_apply, map_zero] using hz.symm
  | succ n ih =>
    obtain ⟨g₀, hg₀, h₀⟩ := ih hf.1
    obtain ⟨g₁, hg₁, h₁⟩ := ih hf.2
    let g : Cube A (n + 1) := fun e => g₀ (Fin.tail e) + if e 0 then g₁ (Fin.tail e) else 0
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · convert hg₀ using 1
      ext e
      simp [g, face]
    · convert hg₁ using 1
      ext e
      simp [g, face]
    · intro e
      obtain ⟨b, t, rfl⟩ : ∃ b t, e = Fin.cons b t :=
        ⟨e 0, Fin.tail e, (Fin.cons_self_tail e).symm⟩
      cases b
      · simpa only [g, Fin.tail_cons, Fin.cons_zero, Bool.false_eq_true, if_false, add_zero] using h₀ t
      · simp only [g, Fin.tail_cons, Fin.cons_zero, if_true, map_add, h₀, h₁,
          Pi.sub_apply, face, ← add_sub_assoc, add_sub_cancel_left]

section Multiplication

variable {C : Type*} [Ring C]

theorem Filtered.mul_mixed {F H K : ℕ → AddSubgroup C} (hF : Antitone F) (hH : Antitone H)
    (hmul : ∀ {i j : ℕ} {a b : C}, a ∈ F i → b ∈ H j → a * b ∈ K (i + j))
    {n i j : ℕ} {f g : Cube C n} (hf : Filtered F i f) (hg : Filtered H j g) :
    Filtered K (i + j) (f * g) := by
  induction n generalizing i j with
  | zero => exact hmul hf hg
  | succ n ih =>
    refine ⟨ih hf.1 hg.1, ?_⟩
    have h₁ := ih (hf.face_true hF) hg.2
    have h₂ := ih hf.2 hg.1
    have h : Filtered K (i + j + 1)
        (face true f * (face true g - face false g) +
          (face true f - face false f) * face false g) := by
      apply Filtered.add
      · simpa only [Nat.add_assoc] using h₁
      · simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h₂
    convert h using 1
    ext e
    simp only [face, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    noncomm_ring

theorem DegreeLE.mul {n d e : ℕ} {f g : Cube C n} (hf : DegreeLE d f) (hg : DegreeLE e g) :
    DegreeLE (d + e) (f * g) := by
  apply hf.mul_mixed (degreeFiltration_antitone d) (degreeFiltration_antitone e) _ hg
  intro i j a b ha hb
  by_cases hd : i ≤ d
  · by_cases he : j ≤ e
    · simp [degreeFiltration, Nat.add_le_add hd he]
    · simp only [degreeFiltration, if_neg he, AddSubgroup.mem_bot] at hb
      rw [hb, mul_zero]
      exact AddSubgroup.zero_mem _
  · simp only [degreeFiltration, if_neg hd, AddSubgroup.mem_bot] at ha
    rw [ha, zero_mul]
    exact AddSubgroup.zero_mem _

theorem DegreeLE.pow {n d : ℕ} {f : Cube C n} (hf : DegreeLE d f) (k : ℕ) :
    DegreeLE (d * k) (f ^ k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero, pow_zero] using degree_const 0 n (1 : C)
  | succ k ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul hf

end Multiplication

end

end Plotkin.BooleanCube
