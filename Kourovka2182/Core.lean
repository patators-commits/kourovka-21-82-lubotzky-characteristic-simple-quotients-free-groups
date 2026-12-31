module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Kourovka.«21.82»

theorem characteristic_ker_orderOf_eq
    {n : ℕ} {Γ : Type*} [Group Γ] (f : FreeGroup (Fin n) →* Γ)
    (hchar : f.ker.Characteristic)
    (α : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (w : FreeGroup (Fin n)) :
    orderOf (f (α w)) = orderOf (f w) := by
  rw [orderOf_eq_orderOf_iff]
  intro m
  simpa [Subgroup.mem_comap, MonoidHom.mem_ker, map_pow] using
    SetLike.ext_iff.mp (hchar.fixed α) (w ^ m)

section
variable {n : ℕ} {Γ : Type*} [Group Γ]

private theorem swapOrder (f : FreeGroup (Fin n) →* Γ) (hc : f.ker.Characteristic)
    (i j : Fin n) : orderOf (f (FreeGroup.of i)) = orderOf (f (FreeGroup.of j)) := by
  simpa using characteristic_ker_orderOf_eq f hc
    (FreeGroup.freeGroupCongr (Equiv.swap i j)) (FreeGroup.of j)
end

theorem not_characteristic_of_gen_mem_ker
    {n : ℕ} {Γ : Type*} [Group Γ] [Nontrivial Γ]
    (f : FreeGroup (Fin n) →* Γ) (hf : Function.Surjective f)
    (i : Fin n) (hi : FreeGroup.of i ∈ f.ker) :
    ¬ f.ker.Characteristic := by
  intro hc
  have ht (j : Fin n) : f (FreeGroup.of j) = 1 := by
    apply orderOf_eq_one_iff.mp
    rw [swapOrder f hc j i, MonoidHom.mem_ker.mp hi, orderOf_one]
  obtain ⟨x, hx⟩ := exists_ne (1 : Γ)
  obtain ⟨w, rfl⟩ := hf x
  apply hx
  exact FreeGroup.induction_on w (map_one f) ht
    (fun j _ => by simp [ht]) (fun u v hu hv => by simp [hu, hv])

section
variable {n : ℕ} {Γ : Type*} [Group Γ]

private theorem shift (f : FreeGroup (Fin n) →* Γ) (i : Fin n) (a : Γ)
    (ha : a ∈ Subgroup.closure {g : Γ | ∃ k : Fin n, k ≠ i ∧ f (FreeGroup.of k) = g}) :
    ∃ e : FreeGroup (Fin n) ≃* FreeGroup (Fin n),
      f (e (FreeGroup.of i)) = f (FreeGroup.of i) * a ∧
      ∀ j, j ≠ i → e (FreeGroup.of j) = FreeGroup.of j := by
  let t (z : FreeGroup (Fin n)) := FreeGroup.lift fun l =>
    if l = i then FreeGroup.of i * z else FreeGroup.of l
  have hi (z) : t z (FreeGroup.of i) = FreeGroup.of i * z := by simp [t]
  obtain ⟨w, hw, fix⟩ : ∃ w, f w = a ∧ ∀ z, t z w = w := by
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨FreeGroup.of j, rfl, fun z => by simp [t, hj]⟩
    | one => exact ⟨1, map_one f, fun z => map_one (t z)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, rfl, hu⟩ := hx
      obtain ⟨v, rfl, hv⟩ := hy
      exact ⟨u * v, map_mul f u v, fun z => by rw [map_mul, hu, hv]⟩
    | inv x _ hx =>
      obtain ⟨u, rfl, hu⟩ := hx
      exact ⟨u⁻¹, map_inv f u, fun z => by rw [map_inv, hu]⟩
  have undo (x y : FreeGroup (Fin n)) (h : t x y = y) (hxy : x * y = 1) :
      (t x).comp (t y) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro l
    by_cases hl : l = i
    · subst l
      rw [MonoidHom.comp_apply, hi, map_mul, hi, h, mul_assoc, hxy, mul_one,
        MonoidHom.id_apply]
    · simp [t, hl]
  have L := undo (w⁻¹) w (fix _) (inv_mul_cancel w)
  have R := undo w (w⁻¹) (by rw [map_inv, fix]) (mul_inv_cancel w)
  let e : FreeGroup (Fin n) ≃* FreeGroup (Fin n) :=
    { toFun := t w, invFun := t (w⁻¹), map_mul' := map_mul (t w)
      left_inv := fun x => DFunLike.congr_fun L x
      right_inv := fun x => DFunLike.congr_fun R x }
  refine ⟨e, ?_, fun j hj => ?_⟩
  · change f (t w (FreeGroup.of i)) = _
    rw [hi, map_mul, hw]
  · change t w (FreeGroup.of j) = _
    simp [t, hj]
end

theorem not_characteristic_of_redundant_gen
    {n : ℕ} {Γ : Type*} [Group Γ] [Nontrivial Γ]
    (f : FreeGroup (Fin n) →* Γ) (hf : Function.Surjective f)
    (i : Fin n)
    (hred : f (FreeGroup.of i) ∈ Subgroup.closure {g : Γ | ∃ k : Fin n, k ≠ i ∧ f (FreeGroup.of k) = g}) :
    ¬ f.ker.Characteristic := by
  intro hc
  obtain ⟨e, he, _⟩ := shift f i _ (Subgroup.inv_mem _ hred)
  have h := characteristic_ker_orderOf_eq f hc e (FreeGroup.of i)
  rw [he, mul_inv_cancel, orderOf_one] at h
  exact not_characteristic_of_gen_mem_ker f hf i
    (MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp h.symm)) hc

section
variable {n : ℕ} {Γ : Type*} [Group Γ]

private theorem words_commute (f : FreeGroup (Fin n) →* Γ)
    (hd : ∀ j, f (FreeGroup.of j) ^ 2 = 1)
    (hp : ∀ j k, k ≠ j → (f (FreeGroup.of j) * f (FreeGroup.of k)) ^ 2 = 1) :
    ∀ u v, Commute (f u) (f v) := by
  have hs (a : Γ) (ha : a ^ 2 = 1) : a⁻¹ = a := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_two]
    exact ha
  have hg (j k : Fin n) : Commute (f (FreeGroup.of j)) (f (FreeGroup.of k)) := by
    by_cases h : k = j
    · subst k
      exact Commute.refl _
    have he := hs _ (hp j k h)
    rw [mul_inv_rev, hs _ (hd k), hs _ (hd j)] at he
    exact he.symm
  have hr : ∀ j v, Commute (f (FreeGroup.of j)) (f v) := fun j v =>
    FreeGroup.induction_on v (by simp) (hg j) (fun k _ => by simpa using (hg j k).inv_right)
      (fun _ _ hu hv => by simpa using hu.mul_right hv)
  exact fun u v =>
    FreeGroup.induction_on u (by simp) (fun j => hr j v)
      (fun j _ => by simpa using (hr j v).inv_left)
      (fun _ _ hu hv => by simpa using hu.mul_left hv)
end

theorem kourovka_21_82.variants.involution_gen
    (n : ℕ) (Γ : Type) [Group Γ] (hnonab : ∃ x y : Γ, x * y ≠ y * x)
    (f : FreeGroup (Fin n) →* Γ) (hf : Function.Surjective f)
    (i : Fin n) (hinv : f (FreeGroup.of i) ^ 2 = 1) :
    ¬ f.ker.Characteristic := by
  intro hc
  have hd (j : Fin n) : orderOf (f (FreeGroup.of j)) ∣ 2 := by
    rw [swapOrder f hc j i]
    exact orderOf_dvd_of_pow_eq_one hinv
  have hp (j k : Fin n) (h : k ≠ j) :
      (f (FreeGroup.of j) * f (FreeGroup.of k)) ^ 2 = 1 := by
    obtain ⟨e, he, _⟩ := shift f j (f (FreeGroup.of k)) (Subgroup.subset_closure ⟨k, h, rfl⟩)
    have ho := characteristic_ker_orderOf_eq f hc e (FreeGroup.of j)
    rw [he] at ho
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ho]
    exact hd j
  have hall := words_commute f (fun j => orderOf_dvd_iff_pow_eq_one.mp (hd j)) hp
  obtain ⟨x, y, hxy⟩ := hnonab
  obtain ⟨u, rfl⟩ := hf x
  obtain ⟨v, rfl⟩ := hf y
  exact hxy (hall u v)

theorem kourovka_21_82.variants.abelian
    (n : ℕ) (hn : 2 ≤ n) (Γ : Type) [Group Γ] [Finite Γ] (hS : IsSimpleGroup Γ)
    (hcomm : ∀ a b : Γ, a * b = b * a)
    (f : FreeGroup (Fin n) →* Γ) (hf : Function.Surjective f) :
    ¬ f.ker.Characteristic := by
  intro hc
  letI := hS
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hji : j ≠ i := by
    intro e
    have h := congrArg Fin.val e
    change (1 : ℕ) = 0 at h
    omega
  let H := Subgroup.closure {g : Γ | ∃ k : Fin n, k ≠ i ∧ f (FreeGroup.of k) = g}
  have hj : f (FreeGroup.of j) ∈ H :=
    Subgroup.subset_closure ⟨j, hji, rfl⟩
  letI hN : H.Normal := by
    constructor
    intro x hx g
    rw [hcomm g x, mul_assoc, mul_inv_cancel, mul_one]
    exact hx
  have hcase : H = ⊥ ∨ H = ⊤ := by
    apply IsSimpleGroup.eq_bot_or_eq_top_of_normal <;> exact hN
  rcases hcase with h | h
  · rw [h] at hj
    exact not_characteristic_of_gen_mem_ker f hf j
      (MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp hj)) hc
  · apply not_characteristic_of_redundant_gen f hf i _ hc
    change f (FreeGroup.of i) ∈ H
    rw [h]
    exact Subgroup.mem_top _

section
variable {n : ℕ} {Γ : Type*} [Group Γ]

private theorem irredundant_bound [Finite Γ] (a : Fin n → Γ)
    (ha : ∀ i, a i ∉ Subgroup.closure {g : Γ | ∃ j : Fin n, j ≠ i ∧ a j = g}) :
    2 ^ n ≤ Nat.card Γ := by
  let H (m : ℕ) := Subgroup.closure {g : Γ | ∃ j : Fin n, j.val < m ∧ a j = g}
  have bound (m : ℕ) (hm : m ≤ n) : 2 ^ m ≤ Nat.card (H m) := by
    induction m with
    | zero => rw [pow_zero]; exact Nat.card_pos
    | succ m ih =>
      let i : Fin n := ⟨m, hm⟩
      have ht : H m ≤ H (m + 1) := by
        apply Subgroup.closure_mono
        rintro z ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      have hi : a i ∈ H (m + 1) := by
        refine Subgroup.subset_closure ?_
        exact ⟨i, Nat.lt_succ_self m, rfl⟩
      have sep (x y : H m) : x.val ≠ a i * y.val := by
        intro e
        apply ha i
        have hxy := (H m).mul_mem x.property ((H m).inv_mem y.property)
        rw [e, mul_assoc, mul_inv_cancel, mul_one] at hxy
        refine Subgroup.closure_mono ?_ hxy
        rintro z ⟨j, hj, rfl⟩
        exact ⟨j, fun h => (Nat.ne_of_lt hj) (congrArg Fin.val h), rfl⟩
      let F : H m ⊕ H m → H (m + 1) := Sum.elim (fun x => ⟨x.val, ht x.property⟩)
        (fun y => ⟨a i * y.val, (H (m+1)).mul_mem hi (ht y.property)⟩)
      have inj : Function.Injective F := by
        rintro (x | x) (y | y) h <;> have e := congrArg Subtype.val h
        · exact congrArg Sum.inl (Subtype.ext e)
        · exact (sep x y e).elim
        · exact (sep y x e.symm).elim
        · change a i * x.val = a i * y.val at e
          exact congrArg Sum.inr (Subtype.ext (mul_left_cancel e))
      rw [pow_succ, Nat.mul_two]
      apply (Nat.add_le_add (ih (Nat.le_of_succ_le hm)) (ih (Nat.le_of_succ_le hm))).trans
      simpa only [Nat.card_sum] using Nat.card_le_card_of_injective F inj
  exact (bound n le_rfl).trans
    (Nat.card_le_card_of_injective (fun x : H n => x.val) Subtype.val_injective)
end

theorem kourovka_21_82.variants.two_pow_gt_card
    (n : ℕ) (Γ : Type) [Group Γ] [Finite Γ] (hS : IsSimpleGroup Γ)
    (hcard : Nat.card Γ < 2 ^ n)
    (f : FreeGroup (Fin n) →* Γ) (hf : Function.Surjective f) :
    ¬ f.ker.Characteristic := by
  intro hc
  letI := hS
  exact (Nat.not_le_of_lt hcard) (irredundant_bound (fun i => f (FreeGroup.of i))
    (fun i hi => not_characteristic_of_redundant_gen f hf i hi hc))

section
variable {n : ℕ} {Γ : Type*} [Group Γ]

private theorem transport (f : FreeGroup (Fin n) →* Γ) (hc : f.ker.Characteristic)
    (e : FreeGroup (Fin n) ≃* FreeGroup (Fin n))
    (u v : FreeGroup (Fin n)) (h : f u = f v) : f (e u) = f (e v) := by
  have hm : u * v⁻¹ ∈ f.ker.comap e.toMonoidHom := by
    rw [hc.fixed e]
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_inv, h, mul_inv_cancel]
  change f (e (u * v⁻¹)) = 1 at hm
  simpa only [map_mul, map_inv, mul_inv_eq_one] using hm

private theorem three_sep {a b : Γ} (hne : a ^ 2 * b ≠ b * a ^ 2)
    (i j : Fin 3)
    (h : (a ^ i.val)⁻¹ * b * a ^ i.val = (a ^ j.val)⁻¹ * b * a ^ j.val) :
    i = j := by
  have aux (r s : Fin 3) (hlt : r.val < s.val)
      (he : (a ^ r.val)⁻¹ * b * a ^ r.val = (a ^ s.val)⁻¹ * b * a ^ s.val) :
      False := by
    let d := s.val - r.val
    have hp : a ^ s.val = a ^ d * a ^ r.val := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hp, mul_inv_rev] at he
    have he' : (a ^ r.val)⁻¹ * b * a ^ r.val =
        (a ^ r.val)⁻¹ * ((a ^ d)⁻¹ * b * a ^ d) * a ^ r.val := by
      simpa only [mul_assoc] using he
    have hb : b = (a ^ d)⁻¹ * b * a ^ d :=
      mul_left_cancel (mul_right_cancel he')
    have hd : a ^ d * b = b * a ^ d := by
      calc
        _ = a ^ d * ((a ^ d)⁻¹ * b * a ^ d) := congrArg (a ^ d * ·) hb
        _ = _ := by rw [mul_assoc (a ^ d)⁻¹, mul_inv_cancel_left]
    have hd' : d = 1 ∨ d = 2 := by
      unfold d
      omega
    rcases hd' with h1 | h2
    · rw [h1, pow_one] at hd
      exact hne ((show Commute a b from hd).pow_left 2)
    · rw [h2] at hd
      exact hne hd
  rcases lt_trichotomy i.val j.val with hl | he | hg
  · exact (aux i j hl h).elim
  · exact Fin.ext he
  · exact (aux j i hg h.symm).elim

set_option maxHeartbeats 1000000 in
private theorem square_gen [Finite Γ] (hn : 3 ≤ n)
    (f : FreeGroup (Fin n) →* Γ) (hc : f.ker.Characteristic)
    (hcard : Nat.card Γ < 81) (i j : Fin n) :
    f (FreeGroup.of i) ^ 2 * f (FreeGroup.of j) =
      f (FreeGroup.of j) * f (FreeGroup.of i) ^ 2 := by
  by_cases hij : i = j
  · subst j
    exact (Commute.refl _).pow_left 2
  by_contra ha
  let a := f (FreeGroup.of i)
  let b := f (FreeGroup.of j)
  change a ^ 2 * b ≠ b * a ^ 2 at ha
  have hb : b ^ 2 * a ≠ a * b ^ 2 := by
    intro h
    have e := transport f hc (FreeGroup.freeGroupCongr (Equiv.swap i j))
      (FreeGroup.of j ^ 2 * FreeGroup.of i)
      (FreeGroup.of i * FreeGroup.of j ^ 2)
      (by simpa only [map_mul, map_pow, a, b] using h)
    apply ha
    simpa [a, b] using e
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    have ht : ∃ m : ℕ, m < n ∧ m ≠ i.val ∧ m ≠ j.val := by
      by_cases h0 : 0 ≠ i.val ∧ 0 ≠ j.val
      · exact ⟨0, by omega⟩
      by_cases h1 : 1 ≠ i.val ∧ 1 ≠ j.val
      · exact ⟨1, by omega⟩
      exact ⟨2, by omega⟩
    obtain ⟨m, hm, hi, hj⟩ := ht
    exact ⟨⟨m, hm⟩, fun e => hi (congrArg Fin.val e),
      fun e => hj (congrArg Fin.val e)⟩
  let c := f (FreeGroup.of k)
  let D := Fin 3 × Fin 3
  let P (p : D) := a ^ p.1.val * b ^ p.2.val
  let w (p : D) := FreeGroup.of i ^ p.1.val * FreeGroup.of j ^ p.2.val
  have hw (p : D) : f (w p) = P p := by
    simp only [w, P, a, b, map_mul, map_pow]
  have expandP (p : D) (x : Γ) :
      (P p)⁻¹ * x * P p =
        (b ^ p.2.val)⁻¹ * ((a ^ p.1.val)⁻¹ * x * a ^ p.1.val) * b ^ p.2.val := by
    simp only [P, mul_inv_rev, mul_assoc]
  have clean (d : ℕ) : (a ^ d)⁻¹ * a * a ^ d = a := by
    rw [mul_assoc, ((Commute.refl a).pow_right d).eq, inv_mul_cancel_left]
  have sep (r t : D)
      (ga : (P r)⁻¹ * a * P r = (P t)⁻¹ * a * P t)
      (gb : (P r)⁻¹ * b * P r = (P t)⁻¹ * b * P t) : r = t := by
    simp only [expandP, clean] at ga
    have h2 := three_sep hb r.2 t.2 ga
    rw [expandP, expandP, h2] at gb
    exact Prod.ext (three_sep ha r.1 t.1 (mul_left_cancel (mul_right_cancel gb))) h2
  let F (p : D × D) := P p.1 * c * P p.2
  have inj : Function.Injective F := by
    rintro ⟨l, r⟩ ⟨s, t⟩ he
    change P l * c * P r = P s * c * P t at he
    have ev (p q : D) : f (w p * FreeGroup.of k * w q) = P p * c * P q := by
      rw [map_mul, map_mul, hw, hw]
    have step (m : Fin n) (hm : m ≠ k) :
        (P r)⁻¹ * f (FreeGroup.of m) * P r =
          (P t)⁻¹ * f (FreeGroup.of m) * P t := by
      obtain ⟨e, he', fix⟩ := shift f k (f (FreeGroup.of m))
        (Subgroup.subset_closure ⟨m, hm, rfl⟩)
      have hv (p : D) : e (w p) = w p := by
        simp only [w, map_mul, map_pow, fix i hki.symm, fix j hkj.symm]
      have hh := transport f hc e (w l * FreeGroup.of k * w r)
        (w s * FreeGroup.of k * w t) (by rw [ev, ev, he])
      have hs (p q : D) : f (e (w p * FreeGroup.of k * w q)) =
          P p * (c * f (FreeGroup.of m)) * P q := by
        rw [map_mul e, map_mul e, hv, hv, map_mul f, map_mul f, he', hw, hw]
      rw [hs, hs] at hh
      have combine (x y : Γ) :
          x * c * y * (y⁻¹ * f (FreeGroup.of m) * y) =
            x * (c * f (FreeGroup.of m)) * y := by
        simp only [mul_assoc, mul_inv_cancel_left]
      rw [← combine (P l) (P r), ← combine (P s) (P t), he] at hh
      exact mul_left_cancel hh
    have ert := sep r t (step i hki.symm) (step j hkj.symm)
    subst t
    have ep : P l = P s := mul_right_cancel (mul_right_cancel he)
    have els := sep l s (by rw [ep]) (by rw [ep])
    subst s
    rfl
  have bound := Nat.card_le_card_of_injective F inj
  apply Nat.not_le_of_lt hcard
  simpa only [D, Nat.card_prod, Nat.card_fin] using bound

set_option maxHeartbeats 600000 in
private theorem small_square_center [Finite Γ] (hn : 3 ≤ n)
    (f : FreeGroup (Fin n) →* Γ) (hf : Function.Surjective f)
    (hc : f.ker.Characteristic) (hcard : Nat.card Γ < 81) :
    ∀ x y : Γ, x ^ 2 * y = y * x ^ 2 := by
  have cent (i : Fin n) (y : Γ) : Commute (f (FreeGroup.of i) ^ 2) y := by
    obtain ⟨v, rfl⟩ := hf y
    have h (j : Fin n) : Commute (f (FreeGroup.of i) ^ 2) (f (FreeGroup.of j)) :=
      square_gen hn f hc hcard i j
    exact FreeGroup.induction_on v (by simp) h
      (fun j _ => by simpa using (h j).inv_right)
      (fun _ _ hu hv => by simpa using hu.mul_right hv)
  have cen (e : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (i : Fin n) (y : Γ) :
      f (e (FreeGroup.of i)) ^ 2 * y = y * f (e (FreeGroup.of i)) ^ 2 := by
    obtain ⟨v, rfl⟩ := hf y
    have h := transport f hc e (FreeGroup.of i ^ 2 * e.symm v)
      (e.symm v * FreeGroup.of i ^ 2)
      (by simpa only [map_mul, map_pow] using (cent i (f (e.symm v))).eq)
    simpa only [map_mul, map_pow, MulEquiv.apply_symm_apply] using h
  let g := (MulAut.conj : Γ →* MulAut Γ).comp f
  have hg (e : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (i : Fin n) :
      g (e (FreeGroup.of i)) ^ 2 = 1 := by
    rw [← map_pow g]
    change MulAut.conj (f (e (FreeGroup.of i) ^ 2)) = 1
    rw [map_pow f]
    apply MulEquiv.ext
    intro y
    change MulAut.conj (f (e (FreeGroup.of i)) ^ 2) y = y
    rw [MulAut.conj_apply, cen e i y, mul_assoc, mul_inv_cancel, mul_one]
  have gi (i : Fin n) : g (FreeGroup.of i) ^ 2 = 1 :=
    hg (MulEquiv.refl _) i
  have gp (i j : Fin n) (h : j ≠ i) :
      (g (FreeGroup.of i) * g (FreeGroup.of j)) ^ 2 = 1 := by
    obtain ⟨e, he, _⟩ := shift f i (f (FreeGroup.of j))
      (Subgroup.subset_closure ⟨j, h, rfl⟩)
    have he' : g (e (FreeGroup.of i)) = g (FreeGroup.of i) * g (FreeGroup.of j) := by
      change MulAut.conj (f (e (FreeGroup.of i))) =
        MulAut.conj (f (FreeGroup.of i)) * MulAut.conj (f (FreeGroup.of j))
      rw [he, map_mul]
    rw [← he']
    exact hg e i
  have hall := words_commute g gi gp
  have allsq (v : FreeGroup (Fin n)) : g v ^ 2 = 1 := by
    exact FreeGroup.induction_on v (by simp) gi
      (fun i _ => by rw [map_inv, inv_pow, gi, inv_one])
      (fun u v hu hv => by rw [map_mul, (hall u v).mul_pow, hu, hv, one_mul])
  intro x y
  obtain ⟨v, rfl⟩ := hf x
  have hz := allsq v
  rw [← map_pow g] at hz
  change MulAut.conj (f (v ^ 2)) = 1 at hz
  rw [map_pow f] at hz
  have hy : MulAut.conj (f v ^ 2) y = y := DFunLike.congr_fun hz y
  rw [MulAut.conj_apply] at hy
  calc
    _ = f v ^ 2 * y * (f v ^ 2)⁻¹ * f v ^ 2 := by
      rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = _ := by rw [hy]
end

private theorem alternating_five_certificate :
    Nat.card (alternatingGroup (Fin 5)) < 81 ∧
    ∃ x y : alternatingGroup (Fin 5), x ^ 2 * y ≠ y * x ^ 2 := by
  let A := alternatingGroup (Fin 5)
  let s : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  have ss : Equiv.Perm.sign s = -1 := by
    apply Equiv.Perm.sign_swap
    decide
  have hs : s ∉ A := by
    change Equiv.Perm.sign s ≠ 1
    rw [ss]
    decide
  constructor
  · let F : A ⊕ A → Equiv.Perm (Fin 5) :=
      Sum.elim (fun x => x.val) (fun y => s * y.val)
    have sep (x y : A) : x.val ≠ s * y.val := by
      intro e
      apply hs
      have h := A.mul_mem x.property (A.inv_mem y.property)
      rw [e, mul_assoc, mul_inv_cancel, mul_one] at h
      exact h
    have hinj : Function.Injective F := by
      rintro (x | x) (y | y) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (sep x y h).elim
      · exact (sep y x h.symm).elim
      · change s * x.val = s * y.val at h
        exact congrArg Sum.inr (Subtype.ext (mul_left_cancel h))
    have h := Nat.card_le_card_of_injective F hinj
    have hperm : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
      norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
    rw [Nat.card_sum, hperm] at h
    change Nat.card A < 81
    omega
  · have even (k : Fin 5) (hk : (1 : Fin 5) ≠ k) : s * Equiv.swap 1 k ∈ A := by
      change Equiv.Perm.sign (s * Equiv.swap 1 k) = 1
      rw [map_mul, ss, Equiv.Perm.sign_swap hk]
      decide
    let x : A := ⟨s * Equiv.swap 1 2, even 2 (by decide)⟩
    let y : A := ⟨s * Equiv.swap 1 3, even 3 (by decide)⟩
    refine ⟨x, y, ?_⟩
    intro h
    rw [pow_two] at h
    have e := congrArg (fun p : A => p.val (0 : Fin 5)) h
    exact (show (0 : Fin 5) ≠ 2 by decide) e

theorem kourovka_21_82.variants.alternating_fin_five
    (n : ℕ) (hn : 3 ≤ n)
    (f : FreeGroup (Fin n) →* alternatingGroup (Fin 5)) (hf : Function.Surjective f) :
    ¬ f.ker.Characteristic := by
  intro hc
  obtain ⟨hcard, x, y, hxy⟩ := alternating_five_certificate
  exact hxy (small_square_center hn f hf hc hcard x y)

end Kourovka.«21.82»
