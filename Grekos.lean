module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

public section

/-!
# The asymptotic of Grekos's typical deletion function on ℕ

The definitions below follow §1.4 of Bienvenu,
Girard and Lê, *On additive bases in infinite abelian semigroups*.
All representations use exactly the indicated number of terms, repetitions allowed.

* `S_le_iff` gives the definition using mathlib finite complements of sumsets.
* `upper` gives a finite-count proof of the known upper bound.
* `construction` builds one basis with infinitely many bad deletions.
* `exact_witness` specifies its least order and includes regularity.
* `bounds` gives both finite bounds, and `asymptotic` proves S(k)/k → 2.
-/

namespace Grekos

open Finset
open scoped Classical
noncomputable section

@[expose] def Rep (A : Set ℕ) (k n : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, f i ∈ A) ∧ ∑ i, f i = n

def Basis (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, Rep A k n

lemma Rep.add {A : Set ℕ} {k l x y : ℕ} (p : Rep A k x) (r : Rep A l y) :
    Rep A (k+l) (x+y) := by
  obtain ⟨f, hf, rfl⟩ := p
  obtain ⟨g, hg, rfl⟩ := r
  refine ⟨Fin.append f g, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa using hf j
    | right j => simpa using hg j
  · rw [Fin.sum_univ_add]
    simp

lemma repeatRep {A : Set ℕ} {a : ℕ} (ha : a ∈ A) (k : ℕ) : Rep A k (k*a) :=
  ⟨fun _ => a, fun _ => ha, by simp⟩

/-- Promote a basis to a larger order by translation. -/
lemma Basis.promote {A : Set ℕ} {k l : ℕ} (p : Basis A k) (kl : k ≤ l) :
    Basis A l := by
  obtain ⟨N, h⟩ := p
  have hne : A.Nonempty := by
    obtain ⟨f, hf, he⟩ := h (N+1) (by omega)
    by_cases h0 : k = 0
    · subst k; simp at he
    exact ⟨_, hf ⟨0, by omega⟩⟩
  obtain ⟨a, ha⟩ := hne
  refine ⟨N+(l-k)*a, fun n hn => ?_⟩
  have e := (h (n-(l-k)*a) (by omega)).add (repeatRep ha (l-k))
  rwa [Nat.add_sub_of_le kl, Nat.sub_add_cancel (by omega : (l-k)*a ≤ n)] at e

/-- ord* ≤ k iff Basis A k. Order zero cannot cover a positive integer. -/
theorem basis_iff (A : Set ℕ) (k : ℕ) :
    Basis A k ↔ ∃ j, 0 < j ∧ j ≤ k ∧ Basis A j := by
  refine ⟨fun h => ⟨k, ?_, le_rfl, h⟩, fun ⟨_, _, hj, h⟩ => h.promote hj⟩
  by_contra! hc
  obtain ⟨N, h⟩ := h
  obtain ⟨_, _, he⟩ := h (N+1) (by omega)
  have : k = 0 := by omega
  subst k; simp at he

def Bound (k s : ℕ) : Prop :=
  ∀ A : Set ℕ, Basis A k → {a | a ∈ A ∧ ¬ Basis (A \ {a}) s}.Finite

lemma small_term {α : Type} [Fintype α] (f : α → ℕ) (i : α) :
    f i ≤ ∑ j, f j :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)

section Upper

/- A finite double count gives the upper bound of Cassaigne and Plagne.
The repair step is adapted from Bienvenu, Girard and Lê, §5.
Replace each occurrence of a by c, then add the corresponding repair sum. -/
lemma repair {A : Set ℕ} {k c a y : ℕ} (hA : Basis A k) (hc : c ∈ A) (hne : c ≠ a)
    (h : ∀ i ≤ k, Rep (A \ {a}) k (y + i*a + (k-i)*c)) :
    Basis (A \ {a}) (2*k) := by
  obtain ⟨N, hN⟩ := hA
  refine ⟨N + y + k*c, fun n hn => ?_⟩
  obtain ⟨f, hf, he⟩ := hN (n-y-k*c) (by omega)
  let g := fun j => if f j = a then c else f j
  let d := fun j => if f j = a then 1 else 0
  let i := ∑ j, d j
  have hi : i ≤ k := by
    calc
      _ ≤ ∑ _j : Fin k, 1 := sum_le_sum fun j _ => by unfold d; split <;> omega
      _ = _ := by simp
  have hv : (∑ j, g j) + i*a = (∑ j, f j) + i*c := by
    unfold i
    rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : f j = a <;> simp [g, d, hj, add_comm]
  have p : Rep (A \ {a}) k (∑ j, g j) := by
    refine ⟨g, fun j => ?_, rfl⟩
    by_cases hj : f j = a <;> simp [g, hj, hf, hc, hne]
  have hx := p.add (h i hi)
  have hd : (k-i)*c + i*c = k*c := by rw [← Nat.add_mul, Nat.sub_add_cancel hi]
  rw [two_mul]
  convert hx using 1
  omega

lemma upper (k : ℕ) : Bound k (2*k) := by
  intro A hA
  obtain ⟨N,hN⟩ := hA
  obtain ⟨g,hg,eg⟩ := hN (N+1) (by omega)
  have hk : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    subst k; simp at eg
  let c := g ⟨0,hk⟩
  have hc : c ∈ A := hg _
  let bad := {a | a ∈ A ∧ ¬ Basis (A \ {a}) (2*k)}
  change bad.Finite
  suffices (bad \ {c}).Finite from
    (this.insert c).subset (by intro a ha; by_cases e : a = c <;> simp [e, ha])
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (2*k*(k+1)+1)
  let D := c + ∑ a ∈ s, a
  let L := k*D+1
  -- For each y and each bad a a repair fails at a target within a fixed larger interval.
  have fail : ∀ p : (↥s × Fin L), ∃ i : Fin (k+1),
      ¬ Rep (A \ {p.1.val}) k (N + p.2.val + i.val*p.1.val + (k-i.val)*c) := by
    intro p
    have hp := hs p.1.property
    by_contra! he
    exact hp.1.2 (repair ⟨N,hN⟩ hc (Ne.symm hp.2) (y := N + p.2.val)
      (fun i hi => he ⟨i,by omega⟩))
  choose i hi using fail
  let z := fun p : (↥s × Fin L) => p.2.val + (i p).val*p.1.val + (k-(i p).val)*c
  have hz (p : ↥s × Fin L) : z p < 2*L := by
    have h1 : p.1.val ≤ D := Nat.le_trans
      (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) p.1.property) (Nat.le_add_left _ _)
    have h2 : c ≤ D := Nat.le_add_right _ _
    have e : (i p).val + (k-(i p).val) = k := by omega
    have b := Nat.add_le_add (Nat.mul_le_mul_left (i p).val h1)
      (Nat.mul_le_mul_left (k-(i p).val) h2)
    rw [← Nat.add_mul,e] at b
    unfold z
    have hL : L = k*D+1 := rfl
    omega
  choose f hf ef using (fun z => hN (N+z) (Nat.le_add_right ..))
  have forced (p : ↥s × Fin L) : ∃ j, f (z p) j = p.1.val := by
    by_contra! he
    apply hi p
    exact ⟨f (z p), fun j => ⟨hf _ j, he j⟩, by rw [ef]; unfold z; omega⟩
  choose j hj using forced
  let code (p : ↥s × Fin L) : Fin (2*L) × Fin (k+1) × Fin k :=
    (⟨z p, hz p⟩, i p, j p)
  have inj : Function.Injective code := by
    intro p r he
    obtain ⟨e1,e2,e3⟩ : z p = z r ∧ i p = i r ∧ j p = j r := by simpa [code,Fin.mk.injEq] using he
    have ha : p.1.val = r.1.val := by rw [← hj p, ← hj r, e1,e3]
    unfold z at e1
    rw [e2,ha] at e1
    exact Prod.ext (Subtype.ext ha) (Fin.ext (by omega))
  have hc' := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hcard] at hc'
  have hL : 0 < L := Nat.succ_pos _
  nlinarith

end Upper

/-- Grekos's S on the natural numbers. -/
def S (k : ℕ) := Nat.find (show ∃ s, Bound k s from ⟨_, upper k⟩)

theorem S_spec (k : ℕ) : Bound k (S k) :=
  Nat.find_spec (show ∃ s, Bound k s from ⟨_, upper k⟩)

theorem S_le (k : ℕ) : S k ≤ 2*k :=
  Nat.find_min' (show ∃ s, Bound k s from ⟨_, upper k⟩) (upper k)

open scoped Pointwise

/-- Bridge to the pointwise sumset convention: the complement of kA is finite. -/
theorem basis_cofinite (A : Set ℕ) (k : ℕ) :
    Basis A k ↔ (k • A : Set ℕ)ᶜ.Finite := by
  change Basis A k ↔ {n : ℕ | ¬ n ∈ k • A}.Finite
  rw [← Filter.eventually_cofinite, Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  simp only [Set.mem_nsmul_iff_sum, Basis, Rep]

/-- Characterize the minimum using only standard sumsets and finite exceptions. -/
theorem S_le_iff (k s : ℕ) : S k ≤ s ↔
    ∀ A : Set ℕ, (k • A : Set ℕ)ᶜ.Finite →
      {a | a ∈ A ∧ ¬ (s • (A \ {a}) : Set ℕ)ᶜ.Finite}.Finite := by
  simp only [← basis_cofinite]
  constructor
  · intro h A hA
    exact (S_spec k A hA).subset fun _ ha =>
      ⟨ha.1, fun p => ha.2 (p.promote h)⟩
  · intro h
    exact Nat.find_min' (show ∃ t, Bound k t from ⟨_, upper k⟩) (m := s) h

/-! ## Digit arithmetic -/

def digit (p n j : ℕ) : ℕ := n / p^j % p

lemma digit_succ (p n j : ℕ) : digit p n (j+1) = digit p (n/p) j := by
  unfold digit
  rw [Nat.div_div_eq_div_mul, pow_succ']

lemma shift_digit {X P j a x : ℕ} (h : a ≡ x [MOD X*P^(j+1)]) :
    digit P (a/X) j = digit P (x/X) j := by
  unfold digit
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  rw [pow_succ, ← mul_assoc] at h
  exact congrArg (fun z => z / (X*P^j)) (show a % (X*P^j*P) = x % (X*P^j*P) from h)

lemma block_congr {X P j a x q : ℕ} (hj : j < q) (h : a ≡ x [MOD X*P^q]) :
    digit P (a/X) j = digit P (x/X) j :=
  shift_digit (h.of_dvd (Nat.mul_dvd_mul_left X (Nat.pow_dvd_pow P hj)))

lemma low_digit {P X j x : ℕ} (h : digit P (x/X) j = 0) (hX : 0 < X)
    (hP : 0 < P) : x % (X*P^j*P) < X*P^j := by
  unfold digit at h
  rw [Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self] at h
  have h' := (Nat.div_lt_iff_lt_mul (show 0 < X*P^j by positivity)).mp
    (show x % (X*P^j*P) / (X*P^j) < 1 by omega)
  simpa using h'

/-- With no occupied slot the incoming carry is at most the number of summands. -/
lemma carry_bound {ι : Type} {P X j : ℕ} (hP : 0 < P) (hX : 0 < X)
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, digit P (f i / X) j = 0) :
    digit P ((∑ i ∈ s, f i)/X) j ≤ s.card := by
  let V := X*P^j
  have hv : 0 < V := by unfold V; positivity
  have bound : (∑ i ∈ s, f i % (V*P)) ≤ s.card*V := by
    simpa using sum_le_card_nsmul s (fun i => f i % (V*P)) V
      (fun i hi => (low_digit (hf i hi) hX hP).le)
  unfold digit
  rw [Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self, sum_nat_mod]
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hv).mpr
  apply lt_of_le_of_lt (Nat.mod_le ..)
  rw [Nat.succ_mul]
  exact lt_of_le_of_lt bound (by omega)

/-- The number with the first n digits prescribed by f, starting at the units digit. -/
def word (p : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + p * word p n (fun j => f (j+1))

lemma word_digit {p n j : ℕ} (hp : 0 < p) (hj : j < n)
    (f : ℕ → ℕ) (hf : ∀ i, f i < p) : digit p (word p n f) j = f j := by
  induction n generalizing j f with
  | zero => omega
  | succ n ih =>
    rw [word]
    cases j with
    | zero => simp [digit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    | succ j =>
      rw [digit_succ, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih (by omega) _ (fun i => hf _)

lemma word_mul (p n t c : ℕ) : t * word p n (fun _ => c) = word p n (fun _ => t*c) := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [word, word, ← ih]; ring

lemma word_lt {p c : ℕ} (hc : c < p) (n : ℕ) : word p n (fun _ => c) < p^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word, pow_succ']
    have e := Nat.mul_le_mul_left p (show word p n (fun _ => c)+1 ≤ p^n from ih)
    rw [Nat.mul_add, mul_one] at e
    omega

lemma word_pos {p c n : ℕ} (hc : 0 < c) (hn : 0 < n) : 0 < word p n (fun _ => c) := by
  cases n with
  | zero => omega
  | succ n => rw [word]; omega

/-- Send each of the first m digits of Q to the designated coordinate. -/
lemma route {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (m Q : ℕ) (owner : ℕ → Fin q) :
    ∃ f : Fin q → ℕ, (∑ i, f i) = Q ∧
      ∀ i j, j < m → owner j ≠ i → digit p (f i) j = 0 := by
  induction m generalizing Q owner with
  | zero =>
    refine ⟨fun i => if i = ⟨0,hq⟩ then Q else 0, by simp, fun i j hj => ?_⟩
    omega
  | succ m ih =>
    obtain ⟨g, hg, hperm⟩ := ih (Q/p) (fun j => owner (j+1))
    let r (i : Fin q) := if owner 0 = i then Q%p else 0
    have hr (i : Fin q) : r i < p := by unfold r; split; exact Nat.mod_lt _ hp; exact hp
    refine ⟨fun i => r i + p*g i, ?_, ?_⟩
    · rw [sum_add_distrib, ← mul_sum, hg]
      simpa [r] using Nat.mod_add_div Q p
    · intro i j hj he
      cases j with
      | zero => simp [digit, r, he]
      | succ j =>
        rw [digit_succ, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (hr i), zero_add]
        exact hperm i j (by omega) he

def Sparse (P X q x : ℕ) : Prop :=
  ∀ i j : Fin q, digit P (x/X) i.val ≠ 0 → digit P (x/X) j.val ≠ 0 → i = j

lemma sparse_small {P X q x : ℕ} (hx : x < X) : Sparse P X q x := by
  simp [Sparse, digit, Nat.div_eq_of_lt hx]

lemma distribute {P q : ℕ} (hp : 0 < P) (hq : 0 < q) (Q : ℕ) :
    ∃ f : Fin q → ℕ, (∑ i, f i) = Q ∧ ∀ i, Sparse P 1 q (f i) := by
  let owner : ℕ → Fin q := fun j => if h : j < q then ⟨j,h⟩ else ⟨0,hq⟩
  obtain ⟨f,hf,h⟩ := route hp hq q Q owner
  refine ⟨f, hf, fun i j l hj hl => ?_⟩
  have key (a : Fin q) (ha : digit P (f i / 1) a.val ≠ 0) : a = i := by
    by_contra hn
    exact ha (by simpa using h i a.val a.isLt (by simpa [owner] using hn))
  exact (key j hj).trans (key l hl).symm

/-! ## A distinguished summand affects every digit of one block -/

lemma digit_add {p X : ℕ} (hX : 0 < X) (hp : 0 < p) (x y j : ℕ) :
    ∃ c ≤ 1, digit p ((x+y)/X) j =
      (digit p (x/X) j + digit p (y/X) j + c) % p := by
  unfold digit
  simp only [Nat.div_div_eq_div_mul]
  rw [Nat.add_div (show 0 < X*p^j by positivity)]
  refine ⟨if (X*p^j ≤ x % (X*p^j) + y % (X*p^j)) then 1 else 0, ?_, ?_⟩
  · split <;> omega
  · exact ((Nat.mod_modEq _ p).add (Nat.mod_modEq _ p) |>.add_right _).symm

def mark (P C q X : ℕ) : ℕ := X * word P q (fun _ => C)

lemma mark_digit {P C q X j t : ℕ} (hX : 0 < X) (hC : t*C < P) (hj : j < q) :
    digit P (t * mark P C q X / X) j = t*C := by
  unfold mark
  rw [mul_left_comm, Nat.mul_div_cancel_left _ hX, word_mul]
  exact word_digit (by omega) hj _ (fun _ => hC)

lemma step_lt {T : ℕ} (t : Fin (T+1)) {C : ℕ} (hC : 0 < C) :
    t.val * C < (T+1)*C := Nat.mul_lt_mul_of_pos_right t.isLt hC

/-- Two distinct shifts cannot both be in the small-digit interval. -/
lemma spaced {q C P T x a b u v : ℕ} (hc : q+1 ≤ C) (hp : P = (T+1)*C)
    (hx : x < P) (hab : a < b) (hb : b ≤ T) (hu : u ≤ 1) (hv : v ≤ 1)
    (ha : (x+a*C+u)%P < q) (hbr : (x+b*C+v)%P < q) : False := by
  have e₁ : a*C+C ≤ b*C := by simpa [Nat.add_mul] using Nat.mul_le_mul_right C hab
  have e₂ : b*C+C ≤ P := by
    rw [hp]
    simpa [Nat.add_mul] using Nat.mul_le_mul_right C (Nat.succ_le_succ hb)
  have split_small (m : ℕ) (h : m < 2*P) (hs : m%P < q) : m < q ∨ (P ≤ m ∧ m < P+q) := by
    by_cases h' : m < P
    · rw [Nat.mod_eq_of_lt h'] at hs
      exact Or.inl hs
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : m-P < P)] at hs
      omega
  have short_a := split_small _ (by omega : x+a*C+u < 2*P) ha
  have short_b := split_small _ (by omega : x+b*C+v < 2*P) hbr
  omega

lemma good_shift {q C P T X : ℕ} (hc : q+1 ≤ C) (hp : P = (T+1)*C)
    (hX : 0 < X) (x : ℕ) :
    ∃ t : Fin (T+1), #{j : Fin q |
      digit P ((x+t.val * mark P C q X)/X) j.val < q} ≤ q / (T+1) := by
  have hC : 0 < C := by omega
  have hP : 0 < P := by rw [hp]; positivity
  let bad := fun (t : Fin (T+1)) (j : Fin q) =>
    digit P ((x+t.val * mark P C q X)/X) j.val < q
  have uniq (j : Fin q) (t u : Fin (T+1)) (hlt : t < u) (ht : bad t j) (hu : bad u j) : False := by
    obtain ⟨a,ha,ea⟩ := digit_add hX hP x (t.val*mark P C q X) j.val
    obtain ⟨b,hb,eb⟩ := digit_add hX hP x (u.val*mark P C q X) j.val
    unfold bad at ht hu
    rw [ea, mark_digit hX (by rw [hp]; exact step_lt t hC) j.isLt] at ht
    rw [eb, mark_digit hX (by rw [hp]; exact step_lt u hC) j.isLt] at hu
    exact spaced hc hp (Nat.mod_lt _ hP) hlt (Nat.le_of_lt_succ u.isLt) ha hb ht hu
  have per (j : Fin q) : #{t | bad t j} ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht u hu
    have ht' := (mem_filter.mp ht).2
    have hu' := (mem_filter.mp hu).2
    rcases lt_trichotomy t u with l | e | g
    · exact (uniq j t u l ht' hu').elim
    · exact e
    · exact (uniq j u t g hu' ht').elim
  have tot : ∑ t, #{j | bad t j} ≤ q := by
    calc
      _ = ∑ j, #{t | bad t j} := by
        have e {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
            #{i | p i} = ∑ i, if p i then (1:ℕ) else 0 := by
          rw [← sum_filter]; simp
        simp only [e]
        rw [sum_comm]
      _ ≤ ∑ _j : Fin q, 1 := sum_le_sum (fun j _ => per j)
      _ = _ := by simp
  by_contra! hno
  have lo : (T+1)*(q/(T+1)+1) ≤ ∑ t, #{j | bad t j} := by
    calc
      _ = ∑ _t : Fin (T+1), (q/(T+1)+1) := by simp
      _ ≤ _ := sum_le_sum fun t _ => hno t
  exact (Nat.lt_mul_div_succ q (show 0 < T+1 by omega)).not_ge (lo.trans tot)

lemma sparse_obstruction {ι : Type} {q P X T z : ℕ}
    (hP : 0 < P) (hX : 0 < X) (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, Sparse P X q (f i))
    (hs : s.card + q / (T+1) < q)
    (he : (∑ i ∈ s, f i) ≡ z [MOD X*P^q])
    (hz : #{j : Fin q | digit P (z/X) j.val < q} ≤ q / (T+1)) : False := by
  let occ : ι → Finset (Fin q) := fun i => {j : Fin q | digit P (f i / X) j.val ≠ 0}
  let bad : Finset (Fin q) := {j : Fin q | digit P (z/X) j.val < q}
  have bnd : (s.biUnion occ).card ≤ s.card * 1 :=
    card_biUnion_le_card_mul _ _ _ fun i hi =>
      card_le_one.mpr fun j hj k hk =>
        hf i hi j k (mem_filter.mp hj).2 (mem_filter.mp hk).2
  have cov : (univ : Finset (Fin q)) ⊆ (s.biUnion occ) ∪ bad := by
    intro j _
    by_cases ho : j ∈ s.biUnion occ
    · exact mem_union_left _ ho
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    rw [← block_congr j.isLt he]
    apply lt_of_le_of_lt (carry_bound hP hX s f ?_) (by omega)
    intro i hi
    by_contra hn
    exact ho (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
  have e := (card_le_card cov).trans (card_union_le ..)
  change bad.card ≤ _ at hz
  rw [card_univ, Fintype.card_fin] at e
  omega

/-! ## Lifting residues while keeping a fixed prefix -/

lemma sum_congr_mod {ι : Type} [Fintype ι] {f g : ι → ℕ} {D : ℕ}
    (p : ∀ i, f i ≡ g i [MOD D]) : (∑ i, f i) ≡ (∑ i, g i) [MOD D] := by
  unfold Nat.ModEq at *
  rw [sum_nat_mod, sum_nat_mod _ _ g]
  simp_rw [p]

/-- An alphabet of ordinary numbers. The period may change at each new block. -/
structure Alphabet (q : ℕ) where
  D : ℕ
  pos : 0 < D
  O : Set ℕ
  zero : 0 ∈ O
  closed : ∀ {x y}, x ≡ y [MOD D] → y ∈ O → x ∈ O
  cover : ∀ n, ∃ r : Fin q → ℕ, (∀ i, r i ∈ O) ∧ (∑ i, r i) ≡ n [MOD D]

variable {q : ℕ}

/-- One multiple M of the period works simultaneously for all offsets ≤ K and
all remainders below M. Equalize the quotients, giving the excess to slot zero. -/
lemma Alphabet.scale (E : Alphabet q) (hq : 3 ≤ q) (H K : ℕ) :
    ∃ M, H < M ∧ E.D ∣ M ∧ ∀ y < M, ∀ a ≤ K,
      ∃ f : Fin q → ℕ, (∀ i, H < f i ∧ f i < M ∧ f i ∈ E.O) ∧
        (∑ i, f i) + a = M + y := by
  have hD := E.pos
  let L := q * (H+2) + 3*q + K + 1
  let M := E.D * L
  have hL : L ≤ M := Nat.le_mul_of_pos_left L hD
  have hH : H < M := by
    have : H+2 ≤ q*(H+2) := Nat.le_mul_of_pos_left _ (by omega)
    unfold L at hL; omega
  refine ⟨M,hH,dvd_mul_right _ _,fun y hy a ha => ?_⟩
  let w := M+y-a
  have hw : w+a = M+y := by unfold w; unfold L at hL; omega
  obtain ⟨v,hv,ev⟩ := E.cover w
  let r := fun i => v i % E.D
  have hr (i) : r i < E.D := Nat.mod_lt _ hD
  let R := ∑ i, r i
  have ub : R ≤ q*E.D := by
    simpa using sum_le_card_nsmul univ r E.D (fun i _ => (hr i).le)
  have lo : R + E.D * (q*(H+1)) ≤ w := by
    have aux : K ≤ E.D*K := Nat.le_mul_of_pos_left _ hD
    have hm : M = E.D*(q*(H+2)+3*q+K+1) := rfl
    nlinarith [Nat.zero_le (E.D*q)]
  have congr : R ≡ w [MOD E.D] :=
    (sum_congr_mod (fun i => Nat.mod_modEq (v i) E.D)).trans ev
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' (by omega : R ≤ w)).mp congr
  have hdh : q*(H+1) ≤ d :=
    Nat.le_of_mul_le_mul_left (by omega : E.D*(q*(H+1)) ≤ E.D*d) hD
  have hdl : d < 2*L := by
    apply Nat.lt_of_mul_lt_mul_left (a := E.D)
    rw [mul_left_comm, ← show M = E.D * L from rfl]
    omega
  have hdiv : H+1 ≤ d/q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  have hmax : d/q+q ≤ L := by
    have h₁ : 3*(d/q) ≤ d := (Nat.mul_le_mul_right (d/q) hq).trans (Nat.mul_div_le d q)
    have h₂ : 3*q ≤ L := by unfold L; omega
    omega
  let z : Fin q := ⟨0,by omega⟩
  let u (i : Fin q) := d/q + if i = z then d%q else 0
  have eu : ∑ i, u i = d := by
    unfold u
    rw [sum_add_distrib]
    simpa using Nat.div_add_mod d q
  refine ⟨fun i => r i + E.D*u i, fun i => ?_, ?_⟩
  · have hlo : H < u i := by unfold u; omega
    have hhi : u i < L := by
      have := Nat.mod_lt d (show 0 < q by omega)
      unfold u; split <;> omega
    have hle := Nat.mul_le_mul_left E.D (show u i + 1 ≤ L from hhi)
    rw [Nat.mul_add, mul_one] at hle
    dsimp only
    refine ⟨by have := Nat.le_mul_of_pos_left (u i) hD; omega,
      by have := hr i; unfold M; omega, E.closed ?_ (hv i)⟩
    exact (show r i + E.D*u i ≡ r i [MOD E.D] from Nat.add_mul_mod_self_left ..).trans
      (Nat.mod_modEq ..)
  · rw [sum_add_distrib, ← mul_sum, eu, ← hd]
    change R + (w-R) + a = _
    omega

lemma add_lift {M D r Q : ℕ} (hd : D ∣ M) : r + M*Q ≡ r [MOD D] :=
  Nat.ModEq.of_dvd hd (show r+M*Q ≡ r [MOD M] from Nat.add_mul_mod_self_left ..)

lemma div_lift {M r : ℕ} (hr : r < M) (Q : ℕ) : (r+M*Q)/M = Q := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]

lemma borrow {n M : ℕ} (hp : 0 < M) (hn : M ≤ n) :
    ∃ Q, n = M + n%M + M*Q := by
  have h : 1 ≤ n/M := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  refine ⟨n/M-1, ?_⟩
  have e := Nat.mod_add_div n M
  rw [Nat.mul_sub, Nat.mul_one]
  have := Nat.mul_le_mul_left M h
  omega

lemma expand {P X H : ℕ} (E : Alphabet q) (hq : 3 ≤ q) (hp : 0 < P) (hX : H < X)
    (hd : E.D ∣ X)
    (lift : ∀ y < X, ∀ a ≤ 0, ∃ f : Fin q → ℕ,
      (∀ i, H < f i ∧ f i < X ∧ f i ∈ E.O) ∧ (∑ i, f i) + a = X+y)
    (n : ℕ) (hn : X ≤ n) :
    Rep {x | H < x ∧ x ∈ E.O ∧ Sparse P X q x} q n := by
  have hx : 0 < X := by omega
  obtain ⟨Q,e⟩ := borrow hx hn
  obtain ⟨r,hr,er⟩ := lift _ (Nat.mod_lt n hx) 0 le_rfl
  obtain ⟨f,hf,hsp⟩ := distribute hp (by omega : 0 < q) Q
  refine ⟨fun i => r i + X*f i, fun i => ?_, ?_⟩
  · obtain ⟨lo,hi,hO⟩ := hr i
    dsimp only
    refine ⟨by omega,E.closed (add_lift hd) hO,?_⟩
    simpa only [Sparse,div_lift hi,Nat.div_one] using hsp i
  · rw [sum_add_distrib, ← mul_sum,hf]
    omega

/-! ## Selecting a whole row by high digits

All rows have q slots. A row used for a k = q+T term representation
is supplemented by t copies of the mark and T-t zeros.
-/

abbrev Selection (M q : ℕ) := Fin M → Fin q
def width (M q : ℕ) := Fintype.card (Selection M q)

def selectSlot {M q : ℕ} (hq : 0 < q) (y : Fin M) (j : ℕ) : Fin q :=
  if h : j < width M q then (Fintype.equivFin (Selection M q)).symm ⟨j,h⟩ y
  else ⟨0,hq⟩

lemma select_all {M q : ℕ} (hq : 0 < q) (a : Selection M q) :
    ∃ j < width M q, ∀ y, selectSlot hq y j = a y := by
  let e := Fintype.equivFin (Selection M q)
  refine ⟨(e a).val, (e a).isLt, fun y => ?_⟩
  rw [selectSlot, dite_eq_left (show (e a).val < width M q from (e a).isLt)]
  exact congrFun (e.symm_apply_apply a) y

def target (M q B : ℕ) := M * word B (width M q) (fun _ => B-1)

lemma target_ge {M q B : ℕ} (hq : 0 < q) (hb : 1 < B) : M ≤ target M q B := by
  obtain ⟨j,hj,_⟩ := select_all (M := M) hq (fun _ => ⟨0,hq⟩)
  exact Nat.le_mul_of_pos_right M (word_pos (by omega) (by omega))

def Allowed {M q : ℕ} (hq : 0 < q) (B : ℕ) (y : Fin M) (i : Fin q) (x : ℕ) :=
  ∀ j < width M q, selectSlot hq y j ≠ i → digit B (x/M) j = 0

def Match {M q : ℕ} (hq : 0 < q) (B : ℕ) (r : Fin M → Fin q → ℕ)
    (x : ℕ) (tag : Option (Fin M × Fin q)) : Prop :=
  match tag with
  | none => x < M
  | some (y,i) => x ≡ r y i [MOD M] ∧ Allowed hq B y i x

lemma force_row {M q h B : ℕ} (hM : 0 < M) (hq : 0 < q) (hb : h+1 < B)
    (r : Fin M → Fin q → ℕ) (f : Fin h → ℕ)
    (tags : Fin h → Option (Fin M × Fin q))
    (ht : ∀ i, Match hq B r (f i) (tags i)) (he : ∑ i, f i = target M q B) :
    ∃ y : Fin M, ∃ u : Fin q → Fin h, Function.Injective u ∧
      (∑ i, f (u i)) ≡ (∑ i, r y i) [MOD M] := by
  have full : ∃ y : Fin M, ∀ i : Fin q, ∃ j, tags j = some (y,i) := by
    by_contra! hn
    choose a ha using hn
    obtain ⟨d,hd,ed⟩ := select_all hq a
    have empty (j : Fin h) : digit B (f j/M) d = 0 := by
      have e := ht j
      cases tj : tags j with
      | none =>
        rw [tj] at e
        change f j < M at e
        simp [digit,Nat.div_eq_of_lt e]
      | some z =>
        obtain ⟨y,i⟩ := z
        rw [tj] at e
        apply e.2 d hd
        rw [ed]
        intro eq
        exact ha y j (by rw [eq]; exact tj)
    have hh := carry_bound (show 0 < B by omega) hM univ f (fun i _ => empty i)
    rw [card_univ,Fintype.card_fin,he,target,Nat.mul_div_cancel_left _ hM,
      word_digit (by omega) hd _ (fun _ => by omega)] at hh
    omega
  obtain ⟨y,hy⟩ := full
  choose u hu using hy
  refine ⟨y,u,?_,sum_congr_mod ?_⟩
  · intro i j e
    have ee := (hu i).symm.trans ((congrArg tags e).trans (hu j))
    simpa using ee
  · intro i
    have e := ht (u i)
    rw [hu] at e
    exact e.1

lemma row_remainder {q s M : ℕ} (f : Fin (q+s) → ℕ) (u : Fin q → Fin (q+s))
    (hu : Function.Injective u) {n : ℕ}
    (h : (∑ i, f i) ≡ 0 [MOD M]) (hr : (∑ i, f (u i)) ≡ n [MOD M]) :
    ∃ w : Finset (Fin (q+s)), w.card = s ∧ ((∑ i ∈ w, f i) + n) ≡ 0 [MOD M] := by
  let a := univ.image u
  have sub : a ⊆ univ := subset_univ _
  refine ⟨univ \ a, ?_, ?_⟩
  · rw [card_sdiff_of_subset sub, card_univ, Fintype.card_fin]
    unfold a
    rw [card_image_of_injective _ hu,card_univ,Fintype.card_fin]
    omega
  · have er : (∑ i ∈ a, f i) ≡ n [MOD M] := by
      unfold a; rw [sum_image hu.injOn]; exact hr
    apply (er.symm.add_left _).trans
    rw [sum_sdiff sub]
    exact h

lemma residual_congr {M z R y a : ℕ} (hy : y < M)
    (hr : R + a = M + y) (hz : z + R ≡ 0 [MOD M]) :
    z ≡ M - y + a [MOD M] := by
  apply Nat.ModEq.add_right_cancel' R
  have e : M-y+a+R = M*2 := by omega
  rw [e]
  exact hz.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).symm

lemma route_row {q M B : ℕ} (hq : 0 < q) (hB : 0 < B)
    (r : Fin M → Fin q → ℕ) (y : Fin M) (hr : ∀ i, r y i < M)
    (Q : ℕ) :
    ∃ f : Fin q → ℕ, (∀ i, r y i ≤ f i ∧ Match hq B r (f i) (some (y,i))) ∧
      (∑ i, f i) = (∑ i, r y i) + M*Q := by
  obtain ⟨g,hg,perm⟩ := route hB hq (width M q) Q (selectSlot hq y)
  refine ⟨fun i => r y i + M*g i, fun i => ⟨Nat.le_add_right ..,?_,?_⟩, ?_⟩
  · exact Nat.add_mul_mod_self_left ..
  · intro j hj e
    dsimp only
    rw [div_lift (hr i)]
    exact perm i j hj e
  · rw [sum_add_distrib, ← mul_sum,hg]

/-! ## Growing a basis by compatible prefixes -/

lemma Rep.restrict {A A' : Set ℕ} {k n : ℕ} (rep : Rep A k n)
    (keep : ∀ x ≤ n, x ∈ A → x ∈ A') : Rep A' k n := by
  obtain ⟨f,hf,rfl⟩ := rep
  exact ⟨f,fun i => keep _ (small_term f i) (hf i),rfl⟩

lemma Rep.pad {A : Set ℕ} {k n : ℕ} (rep : Rep A k n) (z : 0 ∈ A) (m : ℕ) :
    Rep A (k+m) n := by simpa using rep.add (repeatRep z m)

structure Stage (q T : ℕ) where
  E : Alphabet q
  W : Set ℕ
  H : ℕ
  zero : 0 ∈ W
  cover : ∀ n, Rep W (q+T) n

variable {T : ℕ}

def base (q T : ℕ) := (T+1)*(q+1)
def special (q T X : ℕ) := mark (base q T) (q+1) q X

lemma base_pos (q T : ℕ) : 0 < base q T := by unfold base; positivity

/-- A stored block constrains both current elements and all ordinary residues
available for extensions. Only its own mark may violate sparsity. -/
def Tagged (U : Stage q T) (b : ℕ) : Prop :=
  b ≤ U.H ∧ b ∈ U.W ∧ ∃ X > 0, b = special q T X ∧ X*base q T ^ q ∣ U.E.D ∧
    (∀ x ∈ U.W, x ≠ b → Sparse (base q T) X q x) ∧
    (∀ x ∈ U.E.O, Sparse (base q T) X q x)

structure Extends (U V : Stage q T) : Prop where
  grow : U.H < V.H
  keep : ∀ x ≤ U.H, x ∈ V.W ↔ x ∈ U.W
  tags : ∀ b, Tagged U b → Tagged V b

lemma Extends.trans {U V Z : Stage q T} (e : Extends U V) (f : Extends V Z) :
    Extends U Z where
  grow := lt_trans e.grow f.grow
  keep x hx := (f.keep x (le_trans hx e.grow.le)).trans (e.keep x hx)
  tags b hb := f.tags b (e.tags b hb)

lemma extends_of (U V : Stage q T) (grow : U.H < V.H)
    (keep : ∀ x ≤ U.H, x ∈ V.W ↔ x ∈ U.W)
    (dvd : U.E.D ∣ V.E.D) (sub : V.E.O ⊆ U.E.O)
    (extra : ∀ x ∈ V.W, x ∈ U.W ∨ x ∈ U.E.O) : Extends U V := by
  refine ⟨grow,keep,?_⟩
  rintro b ⟨hle,hb,X,hX,eb,hd,sp,so⟩
  refine ⟨hle.trans grow.le,(keep b hle).mpr hb,X,hX,eb,hd.trans dvd,?_,fun x hx => so x (sub hx)⟩
  intro x hx hn
  exact (extra x hx).elim (fun h => sp x h hn) (so x)

def start (q T : ℕ) (hq : 3 ≤ q) : Stage q T where
  E := {
    D := 1
    pos := by decide
    O := Set.univ
    zero := Set.mem_univ _
    closed := fun _ _ => Set.mem_univ _
    cover := fun n => ⟨fun _ => 0, fun _ => Set.mem_univ _, by simp [Nat.ModEq,Nat.mod_one]⟩
  }
  W := Set.univ
  H := 1
  zero := Set.mem_univ _
  cover n := ⟨fun i => if i = ⟨0,by omega⟩ then n else 0, fun _ => Set.mem_univ _, by simp⟩

/-- Introduce a fresh block above the previous cutoff. -/
lemma introduce (U : Stage q T) (hq : 3 ≤ q) (hT : 0 < T) :
    ∃ V : Stage q T, Extends U V ∧ ∃ b > U.H, Tagged V b := by
  let P := base q T
  have hp : 0 < P := base_pos q T
  obtain ⟨X,hX,hd,lift⟩ := U.E.scale hq U.H 0
  have hx : 0 < X := by omega
  let b := special q T X
  have hb : X ≤ b := Nat.le_mul_of_pos_right _ (word_pos (by omega) (by omega))
  have htop : b < X*P^q := by
    have e : q+1 < P := by
      unfold P base
      rw [Nat.add_mul, one_mul]
      have : 0 < T*(q+1) := by positivity
      omega
    exact Nat.mul_lt_mul_of_pos_left (word_lt e _) hx
  have ho : b ∈ U.E.O := by
    exact U.E.closed (Nat.modEq_zero_iff_dvd.mpr (hd.trans (dvd_mul_right ..))) U.E.zero
  let O := {x | x ∈ U.E.O ∧ Sparse P X q x}
  have Ecover : ∀ n, ∃ r : Fin q → ℕ, (∀ i, r i ∈ O) ∧ (∑ i, r i) ≡ n [MOD X*P^q] := by
    intro n
    obtain ⟨f,hf,he⟩ := expand U.E hq hp hX hd lift (n+X*P^q)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)) (Nat.le_add_left ..))
    exact ⟨f,fun i => (hf i).2,by rw [he]; exact Nat.add_mod_right ..⟩
  have closed : ∀ {x y}, x ≡ y [MOD X*P^q] → y ∈ O → x ∈ O := by
    intro x y e hy
    refine ⟨U.E.closed (e.of_dvd (hd.trans (dvd_mul_right ..))) hy.1, ?_⟩
    intro i j hi hj
    rw [block_congr i.isLt e] at hi
    rw [block_congr j.isLt e] at hj
    exact hy.2 i j hi hj
  let E : Alphabet q := ⟨X*P^q,by positivity,O,⟨U.E.zero,sparse_small hx⟩,closed,Ecover⟩
  let W := {x | (x < X ∧ x ∈ U.W) ∨ x = b ∨ (U.H < x ∧ x ∈ O)}
  have hw : 0 ∈ W := Or.inl ⟨hx,U.zero⟩
  have cover : ∀ n, Rep W (q+T) n := by
    intro n
    by_cases hn : n < X
    · exact (U.cover n).restrict fun x he h => Or.inl ⟨lt_of_le_of_lt he hn,h⟩
    apply Rep.pad _ hw
    exact (expand U.E hq hp hX hd lift n (by omega)).restrict
      fun _ _ h => Or.inr (Or.inr h)
  let V : Stage q T := ⟨E,W,X*P^q,hw,cover⟩
  have ext : Extends U V := by
    apply extends_of U V (lt_trans hX (lt_of_le_of_lt hb htop)) _ (hd.trans (dvd_mul_right ..))
      (fun _ h => h.1)
    · rintro x (⟨_,h⟩ | rfl | ⟨_,h,_⟩)
      · exact Or.inl h
      · exact Or.inr ho
      · exact Or.inr h
    · intro x he
      change x ∈ W ↔ _
      have xlt : x < X := by omega
      have ne : x ≠ b := by omega
      simp [W,xlt,ne,not_lt.mpr he]
  refine ⟨V,ext,b,lt_of_lt_of_le hX hb,htop.le,Or.inr (Or.inl rfl),X,hx,rfl,dvd_refl _,?_,fun _ h => h.2⟩
  rintro x (⟨h,_⟩ | he | ⟨_,_,h⟩) hn
  · exact sparse_small h
  · exact (hn he).elim
  · exact h

/-- A single stage can force a row of any fixed width w, with q+T−w supplementary
summands taken from the old prefix. Each row is indexed by the low residue y. -/
lemma realize_rows (U : Stage q T) {M w t h : ℕ} (hm : U.H < M)
    (hd : U.E.D ∣ M) (hw : 0 < w) (size : w+t = q+T)
    (r : Fin M → Fin w → ℕ) (a : Fin M → ℕ)
    (hr : ∀ y i, U.H < r y i ∧ r y i < M ∧ r y i ∈ U.E.O)
    (er : ∀ y, (∑ i, r y i) + a y = M + y.val)
    (ha : ∀ y, Rep {x | x ≤ U.H ∧ x ∈ U.W} t (a y)) :
    ∃ V : Stage q T, Extends U V ∧
      ∀ f : Fin h → ℕ, (∀ i, f i ∈ V.W) → (∑ i, f i) = V.H →
        (∑ i, f i) ≡ 0 [MOD M] ∧ ∃ y : Fin M, ∃ u : Fin w → Fin h,
          Function.Injective u ∧ (∑ i, f (u i)) ≡ (∑ i, r y i) [MOD M] := by
  have mp : 0 < M := by omega
  let B := h+2
  let N := target M w B
  have nlarge : M ≤ N := target_ge hw (by unfold B; omega)
  let W := {x | (x < M ∧ x ∈ U.W) ∨
      (U.H < x ∧ x ∈ U.E.O ∧ ∃ y i, Match hw B r x (some (y,i)))}
  have hw0 : 0 ∈ W := Or.inl ⟨mp,U.zero⟩
  have cover : ∀ n, Rep W (q+T) n := by
    intro n
    by_cases hn : n < M
    · exact (U.cover n).restrict fun x he b => Or.inl ⟨lt_of_le_of_lt he hn,b⟩
    obtain ⟨Q,e⟩ := borrow mp (le_of_not_gt hn)
    let y : Fin M := ⟨n%M,Nat.mod_lt n mp⟩
    obtain ⟨f, hf, ef⟩ := route_row hw (show 0 < B by unfold B; omega) r y (fun i => (hr y i).2.1) Q
    have hfW : Rep W w (∑ i, f i) := by
      refine ⟨f,fun i => Or.inr ⟨lt_of_lt_of_le (hr y i).1 (hf i).1,?_,y,i,(hf i).2⟩,rfl⟩
      exact U.E.closed ((hf i).2.1.of_dvd hd) (hr y i).2.2
    have rest : Rep W t (a y) :=
      (ha y).restrict fun _ _ b => Or.inl ⟨lt_of_le_of_lt b.1 hm,b.2⟩
    have eq : (∑ i, f i) + a y = n := by
      have er' := er y
      change (∑ i, r y i) + a y = M+n%M at er'
      omega
    rw [← size]
    exact eq ▸ hfW.add rest
  let V : Stage q T := ⟨U.E,W,N,hw0,cover⟩
  have ext : Extends U V := by
    apply extends_of U V (lt_of_lt_of_le hm nlarge) _ (dvd_refl _) (Set.Subset.rfl)
    · rintro x (b|b)
      · exact Or.inl b.2
      · exact Or.inr b.2.1
    · intro x hx
      have xlt : x < M := by omega
      change x ∈ W ↔ _
      simp [W,xlt,not_lt.mpr hx]
  refine ⟨V,ext,?_⟩
  intro f hf he
  have matchable (i : Fin h) : ∃ tag, Match hw B r (f i) tag := by
    rcases hf i with g | ⟨_,_,y,j,g⟩
    · exact ⟨none,g.1⟩
    · exact ⟨some (y,j),g⟩
  choose tags htags using matchable
  refine ⟨?_,force_row mp hw (by unfold B; omega) r f tags htags he⟩
  rw [he]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)

/-- Add a gap even before any deletion. With q+T required slots, a sum with
fewer terms cannot supply an entire row. -/
lemma exact_stage (U : Stage q T) (hq : 3 ≤ q) :
    ∃ V : Stage q T, Extends U V ∧ ¬ Rep V.W (q+T-1) V.H := by
  have wider : ∀ n, ∃ r : Fin (q+T) → ℕ, (∀ i, r i ∈ U.E.O) ∧ (∑ i, r i) ≡ n [MOD U.E.D] := by
    intro n
    obtain ⟨r,hr,he⟩ := U.E.cover n
    have p : Rep U.E.O q (∑ i, r i) := ⟨r,hr,rfl⟩
    obtain ⟨g,hg,eg⟩ := p.pad U.E.zero T
    exact ⟨g,hg,eg ▸ he⟩
  let E : Alphabet (q+T) := ⟨U.E.D,U.E.pos,U.E.O,U.E.zero,U.E.closed,wider⟩
  obtain ⟨M,hm,hd,lift⟩ := E.scale (by omega) U.H 0
  choose r hr er using (fun y : Fin M => lift _ y.isLt 0 le_rfl)
  obtain ⟨V,ext,forceRow⟩ := realize_rows U (h := q+T-1) (t := 0) hm hd (by omega : 0 < q+T)
    rfl r (fun _ => 0) hr er (fun _ => ⟨fun _ => 0,fun i => Fin.elim0 i,by simp⟩)
  refine ⟨V,ext,?_⟩
  rintro ⟨f,hf,he⟩
  obtain ⟨_,_,u,hu,_⟩ := forceRow f hf he
  have := Fintype.card_le_of_injective u hu
  simp only [Fintype.card_fin] at this
  omega

/-- Protect one existing mark at a new target. The construction routes exactly q
non-mark slots and pads the T remaining slots with marks and zeroes. -/
lemma protect (U : Stage q T) (hq : 3 ≤ q)
    (b : ℕ) (hb : Tagged U b) (s : ℕ) (hs : s + q/(T+1) < q) :
    ∃ V : Stage q T, Extends U V ∧ ¬ Rep (V.W \ {b}) (q+s) V.H := by
  obtain ⟨ble,bmem,X,hX,eb,dx,sp,so⟩ := hb
  let P := base q T
  have hp : 0 < P := base_pos q T
  have hq' : 0 < q := by omega
  obtain ⟨M,hM,hd,lift⟩ := U.E.scale hq U.H (T*b)
  have hm : 0 < M := by omega
  have shift (y : Fin M) : ∃ t : Fin (T+1),
      #{j : Fin q | digit P ((M-y.val+t.val*b)/X) j.val < q} ≤ q/(T+1) := by
    rw [eb]
    exact good_shift (C := q+1) le_rfl rfl hX _
  choose t ht using shift
  have rows (y : Fin M) : ∃ r : Fin q → ℕ, (∀ i, U.H < r i ∧ r i < M ∧ r i ∈ U.E.O) ∧
      (∑ i, r i) + (t y).val*b = M+y.val :=
    lift y.val y.isLt _ (Nat.mul_le_mul_right b (Nat.le_of_lt_succ (t y).isLt))
  choose r hr er using rows
  let a (y : Fin M) := (t y).val * b
  have rest (y : Fin M) : Rep {x | x ≤ U.H ∧ x ∈ U.W} T (a y) := by
    have p : b ∈ {x | x ≤ U.H ∧ x ∈ U.W} := ⟨ble,bmem⟩
    have pad := (repeatRep p (t y).val).pad ⟨Nat.zero_le _,U.zero⟩ (T-(t y).val)
    rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ (t y).isLt)] at pad
  obtain ⟨V,ext,forceRow⟩ := realize_rows U (h := q+s) hM hd hq' rfl r a hr er rest
  refine ⟨V,ext,?_⟩
  rintro ⟨f,hf,he⟩
  obtain ⟨total,y,u,hu,eu⟩ := forceRow f (fun i => (hf i).1) he
  obtain ⟨w,hwc,ew⟩ := row_remainder f u hu total eu
  have sparse (i) (_ : i ∈ w) : Sparse P X q (f i) := by
    have old : Tagged U b := ⟨ble,bmem,X,hX,eb,dx,sp,so⟩
    obtain ⟨_,_,X',_,eb',_,sp',_⟩ := ext.tags b old
    have eq : X' = X := by
      have e := eb'.symm.trans eb
      exact Nat.eq_of_mul_eq_mul_right (word_pos (by omega) (by omega)) e
    subst X'
    exact sp' _ (hf i).1 (hf i).2
  have mod := (residual_congr y.isLt (er y) ew).of_dvd (dx.trans hd)
  exact sparse_obstruction hp hX w f sparse (by rw [hwc]; exact hs) mod (ht y)

/-! ## Diagonalization

At step m protect the already marked number (Nat.unpair m).2 if there
is one, then introduce a new mark and enforce a gap at order q+T−1.
A fixed mark is requested unboundedly often. -/

lemma advance (U : Stage q T) (hq : 3 ≤ q) (hT : 0 < T)
    (s : ℕ) (hs : s + q/(T+1) < q) (a : ℕ) :
    ∃ V : Stage q T, Extends U V ∧ (∃ b > U.H, Tagged V b) ∧
      (Tagged U a → ∃ n, U.H < n ∧ n ≤ V.H ∧ ¬ Rep (V.W \ {a}) (q+s) n) := by
  by_cases ha : Tagged U a
  · obtain ⟨Z,uz,hz⟩ := protect U hq a ha s hs
    obtain ⟨V,zv,b,hb,tag⟩ := introduce Z hq hT
    refine ⟨V,uz.trans zv,⟨b,uz.grow.trans hb,tag⟩,fun _ =>
      ⟨Z.H,uz.grow,zv.grow.le,fun rep => hz ?_⟩⟩
    exact rep.restrict fun x hx h => ⟨(zv.keep x hx).mp h.1,h.2⟩
  · obtain ⟨V,uv,hv⟩ := introduce U hq hT
    exact ⟨V,uv,hv,fun h => (ha h).elim⟩

lemma next_stage (U : Stage q T) (hq : 3 ≤ q) (hT : 0 < T)
    (s : ℕ) (hs : s + q/(T+1) < q) (a : ℕ) :
    ∃ V : Stage q T, Extends U V ∧ (∃ b > U.H, Tagged V b) ∧
      (∃ n, U.H < n ∧ n ≤ V.H ∧ ¬ Rep V.W (q+T-1) n) ∧
      (Tagged U a → ∃ n, U.H < n ∧ n ≤ V.H ∧ ¬ Rep (V.W \ {a}) (q+s) n) := by
  obtain ⟨Z,uz,⟨b,hb,tag⟩,gap⟩ := advance U hq hT s hs a
  obtain ⟨V,zv,noRep⟩ := exact_stage Z hq
  refine ⟨V,uz.trans zv,⟨b,hb,zv.tags b tag⟩,
    ⟨V.H,uz.grow.trans zv.grow,le_rfl,noRep⟩,?_⟩
  intro ha
  obtain ⟨n,lo,hi,h⟩ := gap ha
  refine ⟨n,lo,hi.trans zv.grow.le,fun r => h ?_⟩
  exact r.restrict fun x hx p => ⟨(zv.keep x (hx.trans hi)).mp p.1,p.2⟩

/-- The new lower-bound construction, with a free choice of T. -/
theorem construction (q T s : ℕ) (hq : 3 ≤ q) (hT : 0 < T)
    (hs : s + q/(T+1) < q) :
    ∃ A : Set ℕ, (∀ n, Rep A (q+T) n) ∧ ¬ Basis A (q+T-1) ∧
      ∀ L, ∃ b > L, b ∈ A ∧ ∀ N, ∃ n ≥ N, ¬ Rep (A \ {b}) (q+s) n := by
  choose next step fresh exactGap gap using
    (fun (i : ℕ) (U : Stage q T) => next_stage U hq hT s hs i.unpair.2)
  let F : ℕ → Stage q T := Nat.rec (start q T hq) next
  have ext (i : ℕ) : Extends (F i) (F (i+1)) := step i (F i)
  have large (i : ℕ) : i ≤ (F i).H := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact lt_of_le_of_lt ih (ext i).grow
  have later {i j : ℕ} (hij : i ≤ j) : i = j ∨ Extends (F i) (F j) := by
    induction j, hij using Nat.le_induction with
    | base => exact Or.inl rfl
    | succ j _ ih =>
      rcases ih with e | u
      · subst j; exact Or.inr (ext i)
      · exact Or.inr (u.trans (ext j))
  let A : Set ℕ := {x | ∃ i, x ≤ (F i).H ∧ x ∈ (F i).W}
  have frozen (j x : ℕ) (hx : x ≤ (F j).H) : x ∈ A ↔ x ∈ (F j).W := by
    refine ⟨?_,fun h => ⟨j,hx,h⟩⟩
    rintro ⟨i,hi,hm⟩
    rcases le_total i j with h | h
    · rcases later h with rfl | e
      · exact hm
      · exact (e.keep x hi).mpr hm
    · rcases later h with rfl | e
      · exact hm
      · exact (e.keep x hx).mp hm
  refine ⟨A,fun n => ((F n).cover n).restrict (fun x h => (frozen n x (h.trans (large n))).mpr),?_,?_⟩
  · rintro ⟨N,hN⟩
    obtain ⟨n,hn,hi,h⟩ := exactGap N (F N)
    change n ≤ (F (N+1)).H at hi
    exact h ((hN n ((large N).trans hn.le)).restrict
      fun x hx => (frozen (N+1) x (hx.trans hi)).mp)
  intro L
  obtain ⟨b,hb,tag⟩ := fresh L (F L)
  change Tagged (F (L+1)) b at tag
  refine ⟨b,lt_of_le_of_lt (large L) hb,⟨L+1,tag.1,tag.2.1⟩,?_⟩
  intro N
  let m := Nat.pair (N+L+1) b
  have ml : N+L+1 ≤ m := Nat.left_le_pair ..
  have want : m.unpair.2 = b := by simp [m]
  have hm : Tagged (F m) b := by
    rcases later (show L+1 ≤ m by omega) with eq | e
    · rwa [← eq]
    · exact e.tags b tag
  have g := gap m (F m)
  rw [want] at g
  obtain ⟨n,hn,le,miss⟩ := g hm
  change n ≤ (F (m+1)).H at le
  refine ⟨n,(show N ≤ m by omega).trans ((large m).trans hn.le),fun rep => miss ?_⟩
  exact rep.restrict fun x h hx => ⟨(frozen (m+1) x (h.trans le)).mp hx.1,hx.2⟩

theorem lower (q T : ℕ) (hq : 3 ≤ q) (hT : 0 < T) :
    2*q - q/(T+1) ≤ S (q+T) := by
  let s := q - q/(T+1) - 1
  have hsmall := Nat.div_lt_self (show 0 < q by omega) (show 1 < T+1 by omega)
  obtain ⟨A,all,_,bad⟩ := construction q T s hq hT (by unfold s; omega)
  have finite := S_spec (q+T) A ⟨0, fun n _ => all n⟩
  obtain ⟨L,hL⟩ := finite.bddAbove
  obtain ⟨b,hb,hmem,miss⟩ := bad L
  by_contra! fail
  apply hb.not_ge
  apply hL
  refine ⟨hmem,fun h => ?_⟩
  obtain ⟨N,cover⟩ := h.promote (show S (q+T) ≤ q+s by unfold s; omega)
  obtain ⟨n,hn,notrep⟩ := miss N
  exact notrep (cover n hn)

/-- The witness also works with the older convention that counts only regular
deletions. It has least order k and arbitrarily large marks whose deletion
leaves a basis of finite order, but no order below the lower bound works. -/
theorem exact_witness (k : ℕ) (hk : 9 ≤ k) :
    ∃ A : Set ℕ, (∀ n, Rep A k n) ∧ (∀ j < k, ¬ Basis A j) ∧
      ∀ L, ∃ b > L, b ∈ A ∧ Basis (A \ {b}) (2*k) ∧
        ∀ j < 2*(k-k.sqrt) - (k-k.sqrt)/(k.sqrt+1), ¬ Basis (A \ {b}) j := by
  let q := k - k.sqrt
  let s := q - q/(k.sqrt+1) - 1
  have shp : 3 ≤ k.sqrt := Nat.le_sqrt.mpr hk
  have wide : k.sqrt+3 ≤ k := by nlinarith [Nat.sqrt_le k]
  have hq : 3 ≤ q := by unfold q; omega
  have hdiv := Nat.div_lt_self (show 0 < q by omega) (show 1 < k.sqrt+1 by omega)
  obtain ⟨A,all,least,bad⟩ := construction q k.sqrt s hq (by omega) (by unfold s; omega)
  have hkq : q+k.sqrt = k := by unfold q; omega
  rw [hkq] at all least
  refine ⟨A,all,fun j hj p => least (p.promote (by omega)),?_⟩
  obtain ⟨R,hR⟩ := (upper k A ⟨0,fun n _ => all n⟩).bddAbove
  intro L
  obtain ⟨b,hb,mem,gap⟩ := bad (max L R)
  refine ⟨b,by omega,mem,?_,?_⟩
  · by_contra fail
    exact (show R < b by omega).not_ge (hR (show b ∈ {a | a ∈ A ∧
      ¬ Basis (A \ {a}) (2*k)} from ⟨mem,fail⟩))
  · intro j hj p
    change j < 2*q - q/(k.sqrt+1) at hj
    obtain ⟨N,hN⟩ := p.promote (show j ≤ q+s by unfold s; omega)
    obtain ⟨n,hn,miss⟩ := gap N
    exact miss (hN n hn)

/-- The finite bounds. T is the integer square root and q = k − T. -/
theorem bounds (k : ℕ) (hk : 9 ≤ k) :
    2*(k-k.sqrt) - (k-k.sqrt)/(k.sqrt+1) ≤ S k ∧ S k ≤ 2*k := by
  have h : 3 ≤ k.sqrt := Nat.le_sqrt.mpr hk
  have hq : 3 ≤ k-k.sqrt := by
    have hd : k.sqrt + 3 ≤ k := by nlinarith [Nat.sqrt_le k]
    omega
  have e := lower (k-k.sqrt) k.sqrt hq (by omega)
  rw [Nat.sub_add_cancel (by omega : k.sqrt ≤ k)] at e
  exact ⟨e,S_le k⟩

theorem deficit (k : ℕ) (hk : 9 ≤ k) : 2*k ≤ S k + 3*k.sqrt := by
  have small : (k-k.sqrt)/(k.sqrt+1) < k.sqrt + 1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_sqrt k)
  have := (bounds k hk).1
  omega

/-- The leading coefficient is 2 for the typical deletion function on ℕ. -/
theorem asymptotic :
    Filter.Tendsto (fun k : ℕ => (S k : ℝ) / (k : ℝ)) Filter.atTop (nhds 2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (3/ε)
  refine ⟨max 9 (m*m),fun k hk => ?_⟩
  have h9 := le_trans (le_max_left _ _) hk
  have hsq : m ≤ k.sqrt := Nat.le_sqrt.mpr (le_trans (le_max_right _ _) hk)
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have sp : (0:ℝ) < k.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr (show 0 < k by omega)
  have hu : (S k : ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast S_le k
  have hl : 2*(k:ℝ) ≤ (S k : ℝ) + 3*(k.sqrt:ℝ) := by exact_mod_cast deficit k h9
  have hlo : 3 < (k.sqrt:ℝ)*ε :=
    (div_lt_iff₀ hε).mp (lt_of_lt_of_le hm (by exact_mod_cast hsq))
  have sq : (k.sqrt:ℝ)*k.sqrt ≤ (k:ℝ) := by exact_mod_cast Nat.sqrt_le k
  have err : 3*(k.sqrt:ℝ) < ε*k := by
    calc
      _ < (k.sqrt:ℝ)*ε*k.sqrt := mul_lt_mul_of_pos_right hlo sp
      _ = ε*((k.sqrt:ℝ)*k.sqrt) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left sq hε.le
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ kp]
    linarith
  · have : (S k : ℝ)/k ≤ 2 := (div_le_iff₀ kp).mpr hu
    linarith

end
end Grekos

#print axioms Grekos.S_le_iff
#print axioms Grekos.construction
#print axioms Grekos.exact_witness
#print axioms Grekos.bounds
#print axioms Grekos.asymptotic

