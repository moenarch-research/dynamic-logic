/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DynamicLogic.Semantics
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Tauto

/-!
# Valid laws of propositional dynamic logic

The axioms of Segerberg are valid. The two axioms for iteration, the unfolding law and the induction
axiom, together say exactly that iteration is the reflexive transitive closure. Because of
iteration, PDL is not compact.

## Main statements

* `DynamicLogic.valid_box_imp`, `DynamicLogic.valid_box_seq`, `DynamicLogic.valid_box_choice`,
  `DynamicLogic.valid_box_test`, `DynamicLogic.valid_box_star`, `DynamicLogic.valid_induction`:
  Segerberg's axioms.
* `DynamicLogic.eq_reflTransGen_iff`: a relation satisfies the unfolding law and the induction axiom
  for `R` if and only if it is the reflexive transitive closure of `R`.
* `DynamicLogic.not_compact`: an unsatisfiable set of formulas all of whose finite subsets are
  satisfiable.

## References

* D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, 2000, chapter 5 and section 8.3
* K. Segerberg, *A completeness theorem in the modal logic of programs*, 1977
-/

@[expose] public section

universe u v w

namespace DynamicLogic

open Formula Program

variable {Act : Type u} {Atom : Type v} (α β : Program Act Atom) (φ ψ : Formula Act Atom)

/-! ### Segerberg's axioms -/

/-- `[α] (φ → ψ) → ([α] φ → [α] ψ)`. -/
theorem valid_box_imp : Valid.{u, v, w} (.imp (.box α (.imp φ ψ)) (.imp (.box α φ) (.box α ψ))) :=
  fun _ _ s => by simp only [holds_imp, holds_box]; exact fun h h' t ht => h t ht (h' t ht)

/-- `[α] (φ ∧ ψ) ↔ [α] φ ∧ [α] ψ`. Often listed as an axiom, but derivable from the others; see
`DynamicLogic.Provable.box_conj`. -/
theorem valid_box_conj :
    Valid.{u, v, w} (.iff (.box α (φ.conj ψ)) (conj (.box α φ) (.box α ψ))) :=
  fun _ _ s => by simp only [holds_iff, holds_conj, holds_box, forall_and]

/-- `[α ; β] φ ↔ [α] [β] φ`. -/
theorem valid_box_seq : Valid.{u, v, w} (.iff (.box (.seq α β) φ) (.box α (.box β φ))) :=
  fun _ _ s => by
    simp only [holds_iff, holds_box, rel_seq]
    exact ⟨fun h u hu t ht => h t ⟨u, hu, ht⟩, fun h t ⟨u, hu, ht⟩ => h u hu t ht⟩

/-- `[α ∪ β] φ ↔ [α] φ ∧ [β] φ`. -/
theorem valid_box_choice :
    Valid.{u, v, w} (.iff (.box (.choice α β) φ) (conj (.box α φ) (.box β φ))) :=
  fun _ _ s => by simp only [holds_iff, holds_conj, holds_box, rel_choice, or_imp, forall_and]

/-- `[ψ?] φ ↔ (ψ → φ)`. -/
theorem valid_box_test : Valid.{u, v, w} (.iff (.box (.test ψ) φ) (.imp ψ φ)) :=
  fun _ _ s => by
    simp only [holds_iff, holds_imp, holds_box, rel_test]
    exact ⟨fun h hs => h s ⟨rfl, hs⟩, fun h t ⟨hst, hs⟩ => hst ▸ h hs⟩

/-- The unfolding law `[α*] φ ↔ φ ∧ [α] [α*] φ`. -/
theorem valid_box_star :
    Valid.{u, v, w} (.iff (.box (.star α) φ) (conj φ (.box α (.box (.star α) φ)))) :=
  fun _ _ s => by
    simp only [holds_iff, holds_conj, holds_box, rel_star]
    refine ⟨fun h => ⟨h s .refl, fun u hu t ht => h t (.head hu ht)⟩, fun ⟨hs, h⟩ t ht => ?_⟩
    rcases ht.cases_head with rfl | ⟨u, hu, ht⟩
    exacts [hs, h u hu t ht]

/-- The induction axiom `φ ∧ [α*] (φ → [α] φ) → [α*] φ`. -/
theorem valid_induction : Valid.{u, v, w}
    (.imp (φ.conj (.box (.star α) (.imp φ (.box α φ)))) (.box (.star α) φ)) :=
  fun _ _ s => by
    simp only [holds_imp, holds_conj, holds_box, rel_star]
    intro ⟨hs, h⟩ t ht
    induction ht with
    | refl => exact hs
    | tail hst htu ih => exact h _ hst ih _ htu

/-! ### Iteration is determined by its axioms -/

/-- Write `[R] P` for "`P` holds at all `R`-successors". A relation `S` satisfies the unfolding law
`[S] P ↔ P ∧ [R] [S] P` and the induction axiom `P ∧ [S] (P → [R] P) → [S] P` for all properties `P`
if and only if it is the reflexive transitive closure of `R`. -/
theorem eq_reflTransGen_iff {State : Type*} {R S : State → State → Prop} :
    ((∀ (P : State → Prop) (s : State),
        (∀ t, S s t → P t) ↔ P s ∧ ∀ u, R s u → ∀ t, S u t → P t) ∧
      ∀ (P : State → Prop) (s : State),
        (P s ∧ ∀ t, S s t → P t → ∀ u, R t u → P u) → ∀ t, S s t → P t) ↔
    S = Relation.ReflTransGen R := by
  constructor
  · rintro ⟨hmix, hind⟩
    funext s t
    refine propext ⟨?_, fun h => ?_⟩
    · exact hind (Relation.ReflTransGen R s) s ⟨.refl, fun t _ h u hu => h.tail hu⟩ t
    · induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact ((hmix (S t) t).mp fun _ h => h).1
      | @head s u hsu _ ih => exact ((hmix (S s) s).mp fun _ h => h).2 u hsu t ih
  · rintro rfl
    refine ⟨fun P s => ⟨fun h => ⟨h s .refl, fun u hu t ht => h t (.head hu ht)⟩, ?_⟩, ?_⟩
    · rintro ⟨hs, h⟩ t ht
      rcases ht.cases_head with rfl | ⟨u, hu, ht⟩
      exacts [hs, h u hu t ht]
    · rintro P s ⟨hs, h⟩ t ht
      induction ht with
      | refl => exact hs
      | tail hst htu ih => exact h _ hst ih _ htu

/-! ### Laws of programs -/

section Programs

variable {State : Type w} (M : Model State Act Atom) (γ : Program Act Atom)

/-- Composition is associative. -/
theorem rel_seq_assoc : Rel M (.seq (.seq α β) γ) = Rel M (.seq α (.seq β γ)) := by
  funext s t
  simp only [rel_seq, eq_iff_iff]
  exact ⟨fun ⟨u, ⟨x, h, h'⟩, h''⟩ => ⟨x, h, u, h', h''⟩, fun ⟨x, h, u, h', h''⟩ =>
    ⟨u, ⟨x, h, h'⟩, h''⟩⟩

/-- Doing nothing first changes nothing. -/
theorem rel_skip_seq : Rel M (.seq skip α) = Rel M α := by
  funext s t; simp

/-- Doing nothing afterwards changes nothing. -/
theorem rel_seq_skip : Rel M (.seq α skip) = Rel M α := by
  funext s t; simp

/-- The program without runs adds nothing to a choice. -/
theorem rel_abort_choice : Rel M (.choice abort α) = Rel M α := by
  funext s t; simp

/-- Whatever comes after a failure is irrelevant. -/
theorem rel_abort_seq : Rel M (.seq abort α) = Rel M abort := by
  funext s t; simp

/-- Composition distributes over a choice in the first place. -/
theorem rel_choice_seq :
    Rel M (.seq (.choice α β) γ) = Rel M (.choice (.seq α γ) (.seq β γ)) := by
  funext s t; simp [or_and_right, exists_or]

/-- Composition distributes over a choice in the second place. -/
theorem rel_seq_choice :
    Rel M (.seq α (.choice β γ)) = Rel M (.choice (.seq α β) (.seq α γ)) := by
  funext s t; simp [and_or_left, exists_or]

/-- `α* = skip ∪ (α ; α*)`. -/
theorem rel_star_unfold : Rel M (.star α) = Rel M (.choice skip (.seq α (.star α))) := by
  funext s t
  simp only [rel_choice, rel_skip, rel_seq, rel_star, eq_iff_iff]
  exact Relation.ReflTransGen.cases_head_iff

/-- Iterating an iteration is the same as iterating once. -/
theorem rel_star_star : Rel M (.star (.star α)) = Rel M (.star α) := by
  have h : Rel M (.star α) = Relation.ReflTransGen (Rel M α) := by rw [Rel]
  rw [Rel, h]
  exact Relation.reflTransGen_eq_self

/-- Iterating a test does nothing. -/
theorem rel_star_test : Rel M (.star (.test φ)) = Rel M skip := by
  funext s t
  rw [rel_star, rel_skip, eq_iff_iff]
  refine ⟨fun h => ?_, fun h => h ▸ .refl⟩
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (rel_test.mp h).1

end Programs

/-! ### Failure of compactness -/

/-- Some state of some model with states in `Type w` satisfies all formulas in `Γ`. -/
def Satisfiable (Γ : Set (Formula Act Atom)) : Prop :=
  ∃ (State : Type w) (M : Model State Act Atom) (s : State), ∀ φ ∈ Γ, Holds M φ s

/-- `[a] … [a] p` with `n` boxes. -/
def boxPow (a : Act) (p : Atom) (n : ℕ) : Formula Act Atom := (Formula.box (.act a))^[n] (.atom p)

/-- PDL is not compact. The formulas `p`, `[a] p`, `[a] [a] p` and so on, together with `¬[a*] p`,
are not satisfiable, but any finite number of them is. So no finitary proof system for PDL is
complete for consequence at a state from infinite sets of premises. -/
theorem not_compact (a : Act) (p : Atom) :
    let Γ : Set (Formula Act Atom) :=
      insert (neg (.box (.star (.act a)) (.atom p))) (Set.range (boxPow a p))
    ¬ Satisfiable.{u, v, w} Γ ∧ ∀ Δ ⊆ Γ, Δ.Finite → Satisfiable.{u, v, 0} Δ := by
  intro Γ
  have hsucc : ∀ {State : Type w} {M : Model State Act Atom} {s : State} {n : ℕ},
      Holds M (boxPow a p (n + 1)) s ↔ ∀ t, M.rel a s t → Holds M (boxPow a p n) t := by
    intro State M s n
    rw [boxPow, Function.iterate_succ_apply', holds_box]
    simp only [rel_act, boxPow]
  constructor
  · rintro ⟨State, M, s, h⟩
    refine holds_neg.mp (h _ (.inl rfl)) (holds_box.mpr fun t ht => ?_)
    have hall : ∀ n, Holds M (boxPow a p n) s := fun n => h _ (.inr ⟨n, rfl⟩)
    clear h
    induction rel_star.mp ht using Relation.ReflTransGen.head_induction_on with
    | refl => exact hall 0
    | head hsu hut ih =>
      exact ih (rel_star.mpr hut) fun n => hsucc.mp (hall (n + 1)) _ (rel_act.mp hsu)
  · intro Δ hΔ hfin
    -- count upwards; `p` holds below a bound for the numbers of boxes that occur
    obtain ⟨N, hN⟩ : ∃ N, ∀ n, boxPow a p n ∈ Δ → n < N := by
      have hinj : Function.Injective (boxPow a p : ℕ → Formula Act Atom) := by
        intro m
        induction m with
        | zero =>
          rintro (_ | n) h
          · rfl
          · rw [boxPow, boxPow, Function.iterate_succ_apply'] at h
            simp at h
        | succ m ih =>
          rintro (_ | n) h
          · rw [boxPow, boxPow, Function.iterate_succ_apply'] at h
            simp at h
          · rw [boxPow, boxPow, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
            exact congrArg _ (ih (Formula.box.inj h).2)
      obtain ⟨N, hN⟩ := (hfin.preimage hinj.injOn).bddAbove
      exact ⟨N + 1, fun n hn => Nat.lt_succ_of_le (hN hn)⟩
    let M : Model ℕ Act Atom := ⟨fun _ m n => n = m + 1, fun n => {_q | n < N}⟩
    have hpow : ∀ n m, Holds M (boxPow a p n) m ↔ m + n < N := by
      intro n
      induction n with
      | zero => exact fun m => holds_atom
      | succ n ih =>
        intro m
        rw [boxPow, Function.iterate_succ_apply', holds_box]
        simp only [rel_act]
        constructor
        · intro h
          have := (ih (m + 1)).mp (h (m + 1) rfl)
          omega
        · rintro h t (rfl : t = m + 1)
          exact (ih _).mpr (by omega)
    refine ⟨ℕ, M, 0, fun φ hφ => ?_⟩
    rcases hΔ hφ with rfl | ⟨n, rfl⟩
    · have hreach : ∀ n : ℕ, Relation.ReflTransGen (Rel M (.act a)) 0 n := fun n => by
        induction n with
        | zero => exact .refl
        | succ n ih => exact ih.tail (rel_act.mpr rfl)
      refine holds_neg.mpr fun h => ?_
      exact absurd (holds_atom.mp (holds_box.mp h N (rel_star.mpr (hreach N)))) (lt_irrefl N)
    · exact (hpow n 0).mpr (by have := hN n hφ; omega)

end DynamicLogic
