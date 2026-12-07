namespace Pebbles

universe v u

structure Voc where
  Rel : Type v
  ar : Rel → Nat

inductive Formula (σ : Voc.{v}) (k : Nat) : Type v where
  | rel (R : σ.Rel) (t : Fin (σ.ar R) → Fin k) : Formula σ k
  | eq (i j : Fin k) : Formula σ k
  | fls : Formula σ k
  | and (φ ψ : Formula σ k) : Formula σ k
  | or (φ ψ : Formula σ k) : Formula σ k
  | imp (φ ψ : Formula σ k) : Formula σ k
  | ex (i : Fin k) (φ : Formula σ k) : Formula σ k
  | all (i : Fin k) (φ : Formula σ k) : Formula σ k

def upd {k : Nat} {D : Type u} (a : Fin k → D) (i : Fin k) (c : D) : Fin k → D :=
  fun j => if j = i then c else a j

def ins {k : Nat} (i : Fin k) (S : Fin k → Prop) : Fin k → Prop :=
  fun j => j = i ∨ S j

namespace Formula

variable {σ : Voc.{v}} {k : Nat}

def RankLE : Formula σ k → Nat → Prop
  | .rel _ _, _ => True
  | .eq _ _, _ => True
  | .fls, _ => True
  | .and φ ψ, n => φ.RankLE n ∧ ψ.RankLE n
  | .or φ ψ, n => φ.RankLE n ∧ ψ.RankLE n
  | .imp φ ψ, n => φ.RankLE n ∧ ψ.RankLE n
  | .ex _ φ, n => ∃ m, n = m + 1 ∧ φ.RankLE m
  | .all _ φ, n => ∃ m, n = m + 1 ∧ φ.RankLE m

def FVIn : Formula σ k → (Fin k → Prop) → Prop
  | .rel _ t, S => ∀ j, S (t j)
  | .eq i j, S => S i ∧ S j
  | .fls, _ => True
  | .and φ ψ, S => φ.FVIn S ∧ ψ.FVIn S
  | .or φ ψ, S => φ.FVIn S ∧ ψ.FVIn S
  | .imp φ ψ, S => φ.FVIn S ∧ ψ.FVIn S
  | .ex i φ, S => φ.FVIn (ins i S)
  | .all i φ, S => φ.FVIn (ins i S)

theorem RankLE.mono (φ : Formula σ k) :
    ∀ {m n : Nat}, m ≤ n → φ.RankLE m → φ.RankLE n := by
  induction φ with
  | rel R t => intro m n _ _; exact True.intro
  | eq i j => intro m n _ _; exact True.intro
  | fls => intro m n _ _; exact True.intro
  | and φ ψ ih1 ih2 => intro m n hmn h; exact ⟨ih1 hmn h.1, ih2 hmn h.2⟩
  | or φ ψ ih1 ih2 => intro m n hmn h; exact ⟨ih1 hmn h.1, ih2 hmn h.2⟩
  | imp φ ψ ih1 ih2 => intro m n hmn h; exact ⟨ih1 hmn h.1, ih2 hmn h.2⟩
  | ex i φ ih =>
    intro m n hmn h
    obtain ⟨r, rfl, h⟩ := h
    exact ⟨n - 1, by omega, ih (by omega) h⟩
  | all i φ ih =>
    intro m n hmn h
    obtain ⟨r, rfl, h⟩ := h
    exact ⟨n - 1, by omega, ih (by omega) h⟩

def BoundLE : Formula σ k → Nat → Nat → Prop
  | .rel _ _, _, _ => True
  | .eq _ _, _, _ => True
  | .fls, _, _ => True
  | .and φ ψ, p, n => φ.BoundLE p n ∧ ψ.BoundLE p n
  | .or φ ψ, p, n => φ.BoundLE p n ∧ ψ.BoundLE p n
  | .imp φ ψ, p, n => ∃ q, p = q + 1 ∧ φ.BoundLE q n ∧ ψ.BoundLE q n
  | .ex _ φ, p, n => ∃ m, n = m + 1 ∧ φ.BoundLE p m
  | .all _ φ, p, n => ∃ m, n = m + 1 ∧ φ.BoundLE p m

theorem BoundLE.rank (φ : Formula σ k) : ∀ {p n : Nat}, φ.BoundLE p n → φ.RankLE n := by
  induction φ with
  | rel R t => intro p n _; exact True.intro
  | eq i j => intro p n _; exact True.intro
  | fls => intro p n _; exact True.intro
  | and φ ψ ih1 ih2 => intro p n h; exact ⟨ih1 h.1, ih2 h.2⟩
  | or φ ψ ih1 ih2 => intro p n h; exact ⟨ih1 h.1, ih2 h.2⟩
  | imp φ ψ ih1 ih2 =>
    intro p n h
    obtain ⟨q, _, h1, h2⟩ := h
    exact ⟨ih1 h1, ih2 h2⟩
  | ex i φ ih =>
    intro p n h
    obtain ⟨m, e, h⟩ := h
    exact ⟨m, e, ih h⟩
  | all i φ ih =>
    intro p n h
    obtain ⟨m, e, h⟩ := h
    exact ⟨m, e, ih h⟩

theorem BoundLE.mono (φ : Formula σ k) :
    ∀ {p p' n : Nat}, p ≤ p' → φ.BoundLE p n → φ.BoundLE p' n := by
  induction φ with
  | rel R t => intro p p' n _ _; exact True.intro
  | eq i j => intro p p' n _ _; exact True.intro
  | fls => intro p p' n _ _; exact True.intro
  | and φ ψ ih1 ih2 => intro p p' n hp h; exact ⟨ih1 hp h.1, ih2 hp h.2⟩
  | or φ ψ ih1 ih2 => intro p p' n hp h; exact ⟨ih1 hp h.1, ih2 hp h.2⟩
  | imp φ ψ ih1 ih2 =>
    intro p p' n hp h
    obtain ⟨q, rfl, h1, h2⟩ := h
    exact ⟨p' - 1, by omega, ih1 (by omega) h1, ih2 (by omega) h2⟩
  | ex i φ ih =>
    intro p p' n hp h
    obtain ⟨m, e, h⟩ := h
    exact ⟨m, e, ih hp h⟩
  | all i φ ih =>
    intro p p' n hp h
    obtain ⟨m, e, h⟩ := h
    exact ⟨m, e, ih hp h⟩

theorem exists_bound (φ : Formula σ k) : ∀ {n : Nat}, φ.RankLE n → ∃ p, φ.BoundLE p n := by
  induction φ with
  | rel R t => intro n _; exact ⟨0, True.intro⟩
  | eq i j => intro n _; exact ⟨0, True.intro⟩
  | fls => intro n _; exact ⟨0, True.intro⟩
  | and φ ψ ih1 ih2 =>
    intro n h
    obtain ⟨p1, h1⟩ := ih1 h.1
    obtain ⟨p2, h2⟩ := ih2 h.2
    exact ⟨max p1 p2, BoundLE.mono φ (Nat.le_max_left p1 p2) h1,
      BoundLE.mono ψ (Nat.le_max_right p1 p2) h2⟩
  | or φ ψ ih1 ih2 =>
    intro n h
    obtain ⟨p1, h1⟩ := ih1 h.1
    obtain ⟨p2, h2⟩ := ih2 h.2
    exact ⟨max p1 p2, BoundLE.mono φ (Nat.le_max_left p1 p2) h1,
      BoundLE.mono ψ (Nat.le_max_right p1 p2) h2⟩
  | imp φ ψ ih1 ih2 =>
    intro n h
    obtain ⟨p1, h1⟩ := ih1 h.1
    obtain ⟨p2, h2⟩ := ih2 h.2
    exact ⟨max p1 p2 + 1, max p1 p2, rfl, BoundLE.mono φ (Nat.le_max_left p1 p2) h1,
      BoundLE.mono ψ (Nat.le_max_right p1 p2) h2⟩
  | ex i φ ih =>
    intro n h
    obtain ⟨m, e, h⟩ := h
    obtain ⟨p, hp⟩ := ih h
    exact ⟨p, m, e, hp⟩
  | all i φ ih =>
    intro n h
    obtain ⟨m, e, h⟩ := h
    obtain ⟨p, hp⟩ := ih h
    exact ⟨p, m, e, hp⟩

end Formula

variable {σ : Voc.{v}} {k : Nat}

theorem exists_rank {σ : Voc.{v}} {k : Nat} (φ : Formula σ k) : ∃ n, φ.RankLE n := by
  induction φ with
  | rel R t => exact ⟨0, True.intro⟩
  | eq i j => exact ⟨0, True.intro⟩
  | fls => exact ⟨0, True.intro⟩
  | and φ ψ ih1 ih2 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    exact ⟨max n1 n2, Formula.RankLE.mono φ (Nat.le_max_left n1 n2) h1,
      Formula.RankLE.mono ψ (Nat.le_max_right n1 n2) h2⟩
  | or φ ψ ih1 ih2 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    exact ⟨max n1 n2, Formula.RankLE.mono φ (Nat.le_max_left n1 n2) h1,
      Formula.RankLE.mono ψ (Nat.le_max_right n1 n2) h2⟩
  | imp φ ψ ih1 ih2 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    exact ⟨max n1 n2, Formula.RankLE.mono φ (Nat.le_max_left n1 n2) h1,
      Formula.RankLE.mono ψ (Nat.le_max_right n1 n2) h2⟩
  | ex i φ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, n, rfl, h⟩
  | all i φ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, n, rfl, h⟩

theorem fvIn_of_all (φ : Formula σ k) : ∀ (S : Fin k → Prop), (∀ j, S j) → φ.FVIn S := by
  induction φ with
  | rel R t => intro S h j; exact h _
  | eq i j => intro S h; exact ⟨h i, h j⟩
  | fls => intro S _; exact True.intro
  | and φ ψ ih1 ih2 => intro S h; exact ⟨ih1 S h, ih2 S h⟩
  | or φ ψ ih1 ih2 => intro S h; exact ⟨ih1 S h, ih2 S h⟩
  | imp φ ψ ih1 ih2 => intro S h; exact ⟨ih1 S h, ih2 S h⟩
  | ex i φ ih => intro S h; exact ih (ins i S) (fun j => Or.inr (h j))
  | all i φ ih => intro S h; exact ih (ins i S) (fun j => Or.inr (h j))

end Pebbles
