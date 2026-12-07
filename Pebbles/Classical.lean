import Pebbles.Corollaries

namespace Pebbles

universe v u

variable {σ : Voc.{v}} {k : Nat}

structure CStr (σ : Voc.{v}) where
  D : Type u
  default : D
  rel : (R : σ.Rel) → (Fin (σ.ar R) → D) → Prop

namespace Classical

def Sat (A : CStr.{v, u} σ) : Formula σ k → (Fin k → A.D) → Prop
  | .rel R t, a => A.rel R (fun j => a (t j))
  | .eq i j, a => a i = a j
  | .fls, _ => False
  | .and φ ψ, a => Sat A φ a ∧ Sat A ψ a
  | .or φ ψ, a => Sat A φ a ∨ Sat A ψ a
  | .imp φ ψ, a => Sat A φ a → Sat A ψ a
  | .ex i φ, a => ∃ c, Sat A φ (upd a i c)
  | .all i φ, a => ∀ c, Sat A φ (upd a i c)

abbrev oneWorld (A : CStr.{v, u} σ) : Model.{v, u} σ where
  W := PUnit.{u + 1}
  le := fun _ _ => True
  le_refl := fun _ => True.intro
  le_trans := fun _ _ => True.intro
  D := A.D
  dom := fun _ _ => True
  dom_mono := fun _ _ h => h
  dom_nonempty := fun _ => ⟨A.default, True.intro⟩
  eqv := fun _ c d => c = d
  eqv_refl := fun _ _ => rfl
  eqv_symm := fun h => h.symm
  eqv_trans := fun h1 h2 => h1.trans h2
  eqv_mono := fun _ _ _ h => h
  rel := fun R _ t => A.rel R t
  rel_mono := fun _ {_ _} _ _ h => h
  rel_congr := fun _ _ _ _ h r => (funext h : _ = _) ▸ r
  abn := fun _ => False
  abn_mono := fun _ h => h

theorem oneWorld_intuitionistic (A : CStr.{v, u} σ) : (oneWorld A).Intuitionistic := fun _ h => h

theorem forces_iff_sat (A : CStr.{v, u} σ) (φ : Formula σ k) :
    ∀ (w : PUnit.{u + 1}) (a : Fin k → A.D), Forces (oneWorld A) φ w a ↔ Sat A φ a := by
  induction φ with
  | rel R t => intro w a; exact Iff.rfl
  | eq i j => intro w a; exact Iff.rfl
  | fls => intro w a; exact Iff.rfl
  | and φ ψ ih1 ih2 =>
    intro w a
    show (Forces (oneWorld A) φ w a ∧ Forces (oneWorld A) ψ w a) ↔ (Sat A φ a ∧ Sat A ψ a)
    exact ⟨fun h => ⟨(ih1 w a).mp h.1, (ih2 w a).mp h.2⟩,
      fun h => ⟨(ih1 w a).mpr h.1, (ih2 w a).mpr h.2⟩⟩
  | or φ ψ ih1 ih2 =>
    intro w a
    show (Forces (oneWorld A) φ w a ∨ Forces (oneWorld A) ψ w a) ↔ (Sat A φ a ∨ Sat A ψ a)
    exact ⟨fun h => h.elim (fun x => Or.inl ((ih1 w a).mp x)) (fun x => Or.inr ((ih2 w a).mp x)),
      fun h => h.elim (fun x => Or.inl ((ih1 w a).mpr x)) (fun x => Or.inr ((ih2 w a).mpr x))⟩
  | imp φ ψ ih1 ih2 =>
    intro w a
    show (∀ w' : PUnit.{u + 1}, True → Forces (oneWorld A) φ w' a →
      Forces (oneWorld A) ψ w' a) ↔ (Sat A φ a → Sat A ψ a)
    exact ⟨fun h s => (ih2 w a).mp (h w True.intro ((ih1 w a).mpr s)),
      fun h w' _ s => (ih2 w' a).mpr (h ((ih1 w' a).mp s))⟩
  | ex i φ ih =>
    intro w a
    show (∃ c : A.D, True ∧ Forces (oneWorld A) φ w (upd a i c)) ↔ ∃ c, Sat A φ (upd a i c)
    exact ⟨fun ⟨c, _, h⟩ => ⟨c, (ih w _).mp h⟩, fun ⟨c, h⟩ => ⟨c, True.intro, (ih w _).mpr h⟩⟩
  | all i φ ih =>
    intro w a
    show (∀ w' : PUnit.{u + 1}, True → ∀ c : A.D, True →
      Forces (oneWorld A) φ w' (upd a i c)) ↔ ∀ c, Sat A φ (upd a i c)
    exact ⟨fun h c => (ih w _).mp (h w True.intro c True.intro),
      fun h w' _ c _ => (ih w' _).mpr (h c)⟩

def PIso (A B : CStr.{v, u} σ) (S : Fin k → Prop) (a : Fin k → A.D) (b : Fin k → B.D) : Prop :=
  (∀ i j, S i → S j → (a i = a j ↔ b i = b j)) ∧
  (∀ (R : σ.Rel) (t : Fin (σ.ar R) → Fin k), (∀ j, S (t j)) →
    (A.rel R (fun j => a (t j)) ↔ B.rel R (fun j => b (t j))))

def PWins (A B : CStr.{v, u} σ) : Nat → (Fin k → Prop) → (Fin k → A.D) → (Fin k → B.D) → Prop
  | 0, S, a, b => PIso A B S a b
  | n + 1, S, a, b => PIso A B S a b ∧ ∀ i,
      (∀ c, ∃ d, PWins A B n (ins i S) (upd a i c) (upd b i d)) ∧
      (∀ d, ∃ c, PWins A B n (ins i S) (upd a i c) (upd b i d))

theorem PWins.piso {A B : CStr.{v, u} σ} {n : Nat} {S : Fin k → Prop} {a : Fin k → A.D}
    {b : Fin k → B.D} (h : PWins A B n S a b) : PIso A B S a b := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

variable {A B : CStr.{v, u} σ}

theorem PWins.wins {n : Nat} {S : Fin k → Prop} {a : Fin k → A.D} {b : Fin k → B.D}
    (h : PWins A B n S a b) (p : Nat) :
    Wins p (oneWorld A) (oneWorld B) n S PUnit.unit a PUnit.unit b := by
  refine wins_of_backForth p (oneWorld A) (oneWorld B) (fun n S _ a _ b => PWins A B n S a b)
    (fun n S _ b _ a => PWins A B n S a b) ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    n S PUnit.unit a PUnit.unit b h
  · intro n S w a v b hz
    exact ⟨fun x => x, fun i j hi hj => (hz.piso.1 i j hi hj).mp,
      fun R t ht => (hz.piso.2 R t ht).mp⟩
  · intro n S w a v b hz v' _ _
    exact ⟨w, True.intro, hz, hz⟩
  · intro n S w a v b hz i c _
    obtain ⟨d, hd⟩ := (hz.2 i).1 c
    exact ⟨d, True.intro, hd⟩
  · intro n S w a v b hz i v' _ d _
    obtain ⟨c, hc⟩ := (hz.2 i).2 d
    exact ⟨w, c, True.intro, True.intro, hc⟩
  · intro n S v b w a hz
    exact ⟨fun x => x, fun i j hi hj => (hz.piso.1 i j hi hj).mpr,
      fun R t ht => (hz.piso.2 R t ht).mpr⟩
  · intro n S v b w a hz w' _ _
    exact ⟨v, True.intro, hz, hz⟩
  · intro n S v b w a hz i d _
    obtain ⟨c, hc⟩ := (hz.2 i).2 d
    exact ⟨c, True.intro, hc⟩
  · intro n S v b w a hz i w' _ c _
    obtain ⟨d, hd⟩ := (hz.2 i).1 c
    exact ⟨v, d, True.intro, True.intro, hd⟩

theorem presRank_symm {n : Nat} {S : Fin k → Prop} {w v : PUnit.{u + 1}} {a : Fin k → A.D}
    {b : Fin k → B.D} (h : PresRank (oneWorld A) (oneWorld B) n S w a v b) :
    PresRank (oneWorld B) (oneWorld A) n S v b w a := by
  intro φ hr hf hB
  apply _root_.Classical.byContradiction
  intro hA
  have hneg : Forces (oneWorld A) (.imp φ .fls) w a :=
    fun w' _ hφ => hA ((forces_iff_sat A φ w a).mpr ((forces_iff_sat A φ w' a).mp hφ))
  exact h (.imp φ .fls) ⟨hr, True.intro⟩ ⟨hf, True.intro⟩ hneg v True.intro hB

theorem presRank_iff_sat {n : Nat} {S : Fin k → Prop} {a : Fin k → A.D} {b : Fin k → B.D} :
    PresRank (oneWorld A) (oneWorld B) n S PUnit.unit a PUnit.unit b ↔
      ∀ φ : Formula σ k, φ.RankLE n → φ.FVIn S → (Sat A φ a ↔ Sat B φ b) :=
  ⟨fun h φ hr hf =>
      ⟨fun s => (forces_iff_sat B φ _ b).mp (h φ hr hf ((forces_iff_sat A φ _ a).mpr s)),
        fun s => (forces_iff_sat A φ _ a).mp
          (presRank_symm h φ hr hf ((forces_iff_sat B φ _ b).mpr s))⟩,
    fun h φ hr hf s =>
      (forces_iff_sat B φ _ b).mpr ((h φ hr hf).mp ((forces_iff_sat A φ _ a).mp s))⟩

theorem oneWorld_finite (l : List A.D) (hl : ∀ c, c ∈ l) : (oneWorld A).IsFinite :=
  ⟨⟨[PUnit.unit], fun _ => List.mem_cons_self⟩, ⟨l, hl⟩⟩

def PHom (A B : CStr.{v, u} σ) (S : Fin k → Prop) (a : Fin k → A.D) (b : Fin k → B.D) : Prop :=
  (∀ i j, S i → S j → a i = a j → b i = b j) ∧
  (∀ (R : σ.Rel) (t : Fin (σ.ar R) → Fin k), (∀ j, S (t j)) →
    A.rel R (fun j => a (t j)) → B.rel R (fun j => b (t j)))

def HWins (A B : CStr.{v, u} σ) : Nat → (Fin k → Prop) → (Fin k → A.D) → (Fin k → B.D) → Prop
  | 0, S, a, b => PHom A B S a b
  | n + 1, S, a, b => PHom A B S a b ∧
      (∀ i c, ∃ d, HWins A B n (ins i S) (upd a i c) (upd b i d)) ∧
      (∀ i d, ∃ c, HWins A B n (ins i S) (upd a i c) (upd b i d))

theorem HWins.phom {n : Nat} {S : Fin k → Prop} {a : Fin k → A.D} {b : Fin k → B.D}
    (h : HWins A B n S a b) : PHom A B S a b := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem atomPres_iff_phom {S : Fin k → Prop} {a : Fin k → A.D} {b : Fin k → B.D} :
    AtomPres (oneWorld A) (oneWorld B) S PUnit.unit a PUnit.unit b ↔ PHom A B S a b :=
  ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨fun x => x, h.1, h.2⟩⟩

theorem wins_zero_iff :
    ∀ (n : Nat) (S : Fin k → Prop) (a : Fin k → A.D) (b : Fin k → B.D),
      Wins 0 (oneWorld A) (oneWorld B) n S PUnit.unit a PUnit.unit b ↔ HWins A B n S a b := by
  intro n
  induction n with
  | zero =>
    intro S a b
    exact ⟨fun h => atomPres_iff_phom.mp (Wins.atom h),
      fun h => ⟨atomPres_iff_phom.mpr h, True.intro⟩⟩
  | succ n ih =>
    intro S a b
    constructor
    · intro h
      refine ⟨atomPres_iff_phom.mp (Wins.atom h), fun i c => ?_, fun i d => ?_⟩
      · obtain ⟨d, _, hd⟩ := Wins.ex h i c True.intro
        exact ⟨d, (ih _ _ _).mp hd⟩
      · obtain ⟨_, c, _, _, hc⟩ := Wins.all h i PUnit.unit True.intro d True.intro
        exact ⟨c, (ih _ _ _).mp hc⟩
    · intro h
      refine ⟨atomPres_iff_phom.mpr h.1, True.intro, fun i c _ => ?_, fun i _ _ d _ => ?_⟩
      · obtain ⟨d, hd⟩ := h.2.1 i c
        exact ⟨d, True.intro, (ih _ _ _).mpr hd⟩
      · obtain ⟨c, hc⟩ := h.2.2 i d
        exact ⟨PUnit.unit, c, True.intro, True.intro, (ih _ _ _).mpr hc⟩

theorem pwins_of_wins_one :
    ∀ (n : Nat) (S : Fin k → Prop) (a : Fin k → A.D) (b : Fin k → B.D),
      Wins 1 (oneWorld A) (oneWorld B) n S PUnit.unit a PUnit.unit b → PWins A B n S a b := by
  have rev : ∀ (n : Nat) (S : Fin k → Prop) (a : Fin k → A.D) (b : Fin k → B.D),
      Wins 1 (oneWorld A) (oneWorld B) n S PUnit.unit a PUnit.unit b →
        Wins 0 (oneWorld B) (oneWorld A) n S PUnit.unit b PUnit.unit a := by
    intro n S a b h
    obtain ⟨_, _, h2, _⟩ := Wins.world h PUnit.unit True.intro
      (not_triv (oneWorld_intuitionistic B) n S _ b)
    exact h2
  have piso : ∀ (n : Nat) (S : Fin k → Prop) (a : Fin k → A.D) (b : Fin k → B.D),
      Wins 1 (oneWorld A) (oneWorld B) n S PUnit.unit a PUnit.unit b → PIso A B S a b := by
    intro n S a b h
    have p1 := Wins.atom h
    have p2 := Wins.atom (rev n S a b h)
    exact ⟨fun i j hi hj => ⟨p1.2.1 i j hi hj, p2.2.1 i j hi hj⟩,
      fun R t ht => ⟨p1.2.2 R t ht, p2.2.2 R t ht⟩⟩
  intro n
  induction n with
  | zero => intro S a b h; exact piso 0 S a b h
  | succ n ih =>
    intro S a b h
    refine ⟨piso (n + 1) S a b h, fun i => ⟨fun c => ?_, fun d => ?_⟩⟩
    · obtain ⟨d, _, hd⟩ := Wins.ex h i c True.intro
      exact ⟨d, ih _ _ _ hd⟩
    · obtain ⟨_, c, _, _, hc⟩ := Wins.all h i PUnit.unit True.intro d True.intro
      exact ⟨c, ih _ _ _ hc⟩

theorem wins_iff_pwins (p : Nat) {n : Nat} {S : Fin k → Prop} {a : Fin k → A.D}
    {b : Fin k → B.D} :
    Wins (p + 1) (oneWorld A) (oneWorld B) n S PUnit.unit a PUnit.unit b ↔
      PWins A B n S a b :=
  ⟨fun h => pwins_of_wins_one n S a b (wins_mono (Nat.succ_le_succ (Nat.zero_le p)) h),
    fun h => h.wins (p + 1)⟩

theorem hwins_iff_pos (lA : List A.D) (hA : ∀ c, c ∈ lA) (lB : List B.D) (hB : ∀ d, d ∈ lB)
    {n : Nat} {S : Fin k → Prop} {a : Fin k → A.D} {b : Fin k → B.D} :
    HWins A B n S a b ↔
      ∀ φ : Formula σ k, φ.BoundLE 0 n → φ.FVIn S → Sat A φ a → Sat B φ b :=
  (wins_zero_iff n S a b).symm.trans
    ((wins_iff_pres (oneWorld_finite lA hA) (oneWorld_finite lB hB)).trans
      ⟨fun h φ hb hf s =>
          (forces_iff_sat B φ _ b).mp (h φ hb hf ((forces_iff_sat A φ _ a).mpr s)),
        fun h φ hb hf s =>
          (forces_iff_sat B φ _ b).mpr (h φ hb hf ((forces_iff_sat A φ _ a).mp s))⟩)

theorem sound {n : Nat} {S : Fin k → Prop} {a : Fin k → A.D} {b : Fin k → B.D}
    (h : PWins A B n S a b) :
    ∀ φ : Formula σ k, φ.RankLE n → φ.FVIn S → (Sat A φ a ↔ Sat B φ b) :=
  presRank_iff_sat.mp (presRank_iff_forall_pres.mpr (fun p => (h.wins p).pres))

theorem pebble_theorem (lA : List A.D) (hA : ∀ c, c ∈ lA) (lB : List B.D) (hB : ∀ d, d ∈ lB)
    {n : Nat} {S : Fin k → Prop} {a : Fin k → A.D} {b : Fin k → B.D} :
    PWins A B n S a b ↔
      ∀ φ : Formula σ k, φ.RankLE n → φ.FVIn S → (Sat A φ a ↔ Sat B φ b) :=
  ⟨sound, fun h => (wins_iff_pwins 0).mp
    (Pres.wins (oneWorld_finite lA hA) (oneWorld_finite lB hB)
      (presRank_iff_forall_pres.mp (presRank_iff_sat.mpr h) 1))⟩

end Classical

end Pebbles
