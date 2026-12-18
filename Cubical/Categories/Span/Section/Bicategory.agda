{-
  Sectioned spans and their comparisons. A comparison remembers the
  function on marks. Along a path of span maps this function must vary
  dependently. The condition on morphisms is propositional.

  Import this module qualified, e.g. as Sec, for Sec.Hom and Sec.present.
-}
module Cubical.Categories.Span.Section.Bicategory where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Horizontal
import Cubical.Categories.Span.Marked as M
open import Cubical.Categories.Span.Section
open import Cubical.Categories.Span.Section.Marking
open import Cubical.Categories.Span.Section.Preservation
open import Cubical.WildCat.Base
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Functor

open WildCat
open wildIsIso
open WildBicategory
open WildNatIso
open WildNatTrans

module _ {ℓ ℓ'} where
  private variable
    A B C D : Category ℓ ℓ'

  record Sectioned (A B : Category ℓ ℓ') : Type (ℓ-suc (ℓ-max ℓ ℓ')) where
    constructor marked
    field
      base : Span A B ℓ ℓ'
      choice : SpanSection base
      marks : Marking choice

  open Sectioned

  present : {S : Span A B ℓ ℓ'} → SpanSection S → Sectioned A B
  present s = marked _ s (canonical s)

  one : (A : Category ℓ ℓ') → Sectioned A A
  one A = marked (idSpan A) (identitySection A) (identityMarking A)

  seq : Sectioned A B → Sectioned B C → Sectioned A C
  seq (marked S s M) (marked T t N) =
    marked (composeSpan S T) (composeSection s t) (pairMarking M N)

  Hom : Sectioned A B → Sectioned A B → Type (ℓ-max ℓ ℓ')
  Hom X Y = Σ[ m ∈ SpanMap (X .base) (Y .base) ]
    Preserves (X .marks) (Y .marks) m

  compare : {X Y : Sectioned A B} (m : SpanMap (X .base) (Y .base)) →
    PreservesSection (X .choice) (Y .choice) m → Hom X Y
  compare {X = X} {Y} m p = m , onMarks (X .marks) (Y .marks) m p

  commutes : {X Y : Sectioned A B} (f : Hom X Y) →
    PreservesSection (X .choice) (Y .choice) (f .fst)
  commutes {X = X} {Y} (m , k) =
    preservesSection (X .marks) (Y .marks) m k

  private
    over : {X Y : Sectioned A B} {f g : Hom X Y} (p : f .fst ≡ g .fst) →
      PathP (λ i → Action (X .marks) (Y .marks) (p i))
        (f .snd .fst) (g .snd .fst) → f ≡ g
    over {X = X} {Y} {f} {g} p q i = p i , q i ,
      isProp→PathP (λ j → respectsProp (X .marks) (Y .marks) (p j) (q j))
        (f .snd .snd) (g .snd .snd) i

  SectionCat : (A B : Category ℓ ℓ') → WildCat _ _
  SectionCat A B .ob = Sectioned A B
  SectionCat A B .Hom[_,_] = Hom
  SectionCat A B .id = idSpanMap _ , (λ _ u → u) , λ _ _ _ _ _ e → e
  SectionCat A B ._⋆_ (f , k , p) (g , l , q) =
    f ⋆S g , (λ x u → l _ (k x u)) ,
    λ x y u v h e → q _ _ _ _ _ (p x y u v h e)
  SectionCat A B .⋆IdL {X} {Y} f =
    over {X = X} {Y} (⋆S-idL (f .fst)) (λ _ → f .snd .fst)
  SectionCat A B .⋆IdR {X} {Y} f =
    over {X = X} {Y} (⋆S-idR (f .fst)) (λ _ → f .snd .fst)
  SectionCat A B .⋆Assoc {X} {_} {_} {Y} f g h = over {X = X} {Y}
    (⋆S-assoc (f .fst) (g .fst) (h .fst))
    (λ _ x u → h .snd .fst _ (g .snd .fst _ (f .snd .fst x u)))

  tensor : {X X' : Sectioned A B} {Y Y' : Sectioned B C} →
    Hom X X' → Hom Y Y' → Hom (seq X Y) (seq X' Y')
  tensor (f , k , p) (g , l , q) = horizontal f g ,
    (λ x u → k _ (u .fst) , l _ (u .snd)) ,
    λ x y u v h e → p _ _ _ _ _ (e .fst) , q _ _ _ _ _ (e .snd)

  private
    states : Sectioned A B → M.Marked A B
    states X = M.marked (X .base) (X .marks .Marking.Mark)

    forget : {X Y : Sectioned A B} → Hom X Y → M.Hom (states X) (states Y)
    forget (m , k , _) = m , k

    liftPath : {X Y : Sectioned A B} {f g : Hom X Y} →
      forget {X = X} {Y} f ≡ forget {X = X} {Y} g → f ≡ g
    liftPath {X = X} {Y} p = over {X = X} {Y}
      (λ i → p i .fst) (λ i → p i .snd)

    liftMap : (X Y : Sectioned A B) (f : M.Hom (states X) (states Y)) →
      Respects (X .marks) (Y .marks) (f .fst) (f .snd) → Hom X Y
    liftMap X Y (m , k) p = m , k , p

    liftIso : (X Y : Sectioned A B) {f : Hom X Y}
      (e : wildIsIso {C = M.MarkedCat A B} {x = states X} {y = states Y}
        (forget {X = X} {Y} f)) →
      Respects (Y .marks) (X .marks) (e .inv' .fst) (e .inv' .snd) →
      wildIsIso {C = SectionCat A B} {x = X} {y = Y} f
    liftIso X Y e p .inv' = liftMap Y X (e .inv') p
    liftIso X Y e p .sect = liftPath {X = Y} {Y} (e .sect)
    liftIso X Y e p .retr = liftPath {X = X} {X} (e .retr)

    module K = WildBicategory (M.MarkedSpans {ℓ} {ℓ'})

  SectionedSpans : WildBicategory (ℓ-suc (ℓ-max ℓ ℓ'))
    (ℓ-suc (ℓ-max ℓ ℓ')) (ℓ-max ℓ ℓ')
  SectionedSpans .Obj = Category ℓ ℓ'
  SectionedSpans .hom = SectionCat
  SectionedSpans .unit = one
  SectionedSpans .comp₁ A B C .WildFunctor.F-ob (X , Y) = seq X Y
  SectionedSpans .comp₁ A B C .WildFunctor.F-hom
    {X , Y} {U , V} (f , g) = tensor {X = X} {U} {Y} {V} f g
  SectionedSpans .comp₁ A B C .WildFunctor.F-id {X , Y} =
    over {X = seq X Y} {seq X Y}
      (horizontal-id (X .base) (Y .base)) (λ _ _ u → u)
  SectionedSpans .comp₁ A B C .WildFunctor.F-seq
    {X , Y} {_} {Z , W} (f , g) (h , k) =
    over {X = seq X Y} {seq Z W}
      (interchange (f .fst) (g .fst) (h .fst) (k .fst))
      (λ _ x u → h .snd .fst _ (f .snd .fst _ (u .fst)) ,
                 k .snd .fst _ (g .snd .fst _ (u .snd)))
  SectionedSpans .unitorL A B .trans .N-ob X =
    liftMap (seq (one A) X) X (K.unitorL A B .trans .N-ob (states X))
      (λ _ _ _ _ _ e → e .snd)
  SectionedSpans .unitorL A B .trans .N-hom {X} {Y} f =
    liftPath {X = seq (one A) X} {Y}
      (K.unitorL A B .trans .N-hom {states X} {states Y}
        (forget {X = X} {Y} f))
  SectionedSpans .unitorL A B .isIs X =
    liftIso (seq (one A) X) X
      {SectionedSpans .unitorL A B .trans .N-ob X}
      (K.unitorL A B .isIs (states X))
      (λ _ _ _ _ _ e → tt* , e)
  SectionedSpans .unitorR A B .trans .N-ob X =
    liftMap (seq X (one B)) X (K.unitorR A B .trans .N-ob (states X))
      (λ _ _ _ _ _ e → e .fst)
  SectionedSpans .unitorR A B .trans .N-hom {X} {Y} f =
    liftPath {X = seq X (one B)} {Y}
      (K.unitorR A B .trans .N-hom {states X} {states Y}
        (forget {X = X} {Y} f))
  SectionedSpans .unitorR A B .isIs X =
    liftIso (seq X (one B)) X
      {SectionedSpans .unitorR A B .trans .N-ob X}
      (K.unitorR A B .isIs (states X))
      (λ _ _ _ _ _ e → e , tt*)
  SectionedSpans .associator A B C D .trans .N-ob (X , Y , Z) =
    liftMap (seq (seq X Y) Z) (seq X (seq Y Z))
      (K.associator A B C D .trans .N-ob (states X , states Y , states Z))
      (λ { _ _ _ _ _ ((p , q) , r) → p , q , r })
  SectionedSpans .associator A B C D .trans .N-hom
    {X , Y , Z} {U , V , W} (f , g , h) =
    liftPath {X = seq (seq X Y) Z} {seq U (seq V W)}
      (K.associator A B C D .trans .N-hom
        {states X , states Y , states Z} {states U , states V , states W}
        (forget {X = X} {U} f , forget {X = Y} {V} g , forget {X = Z} {W} h))
  SectionedSpans .associator A B C D .isIs (X , Y , Z) =
    liftIso (seq (seq X Y) Z) (seq X (seq Y Z))
      {SectionedSpans .associator A B C D .trans .N-ob (X , Y , Z)}
      (K.associator A B C D .isIs (states X , states Y , states Z))
      (λ { _ _ _ _ _ (p , q , r) → (p , q) , r })
  SectionedSpans .triangle A B C X Y =
    liftPath {X = seq (seq X (one B)) Y} {seq X Y}
      (K.triangle A B C (states X) (states Y))
  SectionedSpans .pentagon A B C D E X Y Z W =
    liftPath {X = seq (seq (seq X Y) Z) W} {seq X (seq Y (seq Z W))}
      (K.pentagon A B C D E (states X) (states Y) (states Z) (states W))
