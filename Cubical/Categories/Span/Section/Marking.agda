{-
  Present the graph of a section by marks. Over each abstract state
  there is a contractible type of marked representatives, including
  the path to that state. A mark on a fixed object may carry higher
  information. Selected arrows between marked objects are determined
  by their images. This presentation composes by pairing marks.
-}
module Cubical.Categories.Span.Section.Marking where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Limits.Pullback.Path
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Section

open Span
open Section
open Functor

private variable
  ℓ ℓ' : Level
  A B C : Category ℓ ℓ'

record Marking {A B : Category ℓ ℓ'} {S : Span A B ℓ ℓ'} (s : Section S) :
               Type (ℓ-suc (ℓ-max ℓ ℓ')) where
  private
    O = S .apex
    L = S .left
  field
    Mark : Category.ob O → Type ℓ
    pick : (a : Category.ob A) → Mark (s .σ ⟅ a ⟆)
    unique : ∀ a → isProp (Σ[ x ∈ Category.ob O ] Mark x × (L ⟅ x ⟆ ≡ a))

    Edge : ∀ {x y} → Mark x → Mark y → O [ x , y ] → Type ℓ'
    prop : ∀ {x y} (u : Mark x) (v : Mark y) f → isProp (Edge u v f)
    chosen : ∀ {a b} (f : A [ a , b ]) →
      Edge (pick a) (pick b) (s .σ .F-hom f)
    faithful : ∀ {x y} (u : Mark x) (v : Mark y) {f g} →
      Edge u v f → Edge u v g → L .F-hom f ≡ L .F-hom g → f ≡ g

open Marking

module _ {A B : Category ℓ ℓ'} {S : Span A B ℓ ℓ'} (s : Section S) where
  private
    O = S .apex
    L = S .left
    F = s .σ
    M = fiber (F .F-ob)

    fiberProp : ∀ a → isProp (Σ[ x ∈ Category.ob O ] M x × (L ⟅ x ⟆ ≡ a))
    fiberProp a = isPropRetract out back back-out
      (subst (λ K → isProp (fiber (K .F-ob) a)) (sym (s .law))
        (λ { (x , p) (y , q) i →
          let z = isPropSingl (x , sym p) (y , sym q) i
          in z .fst , sym (z .snd) }))
      where
      P = λ x → L ⟅ x ⟆ ≡ a
      X = Σ[ x ∈ Category.ob O ] M x × P x
      out : X → fiber ((L ∘F F) .F-ob) a
      out (x , (b , p) , q) = b , subst P (sym p) q
      back : fiber ((L ∘F F) .F-ob) a → X
      back (b , q) = F ⟅ b ⟆ , (b , refl) , q
      back-out : ∀ w → back (out w) ≡ w
      back-out (x , (b , p) , q) i =
        p i , (b , λ j → p (i ∧ j)) , subst-filler P (sym p) q (~ i)

    R : ∀ {x y} → M x → M y → O [ x , y ] → Type ℓ'
    R (a , p) (b , q) f = ∃[ h ∈ A [ a , b ] ]
      PathP (λ i → O [ p i , q i ]) (F .F-hom h) f

    injective : ∀ {x y} (u : M x) (v : M y) {f g} →
      R u v f → R u v g → L .F-hom f ≡ L .F-hom g → f ≡ g
    injective (a , p) (b , q) {f} {g} r t e =
      PT.rec2 (Category.isSetHom O f g) prove r t
      where
      prove : (Σ[ h ∈ A [ a , b ] ]
                 PathP (λ i → O [ p i , q i ]) (F .F-hom h) f) →
              (Σ[ k ∈ A [ a , b ] ]
                 PathP (λ i → O [ p i , q i ]) (F .F-hom k) g) → f ≡ g
      prove (h , u) (k , v) =
        sym (fromPathP u) ∙ cong (transport (λ i → O [ p i , q i ]))
          (cong (F .F-hom) hk) ∙ fromPathP v
        where
        eq : L .F-hom (F .F-hom h) ≡ L .F-hom (F .F-hom k)
        eq = transport (λ i → L .F-hom (u (~ i)) ≡ L .F-hom (v (~ i))) e
        hk : h ≡ k
        hk = transport (λ i → s .law i .F-hom h ≡ s .law i .F-hom k) eq

  canonical : Marking s
  canonical .Mark = M
  canonical .pick a = a , refl
  canonical .unique = fiberProp
  canonical .Edge = R
  canonical .prop _ _ _ = PT.squash₁
  canonical .chosen f = PT.∣ f , refl ∣₁
  canonical .faithful = injective

identityMarking : (A : Category ℓ ℓ') → Marking (identitySection A)
identityMarking A .Mark _ = Unit*
identityMarking A .pick _ = tt*
identityMarking A .unique a (x , _ , p) (y , _ , q) i =
  let z = isPropSingl (x , sym p) (y , sym q) i
  in z .fst , tt* , sym (z .snd)
identityMarking A .Edge _ _ _ = Unit*
identityMarking A .prop _ _ _ = isPropUnit*
identityMarking A .chosen _ = tt*
identityMarking A .faithful _ _ _ _ e = e

module _ {S : Span A B ℓ ℓ'} {T : Span B C ℓ ℓ'}
         {s : Section S} {t : Section T} (M : Marking s) (N : Marking t) where
  private module P = PathPullback (S .right) (T .left)

  pairMarking : Marking (composeSection s t)
  pairMarking .Mark ((x , y) , _) = M .Mark x × N .Mark y
  pairMarking .pick a = M .pick a , N .pick (S .right ⟅ s .σ ⟅ a ⟆ ⟆)
  pairMarking .unique a
    (((x , y) , p) , (u , v) , r) (((x' , y') , q) , (u' , v') , r') i =
    let l = M .unique a (x , u , r) (x' , u' , r')
        k = isProp→PathP (λ j → N .unique (S .right ⟅ l j .fst ⟆))
              (y , v , sym p) (y' , v' , sym q)
    in ((l i .fst , k i .fst) , sym (k i .snd .snd)) ,
       (l i .snd .fst , k i .snd .fst) , l i .snd .snd
  pairMarking .Edge (u , v) (w , z) ((f , g) , _) =
    M .Edge u w f × N .Edge v z g
  pairMarking .prop _ _ _ = isProp× (M .prop _ _ _) (N .prop _ _ _)
  pairMarking .chosen f =
    M .chosen f , N .chosen (S .right .F-hom (s .σ .F-hom f))
  pairMarking .faithful {x} {y} (u , v) (w , z)
    {((f , g) , p)} {((f' , g') , q)} (r , h) (r' , h') e =
    Σ≡Prop (P.unique x y) (λ i → l i , k i)
    where
    l = M .faithful u w r r' e
    k = N .faithful v z h h'
      (sym (fromPathP p) ∙ cong (P.Hom.across₁ x y) l ∙ fromPathP q)
