import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2637 : Forces 14 118 8 [1,0,0,4,0,0,0,0,6,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa4975534472906962882),(2,p 0x36d94a4954d13c62904922082),(2,p 0x3652944d13c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13119 : Forces 14 118 10 [1,7,0,4,0,0,0,0,6,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step13120 : Forces 14 118 10 [1,7,9,4,0,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 13 [(1,p 0xdb66a925d54d11ca40c51852882942),(1,p 0x1b54a5249a27962948)] ?_
  decide +kernel

theorem step13121 : Forces 14 118 10 [1,7,0,4,9,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(154,p 0xdb66a925d54c9314398834518828c2),(615,p 0xdb66a925d54c8314398834518828c2),(154,p 0xdb66a925534c8314398834518828c2),(154,p 0x1b294a2699e318a24318818c2),(154,p 0x1ab5933c631818c6)] ?_
  decide +kernel

theorem step24607 : Forces 14 118 11 [1,7,0,4,0,9,0,0,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step24608 : Forces 14 118 11 [1,7,10,4,0,9,0,0,6,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step24609 : Forces 14 118 11 [1,7,0,4,10,9,0,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x6db354932a92730939441c834618830c2),(227,p 0x6db35492ea92730839439c834518828c2),(227,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step45566 : Forces 14 118 12 [1,7,0,4,0,9,10,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step45567 : Forces 14 118 12 [1,7,11,4,0,9,10,0,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step45568 : Forces 14 118 12 [1,7,0,4,11,9,10,0,6,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step84077 : Forces 14 118 13 [1,7,0,4,0,9,10,11,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84078 : Forces 14 118 13 [1,7,12,4,0,9,10,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step84079 : Forces 14 118 13 [1,7,0,4,12,9,10,11,6,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step84080 : Forces 14 118 13 [1,7,0,4,0,9,10,11,6,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435691e39482c518828c2)] ?_
  decide +kernel

theorem step84081 : Forces 14 118 13 [1,7,0,4,0,9,10,11,6,0,12,2,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step45569 : Forces 14 118 12 [1,7,0,4,0,9,10,11,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step84077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84078⟩, True.intro⟩, step84079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84080⟩, step84081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45570 : Forces 14 118 12 [1,7,0,4,0,9,10,0,6,11,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x366ad435692a520e25061e394834518828c2),(1,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step45571 : Forces 14 118 12 [1,7,0,4,0,9,10,0,6,0,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step24610 : Forces 14 118 11 [1,7,0,4,0,9,10,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step45566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45567⟩, True.intro⟩, step45568⟩, True.intro⟩, True.intro⟩, step45569⟩, True.intro⟩, step45570⟩, step45571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45572 : Forces 14 118 12 [1,7,0,4,0,9,0,10,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45573 : Forces 14 118 12 [1,7,11,4,0,9,0,10,6,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa48a520a92730f1ca40c51852882942),(834,p 0x36a94a4911ce6162948)] ?_
  decide +kernel

theorem step45574 : Forces 14 118 12 [1,7,0,4,11,9,0,10,6,0,0,2,3] [] Required := by
  refine priced 42 [(1,p 0x36d9aa48b520a92730839439c834618830c2),(2,p 0x36d9aa48b520a92730839439c834518828c2),(1,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step84082 : Forces 14 118 13 [1,7,0,4,0,9,11,10,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84083 : Forces 14 118 13 [1,7,12,4,0,9,11,10,6,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step84084 : Forces 14 118 13 [1,7,0,4,12,9,11,10,6,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step84085 : Forces 14 118 13 [1,7,0,4,0,9,11,10,6,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435691e39482c518828c2)] ?_
  decide +kernel

theorem step131467 : Forces 14 118 14 [1,7,0,4,0,9,11,10,6,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131468 : Forces 14 118 14 [1,7,13,4,0,9,11,10,6,0,12,2,3] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step131469 : Forces 14 118 14 [1,7,0,4,13,9,11,10,6,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step131470 : Forces 14 118 14 [1,7,0,4,0,9,11,10,6,13,12,2,3] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step84086 : Forces 14 118 13 [1,7,0,4,0,9,11,10,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step131467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131468⟩, True.intro⟩, step131469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45575 : Forces 14 118 12 [1,7,0,4,0,9,11,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step84082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84083⟩, True.intro⟩, step84084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84085⟩, step84086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45576 : Forces 14 118 12 [1,7,0,4,0,9,0,10,6,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(555,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step45577 : Forces 14 118 12 [1,7,0,4,0,9,0,10,6,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step24611 : Forces 14 118 11 [1,7,0,4,0,9,0,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step45572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45573⟩, True.intro⟩, step45574⟩, True.intro⟩, step45575⟩, True.intro⟩, True.intro⟩, step45576⟩, step45577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24612 : Forces 14 118 11 [1,7,0,4,0,9,0,0,6,10,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad255524e61e394834518828c2),(370,p 0x6cd5a86ad255524e61e39482c418820c2)] ?_
  decide +kernel

theorem step24613 : Forces 14 118 11 [1,7,0,4,0,9,0,0,6,0,10,2,3] [] Required := by
  refine priced 10000 [(741,p 0x366a9255324e61e394834518828c2),(370,p 0x366a9255324e61e39482c418820c2),(1111,p 0x2239ce)] ?_
  decide +kernel

theorem step13122 : Forces 14 118 10 [1,7,0,4,0,9,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step24607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24608⟩, True.intro⟩, step24609⟩, True.intro⟩, step24610⟩, step24611⟩, True.intro⟩, step24612⟩, step24613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24614 : Forces 14 118 11 [1,7,0,4,0,0,9,0,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step24615 : Forces 14 118 11 [1,7,10,4,0,0,9,0,6,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x6db31492a520e4cf1ca40c51852882942),(1429,p 0xdaa52924c841c7962948)] ?_
  decide +kernel

theorem step24616 : Forces 14 118 11 [1,7,0,4,10,0,9,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(339,p 0x6db35492e520e4c8314418834518828c2),(169,p 0x6db35492e520e4c8314398834518828c2),(339,p 0x6db35492a4a0e4c8314398834518828c2),(170,p 0x6db31492a4a0e44731439882c518828c2),(508,p 0xb5ac4210)] ?_
  decide +kernel

theorem step45578 : Forces 14 118 12 [1,7,0,4,0,10,9,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step45579 : Forces 14 118 12 [1,7,11,4,0,10,9,0,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step45580 : Forces 14 118 12 [1,7,0,4,11,10,9,0,6,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step84087 : Forces 14 118 13 [1,7,0,4,0,10,9,11,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84088 : Forces 14 118 13 [1,7,12,4,0,10,9,11,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step84089 : Forces 14 118 13 [1,7,0,4,12,10,9,11,6,0,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step84090 : Forces 14 118 13 [1,7,0,4,0,10,9,11,6,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435691e39482c518828c2)] ?_
  decide +kernel

theorem step84091 : Forces 14 118 13 [1,7,0,4,0,10,9,11,6,0,12,2,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step45581 : Forces 14 118 12 [1,7,0,4,0,10,9,11,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step84087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84088⟩, True.intro⟩, step84089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84090⟩, step84091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45582 : Forces 14 118 12 [1,7,0,4,0,10,9,0,6,11,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x366ad435692a520e25061e394834518828c2),(1,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step45583 : Forces 14 118 12 [1,7,0,4,0,10,9,0,6,0,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step24617 : Forces 14 118 11 [1,7,0,4,0,10,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step45578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45579⟩, True.intro⟩, step45580⟩, True.intro⟩, True.intro⟩, step45581⟩, True.intro⟩, step45582⟩, step45583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45584 : Forces 14 118 12 [1,7,0,4,0,0,9,10,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step45585 : Forces 14 118 12 [1,7,11,4,0,0,9,10,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step45586 : Forces 14 118 12 [1,7,0,4,11,0,9,10,6,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b6cd52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step84092 : Forces 14 118 13 [1,7,0,4,0,11,9,10,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84093 : Forces 14 118 13 [1,7,12,4,0,11,9,10,6,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step84094 : Forces 14 118 13 [1,7,0,4,12,11,9,10,6,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step84095 : Forces 14 118 13 [1,7,0,4,0,11,9,10,6,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435691e39482c518828c2)] ?_
  decide +kernel

theorem step131471 : Forces 14 118 14 [1,7,0,4,0,11,9,10,6,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131472 : Forces 14 118 14 [1,7,13,4,0,11,9,10,6,0,12,2,3] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step131473 : Forces 14 118 14 [1,7,0,4,13,11,9,10,6,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step131474 : Forces 14 118 14 [1,7,0,4,0,11,9,10,6,13,12,2,3] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step84096 : Forces 14 118 13 [1,7,0,4,0,11,9,10,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step131471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131472⟩, True.intro⟩, step131473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45587 : Forces 14 118 12 [1,7,0,4,0,11,9,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step84092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84093⟩, True.intro⟩, step84094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84095⟩, step84096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45588 : Forces 14 118 12 [1,7,0,4,0,0,9,10,6,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a499e39482c518828c2)] ?_
  decide +kernel

theorem step45589 : Forces 14 118 12 [1,7,0,4,0,0,9,10,6,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step24618 : Forces 14 118 11 [1,7,0,4,0,0,9,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step45584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45585⟩, True.intro⟩, step45586⟩, step45587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45588⟩, step45589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24619 : Forces 14 118 11 [1,7,0,4,0,0,9,0,6,10,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c99e394834518828c2),(370,p 0x6cd5a86ad254a41c99e39482c418820c2),(370,p 0x8420318c)] ?_
  decide +kernel

theorem step24620 : Forces 14 118 11 [1,7,0,4,0,0,9,0,6,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step13123 : Forces 14 118 10 [1,7,0,4,0,0,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step24614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24615⟩, True.intro⟩, step24616⟩, step24617⟩, True.intro⟩, step24618⟩, True.intro⟩, step24619⟩, step24620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24621 : Forces 14 118 11 [1,7,0,4,0,0,0,9,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step24622 : Forces 14 118 11 [1,7,10,4,0,0,0,9,6,0,0,2,3] [] Required := by
  refine priced 10001 [(741,p 0x1b64a52452904d13462902946),(370,p 0x1b64a52452904cf3462902946),(370,p 0x1b54a52452904cf3452902946),(371,p 0x1b54a524529044f3452902946),(741,p 0x6d52949227962948)] ?_
  decide +kernel

theorem step24623 : Forces 14 118 11 [1,7,0,4,10,0,0,9,6,0,0,2,3] [] Required := by
  refine priced 10000 [(182,p 0x6db35491aa4154c9314418834618830c2),(363,p 0x6db354916a4154c8314418834518828c2),(182,p 0x6db354916a4154c8314398834518828c2),(182,p 0x6db2d4914a41344731439882c518828c2),(364,p 0x36529444631820c6)] ?_
  decide +kernel

theorem step45590 : Forces 14 118 12 [1,7,0,4,0,10,0,9,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45591 : Forces 14 118 12 [1,7,11,4,0,10,0,9,6,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step45592 : Forces 14 118 12 [1,7,0,4,11,10,0,9,6,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step84097 : Forces 14 118 13 [1,7,0,4,0,10,11,9,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84098 : Forces 14 118 13 [1,7,12,4,0,10,11,9,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step84099 : Forces 14 118 13 [1,7,0,4,12,10,11,9,6,0,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step84100 : Forces 14 118 13 [1,7,0,4,0,10,11,9,6,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435691e39482c518828c2)] ?_
  decide +kernel

theorem step131475 : Forces 14 118 14 [1,7,0,4,0,10,11,9,6,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131476 : Forces 14 118 14 [1,7,13,4,0,10,11,9,6,0,12,2,3] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step131477 : Forces 14 118 14 [1,7,0,4,13,10,11,9,6,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step131478 : Forces 14 118 14 [1,7,0,4,0,10,11,9,6,13,12,2,3] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step84101 : Forces 14 118 13 [1,7,0,4,0,10,11,9,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step131475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131476⟩, True.intro⟩, step131477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45593 : Forces 14 118 12 [1,7,0,4,0,10,11,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step84097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84098⟩, True.intro⟩, step84099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84100⟩, step84101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45594 : Forces 14 118 12 [1,7,0,4,0,10,0,9,6,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(555,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step84102 : Forces 14 118 13 [1,7,0,4,0,10,0,9,6,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step84103 : Forces 14 118 13 [1,7,12,4,0,10,0,9,6,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step84104 : Forces 14 118 13 [1,7,0,4,12,10,0,9,6,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step160036 : Forces 14 118 15 [1,7,0,4,0,10,12,9,6,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160037 : Forces 14 118 15 [1,7,14,4,0,10,12,9,6,0,11,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step160038 : Forces 14 118 15 [1,7,0,4,14,10,12,9,6,0,11,2,3] [] Required := by
  refine priced 40 [(3,p 0xd9aa48d520528e34618830c2),(1,p 0x529424318818c2)] ?_
  decide +kernel

theorem step160039 : Forces 14 118 15 [1,7,0,4,0,10,12,9,6,14,11,2,3] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step131479 : Forces 14 118 14 [1,7,0,4,0,10,12,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step160036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160037⟩, True.intro⟩, step160038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84105 : Forces 14 118 13 [1,7,0,4,0,10,12,9,6,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131479
  decide +kernel

theorem step84106 : Forces 14 118 13 [1,7,0,4,0,10,0,9,6,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step45595 : Forces 14 118 12 [1,7,0,4,0,10,0,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step84102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84103⟩, True.intro⟩, step84104⟩, True.intro⟩, step84105⟩, True.intro⟩, True.intro⟩, step84106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24624 : Forces 14 118 11 [1,7,0,4,0,10,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step45590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45591⟩, True.intro⟩, step45592⟩, True.intro⟩, step45593⟩, True.intro⟩, True.intro⟩, step45594⟩, step45595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45596 : Forces 14 118 12 [1,7,0,4,0,0,10,9,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step45597 : Forces 14 118 12 [1,7,11,4,0,0,10,9,6,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step45598 : Forces 14 118 12 [1,7,0,4,11,0,10,9,6,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step84107 : Forces 14 118 13 [1,7,0,4,0,11,10,9,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84108 : Forces 14 118 13 [1,7,12,4,0,11,10,9,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step84109 : Forces 14 118 13 [1,7,0,4,12,11,10,9,6,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa48b520528e34618828c2),(1,p 0x1b6cd52452902c518828c2)] ?_
  decide +kernel

theorem step84110 : Forces 14 118 13 [1,7,0,4,0,11,10,9,6,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435691e39482c518828c2)] ?_
  decide +kernel

theorem step131480 : Forces 14 118 14 [1,7,0,4,0,11,10,9,6,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131481 : Forces 14 118 14 [1,7,13,4,0,11,10,9,6,0,12,2,3] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step131482 : Forces 14 118 14 [1,7,0,4,13,11,10,9,6,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step131483 : Forces 14 118 14 [1,7,0,4,0,11,10,9,6,13,12,2,3] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step84111 : Forces 14 118 13 [1,7,0,4,0,11,10,9,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step131480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131481⟩, True.intro⟩, step131482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45599 : Forces 14 118 12 [1,7,0,4,0,11,10,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step84107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84108⟩, True.intro⟩, step84109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84110⟩, step84111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45600 : Forces 14 118 12 [1,7,0,4,0,0,10,9,6,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a499e39482c518828c2)] ?_
  decide +kernel

theorem step84112 : Forces 14 118 13 [1,7,0,4,0,0,10,9,6,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step84113 : Forces 14 118 13 [1,7,12,4,0,0,10,9,6,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step84114 : Forces 14 118 13 [1,7,0,4,12,0,10,9,6,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step160040 : Forces 14 118 15 [1,7,0,4,0,12,10,9,6,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160041 : Forces 14 118 15 [1,7,14,4,0,12,10,9,6,0,11,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step184793 : Forces 14 118 18 [1,7,0,4,14,12,10,9,6,0,11,2,3] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184794 : Forces 14 118 18 [1,7,17,4,14,12,10,9,6,0,11,2,3] [] Required := by
  refine collision 0 3 6 9 25 ?_
  decide +kernel

theorem step184795 : Forces 14 118 18 [1,7,0,4,14,12,10,9,6,17,11,2,3] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step180507 : Forces 14 118 17 [1,7,0,4,14,12,10,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step184793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173399 : Forces 14 118 16 [1,7,0,4,14,12,10,9,6,0,11,2,3] [] Required := by
  refine advance 10 13 ?_ step180507
  decide +kernel

theorem step160042 : Forces 14 118 15 [1,7,0,4,14,12,10,9,6,0,11,2,3] [] Required := by
  refine advance 7 9 ?_ step173399
  decide +kernel

theorem step160043 : Forces 14 118 15 [1,7,0,4,0,12,10,9,6,14,11,2,3] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step131484 : Forces 14 118 14 [1,7,0,4,0,12,10,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step160040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160041⟩, True.intro⟩, step160042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84115 : Forces 14 118 13 [1,7,0,4,0,12,10,9,6,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131484
  decide +kernel

theorem step84116 : Forces 14 118 13 [1,7,0,4,0,0,10,9,6,12,11,2,3] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step45601 : Forces 14 118 12 [1,7,0,4,0,0,10,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step84112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84113⟩, True.intro⟩, step84114⟩, step84115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24625 : Forces 14 118 11 [1,7,0,4,0,0,10,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step45596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45597⟩, True.intro⟩, step45598⟩, step45599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45600⟩, step45601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24626 : Forces 14 118 11 [1,7,0,4,0,0,0,9,6,10,0,2,3] [] Required := by
  refine priced 10000 [(769,p 0x6cd5a86ad22d682a9a2394834518828c2),(385,p 0x1b356a2689a314824418820c2),(384,p 0x1e318c)] ?_
  decide +kernel

theorem step24627 : Forces 14 118 11 [1,7,0,4,0,0,0,9,6,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step13124 : Forces 14 118 10 [1,7,0,4,0,0,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step24621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24622⟩, True.intro⟩, step24623⟩, step24624⟩, step24625⟩, True.intro⟩, True.intro⟩, step24626⟩, step24627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13125 : Forces 14 118 10 [1,7,0,4,0,0,0,0,6,9,0,2,3] [] Required := by
  refine priced 1667 [(145,p 0xd9ab50d5a4baa9a2394834518828c2),(24,p 0xd9ab50d5a4aa679a294824418820c2)] ?_
  decide +kernel

theorem step13126 : Forces 14 118 10 [1,7,0,4,0,0,0,0,6,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524aa699e39482c518828c2),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step6225 : Forces 14 118 9 [1,7,0,4,0,0,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step13119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13120⟩, True.intro⟩, step13121⟩, step13122⟩, step13123⟩, step13124⟩, True.intro⟩, step13125⟩, step13126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2638 : Forces 14 118 8 [1,7,0,4,0,0,0,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6225
  decide +kernel

theorem step2639 : Forces 14 118 8 [1,0,7,4,0,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(481,p 0x1b6cd524baa9a2394818a3162882),(288,p 0x1b6ca524aa689e314814a3122082),(385,p 0xdb6529255344f18a4122082),(288,p 0xdaa52924d13cd14a4122082),(96,p 0xd94a51344f18a50e1882)] ?_
  decide +kernel

theorem step2640 : Forces 14 118 8 [1,0,0,4,7,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b6cd524daa992628831079a3082),(233,p 0x1b6cd524baa99062883106962882),(407,p 0x1b6cd524baa99062873106962882),(73,p 0x1b6cd524aa689062873106962882),(160,p 0x1b6cb524aa689062873105962882),(73,p 0x1b6cb524aa688e62873105962882),(102,p 0xd94a51344631848a1082),(58,p 0x6ad645118c60a1082),(102,p 0x6ad644f18c60a1082)] ?_
  decide +kernel

theorem step2641 : Forces 14 118 8 [1,0,0,4,0,7,0,0,6,0,0,2,3] [] Required := by
  refine priced 10002 [(226,p 0x1b6cd524daa51cc4c929079a3082),(209,p 0x1b6cd524aa649cc3c72906962882),(17,p 0x1b6cc524aa649cc3c72905922082),(519,p 0x1b6cc524aa649cc3c62905922082),(16,p 0x1b6cb524aa649cc3c62905922082),(185,p 0x1b5ca5249a641cc3462904922082),(133,p 0x18b5911ce70a1082)] ?_
  decide +kernel

theorem step2642 : Forces 14 118 8 [1,0,0,4,0,0,7,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(74,p 0x1b6cd524a9483934472906962882),(519,p 0x1b6cd524a9483934472905962882),(444,p 0x1b6cc524a9283933c72905922082),(148,p 0x1b54a52499283913452904922082),(74,p 0x6ca528992838f2c529048e1882),(74,p 0x6ca528992838f2c529048a1082),(74,p 0x6ca528990838f2c529048a1082)] ?_
  decide +kernel

theorem step2643 : Forces 14 118 8 [1,0,0,4,0,0,0,7,6,0,0,2,3] [] Required := by
  refine priced 10000 [(310,p 0x1b6cd5246a905534c82906962882),(310,p 0x1b6cd5246a905534472906962882),(233,p 0x1b64a52452904d13462904922082),(387,p 0xdaa52924d13462904922082),(78,p 0x1ab58f34529438a1082)] ?_
  decide +kernel

theorem step2644 : Forces 14 118 8 [1,0,0,4,0,0,0,0,6,7,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b5554c72906962882),(578,p 0x1b356a1ab4975534472906962882),(144,p 0x1b356a1ab4975534462906962882),(116,p 0x1b356a1ab4954d13c52904922082),(29,p 0x133c731838e1882),(433,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step2645 : Forces 14 118 8 [1,0,0,4,0,0,0,0,6,0,7,2,3] [] Required := by
  refine priced 10003 [(263,p 0xd9aa4994d34c72906962882),(790,p 0xd9aa4954d33c62905922082),(1579,p 0x44f34529438a1082)] ?_
  decide +kernel

theorem step1387 : Forces 14 118 7 [1,0,0,4,0,0,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step2637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2638⟩, step2639⟩, True.intro⟩, step2640⟩, step2641⟩, step2642⟩, step2643⟩, True.intro⟩, step2644⟩, step2645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1388 : Forces 14 118 7 [1,0,0,4,0,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad46d75534472906962882),(1,p 0x366ad45554d13c62904922082)] ?_
  decide +kernel

theorem step1389 : Forces 14 118 7 [1,0,0,4,0,0,0,0,0,0,6,2,3] [] Required := by
  refine priced 10001 [(208,p 0x1b6db5534482906962882),(104,p 0x1b6d75534482906962882),(53,p 0x1b6d75534472906962882),(104,p 0x1b6d74d34472906962882),(156,p 0x1b5d34d13c72905922082),(469,p 0x1b5d34d13462905922082),(156,p 0x1b5534d13462904922082),(469,p 0x4d13cd14a50a1082),(312,p 0x1344f18c60a1082)] ?_
  decide +kernel

theorem step1390 : Forces 14 118 7 [1,0,0,0,4,0,0,0,0,0,0,2,3] [6] Required := by
  refine priced 58 [(4,p 0x6db6d755320c51e6962882),(2,p 0x6db5554d11cc51a4922082),(2,p 0x6d54d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6226 : Forces 14 118 9 [1,6,0,0,4,0,0,0,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa990628f34518828c2),(2,p 0x36daaaa688e628d24418820c2),(2,p 0x36aa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step13127 : Forces 14 118 10 [1,6,8,0,4,0,0,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d54c831478c41852082902),(2,p 0x1b6d555344731468841842082102),(2,p 0x1b5534d13c63142108)] ?_
  decide +kernel

theorem step13128 : Forces 14 118 10 [1,6,8,9,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36db6baa99062873103186),(2,p 0x1b6d55534473143188),(2,p 0xdaa9a689e318a)] ?_
  decide +kernel

theorem step13129 : Forces 14 118 10 [1,6,8,0,4,9,0,0,0,0,0,2,3] [] Required := by
  refine priced 9997 [(253,p 0xdb6daaa92730939478c41862083102),(506,p 0xdb6daa990730839478c41862083102),(127,p 0x6d54d34473982108),(2785,p 0xbaa9a239ce)] ?_
  decide +kernel

end Pure14L118
