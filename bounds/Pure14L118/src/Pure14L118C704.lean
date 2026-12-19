import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19329 : Forces 14 118 10 [1,7,0,0,0,5,0,0,3,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step36481 : Forces 14 118 11 [1,7,9,0,0,5,0,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step69193 : Forces 14 118 12 [1,7,9,10,0,5,0,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step69194 : Forces 14 118 12 [1,7,9,10,11,5,0,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step69195 : Forces 14 118 12 [1,7,9,10,0,5,11,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step115581 : Forces 14 118 13 [1,7,9,10,0,5,0,11,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step115582 : Forces 14 118 13 [1,7,9,10,12,5,0,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step115583 : Forces 14 118 13 [1,7,9,10,0,5,12,11,3,0,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step115584 : Forces 14 118 13 [1,7,9,10,0,5,0,11,3,12,0,4,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step115585 : Forces 14 118 13 [1,7,9,10,0,5,0,11,3,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step69196 : Forces 14 118 12 [1,7,9,10,0,5,0,11,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115582⟩, True.intro⟩, step115583⟩, True.intro⟩, True.intro⟩, step115584⟩, step115585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69197 : Forces 14 118 12 [1,7,9,10,0,5,0,0,3,11,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea94730f1ca40c51852882942)] ?_
  decide +kernel

theorem step69198 : Forces 14 118 12 [1,7,9,10,0,5,0,0,3,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36482 : Forces 14 118 11 [1,7,9,10,0,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69194⟩, True.intro⟩, step69195⟩, step69196⟩, True.intro⟩, step69197⟩, step69198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36483 : Forces 14 118 11 [1,7,9,0,10,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 10002 [(227,p 0x6db354936a94730939478e41862083102),(455,p 0x6db35492ea92730939478c41862083102),(909,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step69199 : Forces 14 118 12 [1,7,9,0,0,5,10,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step115586 : Forces 14 118 13 [1,7,9,11,0,5,10,0,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step115587 : Forces 14 118 13 [1,7,9,11,12,5,10,0,3,0,0,4,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step115588 : Forces 14 118 13 [1,7,9,11,0,5,10,12,3,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step115589 : Forces 14 118 13 [1,7,9,11,0,5,10,0,3,12,0,4,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step115590 : Forces 14 118 13 [1,7,9,11,0,5,10,0,3,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step69200 : Forces 14 118 12 [1,7,9,11,0,5,10,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115587⟩, True.intro⟩, True.intro⟩, step115588⟩, True.intro⟩, step115589⟩, step115590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69201 : Forces 14 118 12 [1,7,9,0,11,5,10,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step69202 : Forces 14 118 12 [1,7,9,0,0,5,10,11,3,0,0,4,2] [] Required := by
  refine priced 9997 [(333,p 0x36d9aa48d520528e29462688e41862083102),(334,p 0xdaa529229481e58841842082102),(1666,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step69203 : Forces 14 118 12 [1,7,9,0,0,5,10,0,3,11,0,4,2] [] Required := by
  refine priced 10003 [(263,p 0x366ad435692e520e29062678c41862083102),(263,p 0x366ad435692e520e29062678c41852082902),(527,p 0x366ad435692a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step69204 : Forces 14 118 12 [1,7,9,0,0,5,10,0,3,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36484 : Forces 14 118 11 [1,7,9,0,0,5,10,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69200⟩, step69201⟩, True.intro⟩, True.intro⟩, step69202⟩, True.intro⟩, step69203⟩, step69204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36485 : Forces 14 118 11 [1,7,9,0,0,5,0,10,3,0,0,4,2] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa41528e62678c41862083102),(1111,p 0xdaa52924473986922106)] ?_
  decide +kernel

theorem step36486 : Forces 14 118 11 [1,7,9,0,0,5,0,0,3,10,0,4,2] [] Required := by
  refine priced 10003 [(323,p 0x6cd5a86ad26d528e62678c41862083102),(322,p 0x6cd5a86ad25d524e62278c41852082902),(323,p 0x6cd5a86ad255324e61e68a41842082102)] ?_
  decide +kernel

theorem step36487 : Forces 14 118 11 [1,7,9,0,0,5,0,0,3,0,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step19330 : Forces 14 118 10 [1,7,9,0,0,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36482⟩, step36483⟩, True.intro⟩, step36484⟩, step36485⟩, True.intro⟩, step36486⟩, step36487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36488 : Forces 14 118 11 [1,7,0,9,0,5,0,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step69205 : Forces 14 118 12 [1,7,10,9,0,5,0,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step69206 : Forces 14 118 12 [1,7,10,9,11,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step115591 : Forces 14 118 13 [1,7,10,9,0,5,11,0,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step115592 : Forces 14 118 13 [1,7,10,9,12,5,11,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step115593 : Forces 14 118 13 [1,7,10,9,0,5,11,12,3,0,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step115594 : Forces 14 118 13 [1,7,10,9,0,5,11,0,3,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a1ab495290714830f1ca40c51852882942),(278,p 0x6cd5a86ad254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step115595 : Forces 14 118 13 [1,7,10,9,0,5,11,0,3,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69207 : Forces 14 118 12 [1,7,10,9,0,5,11,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115592⟩, True.intro⟩, True.intro⟩, step115593⟩, True.intro⟩, step115594⟩, step115595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115596 : Forces 14 118 13 [1,7,10,9,0,5,0,11,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step115597 : Forces 14 118 13 [1,7,10,9,12,5,0,11,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step115598 : Forces 14 118 13 [1,7,10,9,0,5,12,11,3,0,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step115599 : Forces 14 118 13 [1,7,10,9,0,5,0,11,3,12,0,4,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step115600 : Forces 14 118 13 [1,7,10,9,0,5,0,11,3,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69208 : Forces 14 118 12 [1,7,10,9,0,5,0,11,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115597⟩, True.intro⟩, step115598⟩, True.intro⟩, True.intro⟩, step115599⟩, step115600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69209 : Forces 14 118 12 [1,7,10,9,0,5,0,0,3,11,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea94730f1ca40c51852882942)] ?_
  decide +kernel

theorem step69210 : Forces 14 118 12 [1,7,10,9,0,5,0,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36489 : Forces 14 118 11 [1,7,10,9,0,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69206⟩, True.intro⟩, step69207⟩, step69208⟩, True.intro⟩, step69209⟩, step69210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36490 : Forces 14 118 11 [1,7,0,9,10,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 10002 [(103,p 0x6db35492ea92730939449c83c618830c2),(103,p 0x6db35492ea92730939449c834618830c2),(103,p 0x6db35492ea92730939439c834618830c2),(516,p 0x6db35492ea92730839439c834518828c2),(103,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step69211 : Forces 14 118 12 [1,7,0,9,0,5,10,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115601 : Forces 14 118 13 [1,7,11,9,0,5,10,0,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step115602 : Forces 14 118 13 [1,7,11,9,12,5,10,0,3,0,0,4,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step115603 : Forces 14 118 13 [1,7,11,9,0,5,10,12,3,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step115604 : Forces 14 118 13 [1,7,11,9,0,5,10,0,3,12,0,4,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step115605 : Forces 14 118 13 [1,7,11,9,0,5,10,0,3,0,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step69212 : Forces 14 118 12 [1,7,11,9,0,5,10,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115602⟩, True.intro⟩, True.intro⟩, step115603⟩, True.intro⟩, step115604⟩, step115605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69213 : Forces 14 118 12 [1,7,0,9,11,5,10,0,3,0,0,4,2] [] Required := by
  refine priced 9993 [(169,p 0x36d9aa49b2d071483094144a083c718838c2),(339,p 0x1b6cd524b9483894184a0a34618830c2),(339,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step69214 : Forces 14 118 12 [1,7,0,9,0,5,10,11,3,0,0,4,2] [] Required := by
  refine priced 9996 [(270,p 0x36d9aa48d5205a8e29462649483c618830c2),(946,p 0xdb25a9229481e314824418820c2),(135,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step69215 : Forces 14 118 12 [1,7,0,9,0,5,10,0,3,11,0,4,2] [] Required := by
  refine priced 10002 [(156,p 0x366ad435692e520e290626394834518828c2),(625,p 0x366ad435692a520e29061e394834518828c2),(313,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step69216 : Forces 14 118 12 [1,7,0,9,0,5,10,0,3,0,11,4,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step36491 : Forces 14 118 11 [1,7,0,9,0,5,10,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69212⟩, True.intro⟩, step69213⟩, True.intro⟩, True.intro⟩, step69214⟩, True.intro⟩, step69215⟩, step69216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69217 : Forces 14 118 12 [1,7,0,9,0,5,0,10,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step115606 : Forces 14 118 13 [1,7,11,9,0,5,0,10,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step115607 : Forces 14 118 13 [1,7,11,9,12,5,0,10,3,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step115608 : Forces 14 118 13 [1,7,11,9,0,5,12,10,3,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step115609 : Forces 14 118 13 [1,7,11,9,0,5,0,10,3,12,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a9473131ca40c51852882942)] ?_
  decide +kernel

theorem step115610 : Forces 14 118 13 [1,7,11,9,0,5,0,10,3,0,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step69218 : Forces 14 118 12 [1,7,11,9,0,5,0,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115607⟩, True.intro⟩, step115608⟩, True.intro⟩, True.intro⟩, step115609⟩, step115610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69219 : Forces 14 118 12 [1,7,0,9,11,5,0,10,3,0,0,4,2] [] Required := by
  refine priced 10002 [(682,p 0x36d9aa48d520a94730939439c834618830c2),(227,p 0x6d529492639cc1c318818c2),(909,p 0x16b58739c18c6),(227,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step69220 : Forces 14 118 12 [1,7,0,9,0,5,11,10,3,0,0,4,2] [] Required := by
  refine priced 9996 [(270,p 0x36d9aa48d5205a8e29462649483c618830c2),(946,p 0xdb25a9229481e314824418820c2),(135,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step69221 : Forces 14 118 12 [1,7,0,9,0,5,0,10,3,11,0,4,2] [] Required := by
  refine priced 10000 [(159,p 0x366ad435691ab41528e622394834518828c2),(555,p 0x366ad4356916b41524e622394834518828c2),(159,p 0x366ad4356916b41524e62231482c518828c2),(79,p 0xd96b51520e61a294824418820c2),(159,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step115611 : Forces 14 118 13 [1,7,0,9,0,5,0,10,3,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step168976 : Forces 14 118 15 [1,7,12,9,0,5,0,10,3,0,11,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step168977 : Forces 14 118 15 [1,7,12,9,14,5,0,10,3,0,11,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step168978 : Forces 14 118 15 [1,7,12,9,0,5,14,10,3,0,11,4,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step168979 : Forces 14 118 15 [1,7,12,9,0,5,0,10,3,14,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151508 : Forces 14 118 14 [1,7,12,9,0,5,0,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step168976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168977⟩, True.intro⟩, step168978⟩, True.intro⟩, True.intro⟩, step168979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115612 : Forces 14 118 13 [1,7,12,9,0,5,0,10,3,0,11,4,2] [] Required := by
  refine advance 7 9 ?_ step151508
  decide +kernel

theorem step115613 : Forces 14 118 13 [1,7,0,9,12,5,0,10,3,0,11,4,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step115614 : Forces 14 118 13 [1,7,0,9,0,5,12,10,3,0,11,4,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step115615 : Forces 14 118 13 [1,7,0,9,0,5,0,10,3,12,11,4,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step69222 : Forces 14 118 12 [1,7,0,9,0,5,0,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step115611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115612⟩, True.intro⟩, step115613⟩, True.intro⟩, step115614⟩, True.intro⟩, True.intro⟩, step115615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36492 : Forces 14 118 11 [1,7,0,9,0,5,0,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69218⟩, True.intro⟩, step69219⟩, True.intro⟩, step69220⟩, True.intro⟩, True.intro⟩, step69221⟩, step69222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36493 : Forces 14 118 11 [1,7,0,9,0,5,0,0,3,10,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x6cd5a86ad25d524e622394834518828c2),(167,p 0x6cd5a86ad25d524e61e314824418820c2)] ?_
  decide +kernel

theorem step69223 : Forces 14 118 12 [1,7,0,9,0,5,0,0,3,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step69224 : Forces 14 118 12 [1,7,11,9,0,5,0,0,3,0,10,4,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4933c7398314a)] ?_
  decide +kernel

theorem step69225 : Forces 14 118 12 [1,7,0,9,11,5,0,0,3,0,10,4,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step69226 : Forces 14 118 12 [1,7,0,9,0,5,11,0,3,0,10,4,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step69227 : Forces 14 118 12 [1,7,0,9,0,5,0,11,3,0,10,4,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step69228 : Forces 14 118 12 [1,7,0,9,0,5,0,0,3,11,10,4,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step36494 : Forces 14 118 11 [1,7,0,9,0,5,0,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step69223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69224⟩, True.intro⟩, step69225⟩, True.intro⟩, step69226⟩, step69227⟩, True.intro⟩, step69228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19331 : Forces 14 118 10 [1,7,0,9,0,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36489⟩, True.intro⟩, step36490⟩, True.intro⟩, step36491⟩, step36492⟩, True.intro⟩, step36493⟩, step36494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19332 : Forces 14 118 10 [1,7,0,0,9,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 10001 [(141,p 0xdb66a925d524e612728f34618830c2),(563,p 0xdb66a925d524e612728f34518828c2),(141,p 0xdb66a925d324e612728f34518828c2),(423,p 0x6d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step36495 : Forces 14 118 11 [1,7,0,0,0,5,9,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step69229 : Forces 14 118 12 [1,7,10,0,0,5,9,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step115616 : Forces 14 118 13 [1,7,10,11,0,5,9,0,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step115617 : Forces 14 118 13 [1,7,10,11,12,5,9,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step115618 : Forces 14 118 13 [1,7,10,11,0,5,9,12,3,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step115619 : Forces 14 118 13 [1,7,10,11,0,5,9,0,3,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a1ab495290714830f1ca40c51852882942),(278,p 0x6cd5a86ad254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step115620 : Forces 14 118 13 [1,7,10,11,0,5,9,0,3,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69230 : Forces 14 118 12 [1,7,10,11,0,5,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115617⟩, True.intro⟩, True.intro⟩, step115618⟩, True.intro⟩, step115619⟩, step115620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69231 : Forces 14 118 12 [1,7,10,0,11,5,9,0,3,0,0,4,2] [] Required := by
  refine priced 10004 [(167,p 0x36d9aa497290714830941478e41862083102),(333,p 0x36d9aa497290714830941478c41862083102),(167,p 0x36d9aa495290712830941478c41862083102),(1166,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step69232 : Forces 14 118 12 [1,7,10,0,0,5,9,11,3,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step69233 : Forces 14 118 12 [1,7,10,0,0,5,9,0,3,11,0,4,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step69234 : Forces 14 118 12 [1,7,10,0,0,5,9,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36496 : Forces 14 118 11 [1,7,10,0,0,5,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69230⟩, step69231⟩, True.intro⟩, True.intro⟩, step69232⟩, True.intro⟩, step69233⟩, step69234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69235 : Forces 14 118 12 [1,7,0,10,0,5,9,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115621 : Forces 14 118 13 [1,7,11,10,0,5,9,0,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step115622 : Forces 14 118 13 [1,7,11,10,12,5,9,0,3,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step115623 : Forces 14 118 13 [1,7,11,10,0,5,9,12,3,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step115624 : Forces 14 118 13 [1,7,11,10,0,5,9,0,3,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a1ab495290714830f1ca40c51852882942),(278,p 0x6cd5a86ad254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step115625 : Forces 14 118 13 [1,7,11,10,0,5,9,0,3,0,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step69236 : Forces 14 118 12 [1,7,11,10,0,5,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115622⟩, True.intro⟩, True.intro⟩, step115623⟩, True.intro⟩, step115624⟩, step115625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69237 : Forces 14 118 12 [1,7,0,10,11,5,9,0,3,0,0,4,2] [] Required := by
  refine priced 9993 [(169,p 0x36d9aa49b2d071483094144a083c718838c2),(339,p 0x1b6cd524b9483894184a0a34618830c2),(339,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step69238 : Forces 14 118 12 [1,7,0,10,0,5,9,11,3,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step69239 : Forces 14 118 12 [1,7,0,10,0,5,9,0,3,11,0,4,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step115626 : Forces 14 118 13 [1,7,0,10,0,5,9,0,3,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step151509 : Forces 14 118 14 [1,7,12,10,0,5,9,0,3,0,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step151510 : Forces 14 118 14 [1,7,12,10,13,5,9,0,3,0,11,4,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step151511 : Forces 14 118 14 [1,7,12,10,0,5,9,13,3,0,11,4,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step151512 : Forces 14 118 14 [1,7,12,10,0,5,9,0,3,13,11,4,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step115627 : Forces 14 118 13 [1,7,12,10,0,5,9,0,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step151509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151510⟩, True.intro⟩, True.intro⟩, step151511⟩, True.intro⟩, step151512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115628 : Forces 14 118 13 [1,7,0,10,12,5,9,0,3,0,11,4,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step115629 : Forces 14 118 13 [1,7,0,10,0,5,9,12,3,0,11,4,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115630 : Forces 14 118 13 [1,7,0,10,0,5,9,0,3,12,11,4,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step69240 : Forces 14 118 12 [1,7,0,10,0,5,9,0,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step115626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115627⟩, True.intro⟩, step115628⟩, True.intro⟩, True.intro⟩, step115629⟩, True.intro⟩, step115630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36497 : Forces 14 118 11 [1,7,0,10,0,5,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69236⟩, True.intro⟩, step69237⟩, True.intro⟩, True.intro⟩, step69238⟩, True.intro⟩, step69239⟩, step69240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36498 : Forces 14 118 11 [1,7,0,0,10,5,9,0,3,0,0,4,2] [] Required := by
  refine priced 5002 [(326,p 0x6db35492e520e250612828f34518828c2),(109,p 0x6db35492a4a0e250612828f34518828c2),(217,p 0x6d529491284091c318818c2)] ?_
  decide +kernel

theorem step36499 : Forces 14 118 11 [1,7,0,0,0,5,9,10,3,0,0,4,2] [] Required := by
  refine priced 10004 [(323,p 0x6db35491aa40b51c528c4d334618830c2),(322,p 0x1b64b52452903cd24418820c2),(430,p 0x1b5cb52452903cd24418820c2),(538,p 0xdaa52923491c318818c2),(107,p 0xb5ac2108)] ?_
  decide +kernel

theorem step36500 : Forces 14 118 11 [1,7,0,0,0,5,9,0,3,10,0,4,2] [] Required := by
  refine priced 10002 [(353,p 0x6cd5a86ad25ca41c520c4cf34618830c2),(118,p 0x6cd5a86ad254a41c4a0c3cf2c518828c2),(588,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(117,p 0xb5ac42103491c318818c2),(236,p 0x529418c6)] ?_
  decide +kernel

theorem step36501 : Forces 14 118 11 [1,7,0,0,0,5,9,0,3,0,10,4,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step19333 : Forces 14 118 10 [1,7,0,0,0,5,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36496⟩, step36497⟩, step36498⟩, True.intro⟩, True.intro⟩, step36499⟩, True.intro⟩, step36500⟩, step36501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36502 : Forces 14 118 11 [1,7,0,0,0,5,0,9,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step36503 : Forces 14 118 11 [1,7,10,0,0,5,0,9,3,0,0,4,2] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa41528e62678c41862083102),(1111,p 0xdaa52924473986922106)] ?_
  decide +kernel

theorem step69241 : Forces 14 118 12 [1,7,0,10,0,5,0,9,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151513 : Forces 14 118 14 [1,7,11,10,0,5,0,9,3,0,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step151514 : Forces 14 118 14 [1,7,11,10,13,5,0,9,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step151515 : Forces 14 118 14 [1,7,11,10,0,5,13,9,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step151516 : Forces 14 118 14 [1,7,11,10,0,5,0,9,3,13,0,4,2] [] Required := by
  refine priced 10000 [(625,p 0x1b356a1ab48d5a0a9473131ca40c51862883142),(625,p 0x365ad4448398314a)] ?_
  decide +kernel

theorem step151517 : Forces 14 118 14 [1,7,11,10,0,5,0,9,3,0,13,4,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step115631 : Forces 14 118 13 [1,7,11,10,0,5,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step151513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151514⟩, True.intro⟩, step151515⟩, True.intro⟩, True.intro⟩, step151516⟩, step151517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69242 : Forces 14 118 12 [1,7,11,10,0,5,0,9,3,0,0,4,2] [] Required := by
  refine advance 7 9 ?_ step115631
  decide +kernel

theorem step69243 : Forces 14 118 12 [1,7,0,10,11,5,0,9,3,0,0,4,2] [] Required := by
  refine priced 10002 [(682,p 0x36d9aa48d520a94730939439c834618830c2),(227,p 0x6d529492639cc1c318818c2),(909,p 0x16b58739c18c6),(227,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step69244 : Forces 14 118 12 [1,7,0,10,0,5,11,9,3,0,0,4,2] [] Required := by
  refine priced 9996 [(270,p 0x36d9aa48d5205a8e29462649483c618830c2),(946,p 0xdb25a9229481e314824418820c2),(135,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step69245 : Forces 14 118 12 [1,7,0,10,0,5,0,9,3,11,0,4,2] [] Required := by
  refine priced 9998 [(323,p 0x366ad435691ab41728e62a494834618830c2),(483,p 0x366ad435691ab41528e62231482c518828c2)] ?_
  decide +kernel

theorem step151518 : Forces 14 118 14 [1,7,0,10,0,5,0,9,3,0,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step168980 : Forces 14 118 15 [1,7,13,10,0,5,0,9,3,0,11,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step168981 : Forces 14 118 15 [1,7,13,10,14,5,0,9,3,0,11,4,2] [] Required := by
  refine priced 9997 [(714,p 0xd9aa48d520a94730939441c8),(715,p 0x39ce)] ?_
  decide +kernel

theorem step168982 : Forces 14 118 15 [1,7,13,10,0,5,14,9,3,0,11,4,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step168983 : Forces 14 118 15 [1,7,13,10,0,5,0,9,3,14,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151519 : Forces 14 118 14 [1,7,13,10,0,5,0,9,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step168980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168981⟩, True.intro⟩, step168982⟩, True.intro⟩, True.intro⟩, step168983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151520 : Forces 14 118 14 [1,7,0,10,13,5,0,9,3,0,11,4,2] [] Required := by
  refine priced 9997 [(714,p 0xd9aa48d520a94730939441c834618830c2),(715,p 0x739c18c6)] ?_
  decide +kernel

theorem step168984 : Forces 14 118 15 [1,7,0,10,0,5,13,9,3,0,11,4,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168985 : Forces 14 118 15 [1,7,14,10,0,5,13,9,3,0,11,4,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step168986 : Forces 14 118 15 [1,7,0,10,14,5,13,9,3,0,11,4,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520528e34618830c2),(416,p 0xd9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step168987 : Forces 14 118 15 [1,7,0,10,0,5,13,9,3,14,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151521 : Forces 14 118 14 [1,7,0,10,0,5,13,9,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step168984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168985⟩, True.intro⟩, step168986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151522 : Forces 14 118 14 [1,7,0,10,0,5,0,9,3,13,11,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step115632 : Forces 14 118 13 [1,7,0,10,0,5,0,9,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step151518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151519⟩, True.intro⟩, step151520⟩, True.intro⟩, step151521⟩, True.intro⟩, True.intro⟩, step151522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69246 : Forces 14 118 12 [1,7,0,10,0,5,0,9,3,0,11,4,2] [] Required := by
  refine advance 7 9 ?_ step115632
  decide +kernel

theorem step36504 : Forces 14 118 11 [1,7,0,10,0,5,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69242⟩, True.intro⟩, step69243⟩, True.intro⟩, step69244⟩, True.intro⟩, True.intro⟩, step69245⟩, step69246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36505 : Forces 14 118 11 [1,7,0,0,10,5,0,9,3,0,0,4,2] [] Required := by
  refine priced 9997 [(78,p 0x6db35491aa41728e614729134618830c2),(155,p 0x6db35491aa41528e612729134618830c2),(312,p 0x6db35491aa41524e612729134618830c2),(155,p 0x6db35491aa41524e612728d34618830c2),(506,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step36506 : Forces 14 118 11 [1,7,0,0,0,5,10,9,3,0,0,4,2] [] Required := by
  refine priced 10004 [(323,p 0x6db35491aa40b51c528c4d334618830c2),(322,p 0x1b64b52452903cd24418820c2),(430,p 0x1b5cb52452903cd24418820c2),(538,p 0xdaa52923491c318818c2),(107,p 0xb5ac2108)] ?_
  decide +kernel

theorem step36507 : Forces 14 118 11 [1,7,0,0,0,5,0,9,3,10,0,4,2] [] Required := by
  refine priced 10004 [(444,p 0x6cd5a86ad235682a51cc4cf34618830c2),(190,p 0x6cd5a86ad235682a49cc44d34518828c2),(152,p 0x366ad42d692a49cc44d24418820c2),(266,p 0x1b2d6a2641cc34b24418820c2),(89,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step36508 : Forces 14 118 11 [1,7,0,0,0,5,0,9,3,0,10,4,2] [] Required := by
  refine priced 10000 [(116,p 0x366a9235482a51cc4cf34618830c2),(115,p 0x366a9235482a49cc4cf34618830c2),(116,p 0x366a9235482a49cc4cf34518828c2),(520,p 0x366a922d482649cc3cd2c418820c2),(173,p 0x294a2239cc3491c318818c2),(1908,p 0x739c59218c6)] ?_
  decide +kernel

theorem step19334 : Forces 14 118 10 [1,7,0,0,0,5,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36503⟩, step36504⟩, step36505⟩, True.intro⟩, step36506⟩, True.intro⟩, True.intro⟩, step36507⟩, step36508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19335 : Forces 14 118 10 [1,7,0,0,0,5,0,0,3,9,0,4,2] [] Required := by
  refine priced 9999 [(145,p 0xd9ab50d5a4caa51cc4cf34518828c2),(580,p 0xd9ab50d5a4baa49cc44f34518828c2),(289,p 0xd9ab50d5a4aaa49cc3cd2c418820c2),(145,p 0xe738529418c6)] ?_
  decide +kernel

theorem step36509 : Forces 14 118 11 [1,7,0,0,0,5,0,0,3,0,9,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step36510 : Forces 14 118 11 [1,7,10,0,0,5,0,0,3,0,9,4,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4933c73986922106)] ?_
  decide +kernel

theorem step69247 : Forces 14 118 12 [1,7,0,10,0,5,0,0,3,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step69248 : Forces 14 118 12 [1,7,11,10,0,5,0,0,3,0,9,4,2] [] Required := by
  refine priced 9998 [(476,p 0x1b35492a992730f1ca40c51852882942),(476,p 0x366a9255324e61e3148),(1429,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step69249 : Forces 14 118 12 [1,7,0,10,11,5,0,0,3,0,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730939439c834518828c2)] ?_
  decide +kernel

theorem step115633 : Forces 14 118 13 [1,7,0,10,0,5,11,0,3,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115634 : Forces 14 118 13 [1,7,12,10,0,5,11,0,3,0,9,4,2] [] Required := by
  refine priced 9999 [(227,p 0xd9aa495250712830f1ca40c51852882942),(682,p 0x366a9254941c4a0c3c62902946),(1818,p 0x14a509420314a)] ?_
  decide +kernel

theorem step115635 : Forces 14 118 13 [1,7,0,10,12,5,11,0,3,0,9,4,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd524a9283894184a0a34518828c2),(555,p 0x366a9254941c4a0c2c418820c2),(556,p 0x942018c6)] ?_
  decide +kernel

theorem step115636 : Forces 14 118 13 [1,7,0,10,0,5,11,12,3,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115637 : Forces 14 118 13 [1,7,0,10,0,5,11,0,3,12,9,4,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69250 : Forces 14 118 12 [1,7,0,10,0,5,11,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step115633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115634⟩, True.intro⟩, step115635⟩, True.intro⟩, True.intro⟩, step115636⟩, True.intro⟩, step115637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69251 : Forces 14 118 12 [1,7,0,10,0,5,0,11,3,0,9,4,2] [] Required := by
  refine priced 9997 [(106,p 0x1b35491aa41528e626394834618830c2),(107,p 0x1b35491aa41524e626394834618830c2),(106,p 0x1b35491aa41524e626394834518828c2),(638,p 0x1b354914a41324e61e31482c418820c2),(1915,p 0xe738529418c6)] ?_
  decide +kernel

theorem step69252 : Forces 14 118 12 [1,7,0,10,0,5,0,0,3,11,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step36511 : Forces 14 118 11 [1,7,0,10,0,5,0,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step69247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69248⟩, True.intro⟩, step69249⟩, True.intro⟩, step69250⟩, step69251⟩, True.intro⟩, step69252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36512 : Forces 14 118 11 [1,7,0,0,10,5,0,0,3,0,9,4,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step36513 : Forces 14 118 11 [1,7,0,0,0,5,10,0,3,0,9,4,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step36514 : Forces 14 118 11 [1,7,0,0,0,5,0,10,3,0,9,4,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step36515 : Forces 14 118 11 [1,7,0,0,0,5,0,0,3,10,9,4,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step19336 : Forces 14 118 10 [1,7,0,0,0,5,0,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step36509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36510⟩, step36511⟩, step36512⟩, True.intro⟩, step36513⟩, step36514⟩, True.intro⟩, step36515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10154 : Forces 14 118 9 [1,7,0,0,0,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step19329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19330⟩, step19331⟩, step19332⟩, True.intro⟩, step19333⟩, step19334⟩, True.intro⟩, step19335⟩, step19336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4330 : Forces 14 118 8 [1,7,0,0,0,5,0,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step10154
  decide +kernel

theorem step4331 : Forces 14 118 8 [1,0,7,0,0,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1b6cd524caa51cc4cf1c831a3082),(1,p 0x1b6cc524aa649cc3cd1483122082),(1,p 0x1b54a5249a239cc34910830e1882),(1,p 0x1b54a52499e39cc34910830e1882)] ?_
  decide +kernel

end Pure14L118
