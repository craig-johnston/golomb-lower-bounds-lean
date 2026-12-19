import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38904 : Forces 14 118 11 [1,7,0,0,0,4,0,9,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step74072 : Forces 14 118 12 [1,7,10,0,0,4,0,9,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step121469 : Forces 14 118 13 [1,7,10,11,0,4,0,9,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121470 : Forces 14 118 13 [1,7,10,11,12,4,0,9,6,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520a92730839439c8),(217,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step121471 : Forces 14 118 13 [1,7,10,11,0,4,12,9,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step121472 : Forces 14 118 13 [1,7,10,11,0,4,0,9,6,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121473 : Forces 14 118 13 [1,7,10,11,0,4,0,9,6,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74073 : Forces 14 118 12 [1,7,10,11,0,4,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121470⟩, True.intro⟩, step121471⟩, True.intro⟩, True.intro⟩, step121472⟩, step121473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74074 : Forces 14 118 12 [1,7,10,0,11,4,0,9,6,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step74075 : Forces 14 118 12 [1,7,10,0,0,4,11,9,6,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step74076 : Forces 14 118 12 [1,7,10,0,0,4,0,9,6,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step74077 : Forces 14 118 12 [1,7,10,0,0,4,0,9,6,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x2a52923c73986922106)] ?_
  decide +kernel

theorem step38905 : Forces 14 118 11 [1,7,10,0,0,4,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74073⟩, step74074⟩, True.intro⟩, step74075⟩, True.intro⟩, True.intro⟩, step74076⟩, step74077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74078 : Forces 14 118 12 [1,7,0,10,0,4,0,9,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121474 : Forces 14 118 13 [1,7,11,10,0,4,0,9,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121475 : Forces 14 118 13 [1,7,11,10,12,4,0,9,6,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520a92730839439c8),(217,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step121476 : Forces 14 118 13 [1,7,11,10,0,4,12,9,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step121477 : Forces 14 118 13 [1,7,11,10,0,4,0,9,6,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step121478 : Forces 14 118 13 [1,7,11,10,0,4,0,9,6,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step74079 : Forces 14 118 12 [1,7,11,10,0,4,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121475⟩, True.intro⟩, step121476⟩, True.intro⟩, True.intro⟩, step121477⟩, step121478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74080 : Forces 14 118 12 [1,7,0,10,11,4,0,9,6,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step74081 : Forces 14 118 12 [1,7,0,10,0,4,11,9,6,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step74082 : Forces 14 118 12 [1,7,0,10,0,4,0,9,6,11,0,3,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad435691ab41528e626394834618830c2),(185,p 0x1b356a1ab49524e61e31482c418820c2),(185,p 0x739c18c6)] ?_
  decide +kernel

theorem step121479 : Forces 14 118 13 [1,7,0,10,0,4,0,9,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step154846 : Forces 14 118 14 [1,7,12,10,0,4,0,9,6,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step154847 : Forces 14 118 14 [1,7,12,10,13,4,0,9,6,0,11,3,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48d520992730939441c8),(834,p 0x39ce)] ?_
  decide +kernel

theorem step154848 : Forces 14 118 14 [1,7,12,10,0,4,13,9,6,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step154849 : Forces 14 118 14 [1,7,12,10,0,4,0,9,6,13,11,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step121480 : Forces 14 118 13 [1,7,12,10,0,4,0,9,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step154846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154847⟩, True.intro⟩, step154848⟩, True.intro⟩, True.intro⟩, step154849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121481 : Forces 14 118 13 [1,7,0,10,12,4,0,9,6,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121482 : Forces 14 118 13 [1,7,0,10,0,4,12,9,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121483 : Forces 14 118 13 [1,7,0,10,0,4,0,9,6,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step74083 : Forces 14 118 12 [1,7,0,10,0,4,0,9,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step121479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121480⟩, True.intro⟩, step121481⟩, True.intro⟩, step121482⟩, True.intro⟩, True.intro⟩, step121483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38906 : Forces 14 118 11 [1,7,0,10,0,4,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74079⟩, True.intro⟩, step74080⟩, True.intro⟩, step74081⟩, True.intro⟩, True.intro⟩, step74082⟩, step74083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38907 : Forces 14 118 11 [1,7,0,0,10,4,0,9,6,0,0,3,2] [] Required := by
  refine priced 9997 [(127,p 0x6db35491aa41528e61272933c618830c2),(254,p 0x6db35491aa41528e612728f34618830c2),(317,p 0x6db35491aa41524e612728f34618830c2),(477,p 0x6ca52888e73091c318818c2),(63,p 0xd94a50f1ce61218c6)] ?_
  decide +kernel

theorem step74084 : Forces 14 118 12 [1,7,0,0,0,4,10,9,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step74085 : Forces 14 118 12 [1,7,11,0,0,4,10,9,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step121484 : Forces 14 118 13 [1,7,0,11,0,4,10,9,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121485 : Forces 14 118 13 [1,7,12,11,0,4,10,9,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step121486 : Forces 14 118 13 [1,7,0,11,12,4,10,9,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step121487 : Forces 14 118 13 [1,7,0,11,0,4,10,9,6,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step121488 : Forces 14 118 13 [1,7,0,11,0,4,10,9,6,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step74086 : Forces 14 118 12 [1,7,0,11,0,4,10,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121485⟩, True.intro⟩, step121486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121487⟩, step121488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74087 : Forces 14 118 12 [1,7,0,0,11,4,10,9,6,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step74088 : Forces 14 118 12 [1,7,0,0,0,4,10,9,6,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step74089 : Forces 14 118 12 [1,7,0,0,0,4,10,9,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38908 : Forces 14 118 11 [1,7,0,0,0,4,10,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74085⟩, step74086⟩, step74087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74088⟩, step74089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38909 : Forces 14 118 11 [1,7,0,0,0,4,0,9,6,10,0,3,2] [] Required := by
  refine priced 9996 [(516,p 0x6cd5a86ad235682a51cc4cf34618830c2),(94,p 0x6cd5a86ad235682a51cc44d34418820c2),(47,p 0x366ad431692a51cc44d2c418820c2),(94,p 0x366ad431692a49cc44d2c418820c2),(258,p 0x1b356a2649cc34d24418820c2)] ?_
  decide +kernel

theorem step38910 : Forces 14 118 11 [1,7,0,0,0,4,0,9,6,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step20953 : Forces 14 118 10 [1,7,0,0,0,4,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38905⟩, step38906⟩, step38907⟩, True.intro⟩, step38908⟩, True.intro⟩, True.intro⟩, step38909⟩, step38910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38911 : Forces 14 118 11 [1,7,0,0,0,4,0,0,6,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step74090 : Forces 14 118 12 [1,7,10,0,0,4,0,0,6,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step74091 : Forces 14 118 12 [1,7,10,11,0,4,0,0,6,9,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad435692ea9473111ca40c51862883142),(527,p 0xd9ab50d5a4aaa49cc3c62902946)] ?_
  decide +kernel

theorem step74092 : Forces 14 118 12 [1,7,10,0,11,4,0,0,6,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step74093 : Forces 14 118 12 [1,7,10,0,0,4,11,0,6,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step74094 : Forces 14 118 12 [1,7,10,0,0,4,0,11,6,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step74095 : Forces 14 118 12 [1,7,10,0,0,4,0,0,6,9,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e62278c41852082902),(2,p 0x55320e61e68841842082102),(2,p 0x4d11ce61a2108)] ?_
  decide +kernel

theorem step38912 : Forces 14 118 11 [1,7,10,0,0,4,0,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step74090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74091⟩, step74092⟩, True.intro⟩, step74093⟩, step74094⟩, True.intro⟩, True.intro⟩, step74095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38913 : Forces 14 118 11 [1,7,0,10,0,4,0,0,6,9,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d528e622394834618830c2),(527,p 0x6cd5a86ad255524e61e31482c418820c2)] ?_
  decide +kernel

theorem step38914 : Forces 14 118 11 [1,7,0,0,10,4,0,0,6,9,0,3,2] [] Required := by
  refine priced 9999 [(365,p 0x6cd5a86ad26d528e612728f34618830c2),(156,p 0x6cd5a86ad25d528e612728f34618830c2),(208,p 0x6cd5a86ad255524e610728f34418820c2),(104,p 0x6cd5a86ad255324e60e728f34418820c2),(417,p 0x356b2278e73091c318818c2)] ?_
  decide +kernel

theorem step38915 : Forces 14 118 11 [1,7,0,0,0,4,10,0,6,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step38916 : Forces 14 118 11 [1,7,0,0,0,4,0,10,6,9,0,3,2] [] Required := by
  refine priced 9996 [(516,p 0x6cd5a86ad235682a51cc4cf34618830c2),(94,p 0x6cd5a86ad235682a51cc44d34418820c2),(47,p 0x366ad431692a51cc44d2c418820c2),(94,p 0x366ad431692a49cc44d2c418820c2),(258,p 0x1b356a2649cc34d24418820c2)] ?_
  decide +kernel

theorem step38917 : Forces 14 118 11 [1,7,0,0,0,4,0,0,6,9,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step20954 : Forces 14 118 10 [1,7,0,0,0,4,0,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step38911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38912⟩, step38913⟩, step38914⟩, True.intro⟩, step38915⟩, step38916⟩, True.intro⟩, True.intro⟩, step38917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38918 : Forces 14 118 11 [1,7,0,0,0,4,0,0,6,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step38919 : Forces 14 118 11 [1,7,10,0,0,4,0,0,6,0,9,3,2] [] Required := by
  refine priced 33 [(3,p 0x366a9255324e61e68c41842082102),(2,p 0x14a5134473986922106),(2,p 0x52944cf1ce61a2108),(2,p 0x14a5111ce71a2108)] ?_
  decide +kernel

theorem step74096 : Forces 14 118 12 [1,7,0,10,0,4,0,0,6,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step74097 : Forces 14 118 12 [1,7,11,10,0,4,0,0,6,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4933c7398314a)] ?_
  decide +kernel

theorem step74098 : Forces 14 118 12 [1,7,0,10,11,4,0,0,6,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x14a5133c739818c6)] ?_
  decide +kernel

theorem step74099 : Forces 14 118 12 [1,7,0,10,0,4,11,0,6,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e31482c418820c2),(1,p 0x10840629418c6),(1,p 0x10840529418c6)] ?_
  decide +kernel

theorem step154850 : Forces 14 118 14 [1,7,0,10,0,4,0,11,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179299 : Forces 14 118 16 [1,7,13,10,0,4,0,11,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step184135 : Forces 14 118 17 [1,7,13,10,15,4,0,11,6,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step184136 : Forces 14 118 17 [1,7,13,10,15,4,16,11,6,0,9,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step184137 : Forces 14 118 17 [1,7,13,10,15,4,0,11,6,16,9,3,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step179300 : Forces 14 118 16 [1,7,13,10,15,4,0,11,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step184135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184136⟩, True.intro⟩, True.intro⟩, step184137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179301 : Forces 14 118 16 [1,7,13,10,0,4,15,11,6,0,9,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step179302 : Forces 14 118 16 [1,7,13,10,0,4,0,11,6,15,9,3,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step170757 : Forces 14 118 15 [1,7,13,10,0,4,0,11,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step179299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179300⟩, True.intro⟩, step179301⟩, True.intro⟩, True.intro⟩, step179302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154851 : Forces 14 118 14 [1,7,13,10,0,4,0,11,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170757
  decide +kernel

theorem step154852 : Forces 14 118 14 [1,7,0,10,13,4,0,11,6,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step154853 : Forces 14 118 14 [1,7,0,10,0,4,13,11,6,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step154854 : Forces 14 118 14 [1,7,0,10,0,4,0,11,6,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step121489 : Forces 14 118 13 [1,7,0,10,0,4,0,11,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step154850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154851⟩, True.intro⟩, step154852⟩, True.intro⟩, step154853⟩, True.intro⟩, True.intro⟩, step154854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74100 : Forces 14 118 12 [1,7,0,10,0,4,0,11,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step121489
  decide +kernel

theorem step74101 : Forces 14 118 12 [1,7,0,10,0,4,0,0,6,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step38920 : Forces 14 118 11 [1,7,0,10,0,4,0,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step74096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74097⟩, True.intro⟩, step74098⟩, True.intro⟩, step74099⟩, step74100⟩, True.intro⟩, step74101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38921 : Forces 14 118 11 [1,7,0,0,10,4,0,0,6,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step38922 : Forces 14 118 11 [1,7,0,0,0,4,10,0,6,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step74102 : Forces 14 118 12 [1,7,0,0,0,4,0,10,6,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step74103 : Forces 14 118 12 [1,7,11,0,0,4,0,10,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step154855 : Forces 14 118 14 [1,7,0,11,0,4,0,10,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179303 : Forces 14 118 16 [1,7,13,11,0,4,0,10,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step186064 : Forces 14 118 18 [1,7,13,11,15,4,0,10,6,0,9,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step186065 : Forces 14 118 18 [1,7,13,11,15,4,17,10,6,0,9,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step186066 : Forces 14 118 18 [1,7,13,11,15,4,0,10,6,17,9,3,2] [] Required := by
  refine collision 1 4 9 13 31 ?_
  decide +kernel

theorem step184138 : Forces 14 118 17 [1,7,13,11,15,4,0,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step186064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186065⟩, True.intro⟩, True.intro⟩, step186066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179304 : Forces 14 118 16 [1,7,13,11,15,4,0,10,6,0,9,3,2] [] Required := by
  refine advance 7 9 ?_ step184138
  decide +kernel

theorem step179305 : Forces 14 118 16 [1,7,13,11,0,4,15,10,6,0,9,3,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step179306 : Forces 14 118 16 [1,7,13,11,0,4,0,10,6,15,9,3,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step170758 : Forces 14 118 15 [1,7,13,11,0,4,0,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step179303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179304⟩, True.intro⟩, step179305⟩, True.intro⟩, True.intro⟩, step179306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154856 : Forces 14 118 14 [1,7,13,11,0,4,0,10,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170758
  decide +kernel

theorem step154857 : Forces 14 118 14 [1,7,0,11,13,4,0,10,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step154858 : Forces 14 118 14 [1,7,0,11,0,4,13,10,6,0,9,3,2] [] Required := by
  refine priced 16 [(2,p 0x36629229481e314824418820c2),(3,p 0x629418c6)] ?_
  decide +kernel

theorem step154859 : Forces 14 118 14 [1,7,0,11,0,4,0,10,6,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step121490 : Forces 14 118 13 [1,7,0,11,0,4,0,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step154855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154856⟩, True.intro⟩, step154857⟩, True.intro⟩, step154858⟩, True.intro⟩, True.intro⟩, step154859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74104 : Forces 14 118 12 [1,7,0,11,0,4,0,10,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step121490
  decide +kernel

theorem step74105 : Forces 14 118 12 [1,7,0,0,11,4,0,10,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce71218c6)] ?_
  decide +kernel

theorem step74106 : Forces 14 118 12 [1,7,0,0,0,4,11,10,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52859218c6)] ?_
  decide +kernel

theorem step74107 : Forces 14 118 12 [1,7,0,0,0,4,0,10,6,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38923 : Forces 14 118 11 [1,7,0,0,0,4,0,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step74102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74103⟩, step74104⟩, step74105⟩, True.intro⟩, step74106⟩, True.intro⟩, True.intro⟩, step74107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38924 : Forces 14 118 11 [1,7,0,0,0,4,0,0,6,10,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step20955 : Forces 14 118 10 [1,7,0,0,0,4,0,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step38918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38919⟩, step38920⟩, step38921⟩, True.intro⟩, step38922⟩, step38923⟩, True.intro⟩, step38924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11162 : Forces 14 118 9 [1,0,7,0,0,4,0,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f1883162882),(2,p 0x1b6ca524aa641cc3cd1083122082),(2,p 0x1b294a2688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38925 : Forces 14 118 11 [1,8,7,0,0,4,0,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step74108 : Forces 14 118 12 [1,8,7,10,0,4,0,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step74109 : Forces 14 118 12 [1,8,7,10,11,4,0,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step74110 : Forces 14 118 12 [1,8,7,10,0,4,11,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step74111 : Forces 14 118 12 [1,8,7,10,0,4,0,11,6,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step74112 : Forces 14 118 12 [1,8,7,10,0,4,0,0,6,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step74113 : Forces 14 118 12 [1,8,7,10,0,4,0,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38926 : Forces 14 118 11 [1,8,7,10,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74109⟩, True.intro⟩, step74110⟩, step74111⟩, True.intro⟩, step74112⟩, step74113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38927 : Forces 14 118 11 [1,8,7,0,10,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 10003 [(114,p 0x6db354936a94730939478e41862083102),(113,p 0x6db354936a94730939478c41862083102),(114,p 0x6db35492ea94730939478c41862083102),(341,p 0x6db35492aa92730939478c41862083102),(1023,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step74114 : Forces 14 118 12 [1,8,7,0,0,4,10,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step121491 : Forces 14 118 13 [1,8,7,11,0,4,10,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step121492 : Forces 14 118 13 [1,8,7,11,12,4,10,0,6,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step121493 : Forces 14 118 13 [1,8,7,11,0,4,10,12,6,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step121494 : Forces 14 118 13 [1,8,7,11,0,4,10,0,6,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step121495 : Forces 14 118 13 [1,8,7,11,0,4,10,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74115 : Forces 14 118 12 [1,8,7,11,0,4,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121492⟩, True.intro⟩, True.intro⟩, step121493⟩, True.intro⟩, step121494⟩, step121495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74116 : Forces 14 118 12 [1,8,7,0,11,4,10,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step74117 : Forces 14 118 12 [1,8,7,0,0,4,10,11,6,0,0,3,2] [] Required := by
  refine priced 10003 [(435,p 0x36d9aa48d520528e29462678e41862083102),(435,p 0xdb2529229481e58841842082102),(869,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step121496 : Forces 14 118 13 [1,8,7,0,0,4,10,0,6,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step121497 : Forces 14 118 13 [1,8,7,12,0,4,10,0,6,11,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c62903146)] ?_
  decide +kernel

theorem step121498 : Forces 14 118 13 [1,8,7,0,12,4,10,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step121499 : Forces 14 118 13 [1,8,7,0,0,4,10,12,6,11,0,3,2] [] Required := by
  refine priced 5001 [(128,p 0x6cd5a86ad235682678e41862083102),(385,p 0x366ad435692268c41842082102)] ?_
  decide +kernel

theorem step121500 : Forces 14 118 13 [1,8,7,0,0,4,10,0,6,11,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step74118 : Forces 14 118 12 [1,8,7,0,0,4,10,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step121496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121497⟩, step121498⟩, True.intro⟩, True.intro⟩, step121499⟩, True.intro⟩, True.intro⟩, step121500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74119 : Forces 14 118 12 [1,8,7,0,0,4,10,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38928 : Forces 14 118 11 [1,8,7,0,0,4,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74115⟩, step74116⟩, True.intro⟩, True.intro⟩, step74117⟩, True.intro⟩, step74118⟩, step74119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38929 : Forces 14 118 11 [1,8,7,0,0,4,0,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step38930 : Forces 14 118 11 [1,8,7,0,0,4,0,0,6,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step38931 : Forces 14 118 11 [1,8,7,0,0,4,0,0,6,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20956 : Forces 14 118 10 [1,8,7,0,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38926⟩, step38927⟩, True.intro⟩, step38928⟩, step38929⟩, True.intro⟩, step38930⟩, step38931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11163 : Forces 14 118 9 [1,8,7,0,0,4,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20956
  decide +kernel

theorem step11164 : Forces 14 118 9 [1,0,7,8,0,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0xdb66a925d524e622394818a3162882),(476,p 0xdb6629255324e61e314818a3122082),(477,p 0x6d5294926890730d14a4122082)] ?_
  decide +kernel

theorem step11165 : Forces 14 118 9 [1,0,7,0,8,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step20957 : Forces 14 118 10 [1,0,7,0,0,4,8,0,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step74120 : Forces 14 118 12 [1,9,7,0,0,4,8,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step74121 : Forces 14 118 12 [1,9,7,11,0,4,8,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(256,p 0x36d9aa49729071483131ca40e51862883142),(257,p 0xdb66a9254941c4a0c3c72903146),(513,p 0xdb65a9254941c4a0c3c62902946),(512,p 0xdaa52924c841c314a)] ?_
  decide +kernel

theorem step74122 : Forces 14 118 12 [1,9,7,0,11,4,8,0,6,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa495290714830941478c41862083102),(1333,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step74123 : Forces 14 118 12 [1,9,7,0,0,4,8,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step74124 : Forces 14 118 12 [1,9,7,0,0,4,8,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step74125 : Forces 14 118 12 [1,9,7,0,0,4,8,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38932 : Forces 14 118 11 [1,9,7,0,0,4,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74121⟩, step74122⟩, True.intro⟩, True.intro⟩, step74123⟩, True.intro⟩, step74124⟩, step74125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20958 : Forces 14 118 10 [1,9,7,0,0,4,8,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38932
  decide +kernel

theorem step20959 : Forces 14 118 10 [1,0,7,9,0,4,8,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(254,p 0x6db35492a520e29062239481ca31a3082),(28,p 0x6db35492a4a0e25061e394818a3162882),(650,p 0x6db35492a4a0e25061e314818a3122082),(537,p 0x36a94a493250710830d14a4122082),(28,p 0x529421080e1882)] ?_
  decide +kernel

theorem step20960 : Forces 14 118 10 [1,0,7,0,9,4,8,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step20961 : Forces 14 118 10 [1,0,7,0,0,4,8,9,6,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step20962 : Forces 14 118 10 [1,0,7,0,0,4,8,0,6,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step20963 : Forces 14 118 10 [1,0,7,0,0,4,8,0,6,0,9,3,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step11166 : Forces 14 118 9 [1,0,7,0,0,4,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step20957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20958⟩, True.intro⟩, step20959⟩, step20960⟩, True.intro⟩, True.intro⟩, step20961⟩, True.intro⟩, step20962⟩, step20963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11167 : Forces 14 118 9 [1,0,7,0,0,4,0,8,6,0,0,3,2] [] Required := by
  refine priced 9998 [(533,p 0xdb66a9235482a51cc4cf18831a3082),(134,p 0xdb65a9229482649cc34d1483122082),(66,p 0xdae529229482649cc34d1083122082),(534,p 0x6d529492239cc34910830e1882),(266,p 0x1b294a2239cc34910830e1882),(134,p 0x10840a1082)] ?_
  decide +kernel

theorem step11168 : Forces 14 118 9 [1,0,7,0,0,4,0,0,6,8,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(485,p 0xd9ab50d5a4aaa49cc44d1883162882),(363,p 0xd9ab50d5a4aaa49cc3cd1483122082),(61,p 0x356b2278e730d10840e1882),(121,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step11169 : Forces 14 118 9 [1,0,7,0,0,4,0,0,6,0,8,3,2] [] Required := by
  refine priced 10000 [(114,p 0x6cd524baa49cc44f18831a3082),(57,p 0x6cd524aa649cc44f18831a3082),(115,p 0x6cd524aa649cc44f1883162882),(714,p 0x6cd524aa649cc3cd1883122082),(29,p 0xa5289a239cc34910830e1882),(714,p 0x294a2688e730d10840e1882),(28,p 0x294a2688e730b10840e1882)] ?_
  decide +kernel

theorem step4748 : Forces 14 118 8 [1,0,7,0,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step11162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11163⟩, True.intro⟩, step11164⟩, step11165⟩, True.intro⟩, step11166⟩, step11167⟩, True.intro⟩, step11168⟩, step11169⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
