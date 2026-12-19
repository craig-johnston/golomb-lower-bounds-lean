import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22142 : Forces 14 118 10 [3,1,0,0,0,5,0,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22143 : Forces 14 118 10 [3,1,9,0,0,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 10004 [(233,p 0xdb66a925d524e62278c41862083102),(465,p 0xdb6629255324e61e68a41852082102),(697,p 0x6d529492688e730d24420c2104),(349,p 0xdaa52924cf1ce61a2108),(814,p 0xbaa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step41386 : Forces 14 118 11 [3,1,0,9,0,5,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step41387 : Forces 14 118 11 [3,1,10,9,0,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492aa92730f18a40c51852882942),(834,p 0xdaa52924d31ce61a2948)] ?_
  decide +kernel

theorem step41388 : Forces 14 118 11 [3,1,0,9,10,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x6db354936a92730939441c834618830c2),(454,p 0x6db35492a992730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step79519 : Forces 14 118 12 [3,1,0,9,0,5,10,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79520 : Forces 14 118 12 [3,1,11,9,0,5,10,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step79521 : Forces 14 118 12 [3,1,0,9,11,5,10,0,7,0,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step79522 : Forces 14 118 12 [3,1,0,9,0,5,10,11,7,0,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48c520528e294626414834618830c2),(889,p 0xdb6529229481e314824418820c2),(111,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step79523 : Forces 14 118 12 [3,1,0,9,0,5,10,0,7,11,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step127733 : Forces 14 118 13 [3,1,0,9,0,5,10,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step127734 : Forces 14 118 13 [3,1,12,9,0,5,10,0,7,0,11,6,2] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c3c72903146),(1539,p 0x2a52924c841c314a),(769,p 0x294a)] ?_
  decide +kernel

theorem step127735 : Forces 14 118 13 [3,1,0,9,12,5,10,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step127736 : Forces 14 118 13 [3,1,0,9,0,5,10,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step127737 : Forces 14 118 13 [3,1,0,9,0,5,10,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step79524 : Forces 14 118 12 [3,1,0,9,0,5,10,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step127733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127734⟩, True.intro⟩, step127735⟩, True.intro⟩, True.intro⟩, step127736⟩, True.intro⟩, step127737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41389 : Forces 14 118 11 [3,1,0,9,0,5,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step79519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79520⟩, True.intro⟩, step79521⟩, True.intro⟩, True.intro⟩, step79522⟩, True.intro⟩, step79523⟩, step79524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79525 : Forces 14 118 12 [3,1,0,9,0,5,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step79526 : Forces 14 118 12 [3,1,11,9,0,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48b520a9473131ca40c51862883142),(2,p 0x6d7294914a41320e61a3148),(4,p 0x36b94a4911ce61a2948),(2,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step79527 : Forces 14 118 12 [3,1,0,9,11,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step79528 : Forces 14 118 12 [3,1,0,9,0,5,11,10,7,0,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48c520528e294626414834618830c2),(889,p 0xdb6529229481e314824418820c2),(111,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step79529 : Forces 14 118 12 [3,1,0,9,0,5,0,10,7,11,0,6,2] [] Required := by
  refine priced 102 [(7,p 0x366ad435691ab41528e622394834618830c2),(2,p 0x1b356a16b49320e61a314824418820c2),(1,p 0xd96b51120e61a294824418820c2)] ?_
  decide +kernel

theorem step79530 : Forces 14 118 12 [3,1,0,9,0,5,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step41390 : Forces 14 118 11 [3,1,0,9,0,5,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step79525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79526⟩, True.intro⟩, step79527⟩, True.intro⟩, step79528⟩, True.intro⟩, True.intro⟩, step79529⟩, step79530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41391 : Forces 14 118 11 [3,1,0,9,0,5,0,0,7,10,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a86ad25d528e622394834618830c2),(555,p 0x6cd5a862d255324e61e314824418820c2)] ?_
  decide +kernel

theorem step79531 : Forces 14 118 12 [3,1,0,9,0,5,0,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step79532 : Forces 14 118 12 [3,1,11,9,0,5,0,0,7,0,10,6,2] [] Required := by
  refine priced 10004 [(313,p 0x1b35492a992730f1ca40c51852882942),(625,p 0x6cd524aa649cc3c62902946),(1562,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step79533 : Forces 14 118 12 [3,1,0,9,11,5,0,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step79534 : Forces 14 118 12 [3,1,0,9,0,5,11,0,7,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step79535 : Forces 14 118 12 [3,1,0,9,0,5,0,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step79536 : Forces 14 118 12 [3,1,0,9,0,5,0,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step41392 : Forces 14 118 11 [3,1,0,9,0,5,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step79531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79532⟩, True.intro⟩, step79533⟩, True.intro⟩, step79534⟩, step79535⟩, True.intro⟩, step79536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22144 : Forces 14 118 10 [3,1,0,9,0,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step41386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41387⟩, True.intro⟩, step41388⟩, True.intro⟩, step41389⟩, step41390⟩, True.intro⟩, step41391⟩, step41392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22145 : Forces 14 118 10 [3,1,0,0,9,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xdb66a9265528e612728f34618830c2),(2,p 0xdb66a925d524e612728f34618828c2),(1,p 0xdae52924d11ce60e728b1c318818c2),(1,p 0x6d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step41393 : Forces 14 118 11 [3,1,0,0,0,5,9,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step41394 : Forces 14 118 11 [3,1,10,0,0,5,9,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step79537 : Forces 14 118 12 [3,1,0,10,0,5,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79538 : Forces 14 118 12 [3,1,11,10,0,5,9,0,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x36b94a49321071a2948),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step79539 : Forces 14 118 12 [3,1,0,10,11,5,9,0,7,0,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step79540 : Forces 14 118 12 [3,1,0,10,0,5,9,11,7,0,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48c520528e294626414834618830c2),(889,p 0xdb6529229481e314824418820c2),(111,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step79541 : Forces 14 118 12 [3,1,0,10,0,5,9,0,7,11,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step127738 : Forces 14 118 13 [3,1,0,10,0,5,9,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step127739 : Forces 14 118 13 [3,1,12,10,0,5,9,0,7,0,11,6,2] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c3c72903146),(1539,p 0x2a52924c841c314a),(769,p 0x294a)] ?_
  decide +kernel

theorem step127740 : Forces 14 118 13 [3,1,0,10,12,5,9,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step127741 : Forces 14 118 13 [3,1,0,10,0,5,9,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step127742 : Forces 14 118 13 [3,1,0,10,0,5,9,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step79542 : Forces 14 118 12 [3,1,0,10,0,5,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step127738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127739⟩, True.intro⟩, step127740⟩, True.intro⟩, True.intro⟩, step127741⟩, True.intro⟩, step127742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41395 : Forces 14 118 11 [3,1,0,10,0,5,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step79537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79538⟩, True.intro⟩, step79539⟩, True.intro⟩, True.intro⟩, step79540⟩, True.intro⟩, step79541⟩, step79542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41396 : Forces 14 118 11 [3,1,0,0,10,5,9,0,7,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x6db35492e520e290612828f34618830c2),(370,p 0x1b5ca52499083891c318818c2)] ?_
  decide +kernel

theorem step41397 : Forces 14 118 11 [3,1,0,0,0,5,9,10,7,0,0,6,2] [] Required := by
  refine priced 9999 [(148,p 0x6db354916a40a51c528c4cf34618830c2),(74,p 0x36d96a48a520528e44f24418820c2),(148,p 0x1b6cb524529044f24418820c2),(74,p 0x1b6cb524529044d24418820c2),(889,p 0x1b6ca52452903cd24418820c2),(371,p 0xdaa52923cb1c318818c2)] ?_
  decide +kernel

theorem step41398 : Forces 14 118 11 [3,1,0,0,0,5,9,0,7,10,0,6,2] [] Required := by
  refine priced 10001 [(189,p 0x6cd5a86ad254a41c520c44f34618828c2),(566,p 0x6cd5a86ad254a41c4a0c44f2c518820c2),(377,p 0x6cd5a85ad254941c4a0c3cd24418820c2),(189,p 0xc5ac42103491c318818c2),(188,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step79543 : Forces 14 118 12 [3,1,0,0,0,5,9,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step79544 : Forces 14 118 12 [3,1,11,0,0,5,9,0,7,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492a4a0e25061e68a41842082102),(1,p 0x14a51321071a2108),(2,p 0x162108)] ?_
  decide +kernel

theorem step127743 : Forces 14 118 13 [3,1,0,11,0,5,9,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step127744 : Forces 14 118 13 [3,1,12,11,0,5,9,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step127745 : Forces 14 118 13 [3,1,0,11,12,5,9,0,7,0,10,6,2] [] Required := by
  refine priced 20 [(1,p 0xd9aa4972907128309414420834618830c2),(1,p 0x6cd524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step127746 : Forces 14 118 13 [3,1,0,11,0,5,9,12,7,0,10,6,2] [] Required := by
  refine priced 10002 [(833,p 0x365a92294822394824418820c2),(556,p 0x36529229481e314824418820c2),(278,p 0x1729491e314824418820c2)] ?_
  decide +kernel

theorem step127747 : Forces 14 118 13 [3,1,0,11,0,5,9,0,7,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79545 : Forces 14 118 12 [3,1,0,11,0,5,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step127743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127744⟩, True.intro⟩, step127745⟩, True.intro⟩, True.intro⟩, step127746⟩, True.intro⟩, step127747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79546 : Forces 14 118 12 [3,1,0,0,11,5,9,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step79547 : Forces 14 118 12 [3,1,0,0,0,5,9,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step79548 : Forces 14 118 12 [3,1,0,0,0,5,9,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step41399 : Forces 14 118 11 [3,1,0,0,0,5,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step79543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79544⟩, step79545⟩, step79546⟩, True.intro⟩, True.intro⟩, step79547⟩, True.intro⟩, step79548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22146 : Forces 14 118 10 [3,1,0,0,0,5,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step41393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41394⟩, step41395⟩, step41396⟩, True.intro⟩, True.intro⟩, step41397⟩, True.intro⟩, step41398⟩, step41399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41400 : Forces 14 118 11 [3,1,0,0,0,5,0,9,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step41401 : Forces 14 118 11 [3,1,10,0,0,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa41528e62678c41862083102),(1111,p 0xdaa52924473986922106),(555,p 0x2108)] ?_
  decide +kernel

theorem step79549 : Forces 14 118 12 [3,1,0,10,0,5,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step79550 : Forces 14 118 12 [3,1,11,10,0,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48b520a9473131ca40c51862883142),(2,p 0x6d7294914a41320e61a3148),(4,p 0x36b94a4911ce61a2948),(2,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step79551 : Forces 14 118 12 [3,1,0,10,11,5,0,9,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step79552 : Forces 14 118 12 [3,1,0,10,0,5,11,9,7,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step79553 : Forces 14 118 12 [3,1,0,10,0,5,0,9,7,11,0,6,2] [] Required := by
  refine priced 102 [(7,p 0x366ad435691ab41528e622394834618830c2),(2,p 0x1b356a16b49320e61a314824418820c2),(1,p 0xd96b51120e61a294824418820c2)] ?_
  decide +kernel

theorem step127748 : Forces 14 118 13 [3,1,0,10,0,5,0,9,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127749 : Forces 14 118 13 [3,1,12,10,0,5,0,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step127750 : Forces 14 118 13 [3,1,0,10,12,5,0,9,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step127751 : Forces 14 118 13 [3,1,0,10,0,5,12,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step127752 : Forces 14 118 13 [3,1,0,10,0,5,0,9,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step79554 : Forces 14 118 12 [3,1,0,10,0,5,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step127748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127749⟩, True.intro⟩, step127750⟩, True.intro⟩, step127751⟩, True.intro⟩, True.intro⟩, step127752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41402 : Forces 14 118 11 [3,1,0,10,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step79549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79550⟩, True.intro⟩, step79551⟩, True.intro⟩, step79552⟩, True.intro⟩, True.intro⟩, step79553⟩, step79554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41403 : Forces 14 118 11 [3,1,0,0,10,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 84 [(2,p 0x6db35491aa41528e612729134618830c2),(3,p 0x6db35491aa41524e612729134618830c2),(1,p 0x6db35491aa41524e612728d34518828c2),(4,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step41404 : Forces 14 118 11 [3,1,0,0,0,5,10,9,7,0,0,6,2] [] Required := by
  refine priced 9999 [(148,p 0x6db354916a40a51c528c4cf34618830c2),(74,p 0x36d96a48a520528e44f24418820c2),(148,p 0x1b6cb524529044f24418820c2),(74,p 0x1b6cb524529044d24418820c2),(889,p 0x1b6ca52452903cd24418820c2),(371,p 0xdaa52923cb1c318818c2)] ?_
  decide +kernel

theorem step41405 : Forces 14 118 11 [3,1,0,0,0,5,0,9,7,10,0,6,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a86ad235682a51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34618830c2),(2,p 0x366ad42d692a49cc3cd24418820c2)] ?_
  decide +kernel

theorem step41406 : Forces 14 118 11 [3,1,0,0,0,5,0,9,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step22147 : Forces 14 118 10 [3,1,0,0,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step41400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41401⟩, step41402⟩, step41403⟩, True.intro⟩, step41404⟩, True.intro⟩, True.intro⟩, step41405⟩, step41406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22148 : Forces 14 118 10 [3,1,0,0,0,5,0,0,7,9,0,6,2] [] Required := by
  refine priced 10002 [(662,p 0xd9ab50d5a4baa51cc44f34618828c2),(73,p 0xd9ab50d5a4aa649cc3cd24418820c2),(147,p 0xd9ab50d5a4aa641cc3cd24418820c2),(74,p 0xd9ab50b5a4aa641cc3cd24418820c2),(294,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step41407 : Forces 14 118 11 [3,1,0,0,0,5,0,0,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step41408 : Forces 14 118 11 [3,1,10,0,0,5,0,0,7,0,9,6,2] [] Required := by
  refine priced 9999 [(588,p 0x366a9255324e61e68a41842082102),(1177,p 0xa94a4933c73986962106),(588,p 0xa94a4933c73986922106),(588,p 0x52944cf1ce61a2108),(588,p 0x52944cf1ce6162108)] ?_
  decide +kernel

theorem step79555 : Forces 14 118 12 [3,1,0,10,0,5,0,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step79556 : Forces 14 118 12 [3,1,11,10,0,5,0,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step79557 : Forces 14 118 12 [3,1,0,10,11,5,0,0,7,0,9,6,2] [] Required := by
  refine priced 10004 [(312,p 0x1b354932a92730939441c834618830c2),(313,p 0x1b35492ea92730839439c834518828c2),(313,p 0x1b35492a992730839439c834518828c2),(312,p 0x2239ce)] ?_
  decide +kernel

theorem step127753 : Forces 14 118 13 [3,1,0,10,0,5,11,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step127754 : Forces 14 118 13 [3,1,12,10,0,5,11,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step127755 : Forces 14 118 13 [3,1,0,10,12,5,11,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step158193 : Forces 14 118 14 [3,1,0,10,0,5,11,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158194 : Forces 14 118 14 [3,1,13,10,0,5,11,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158195 : Forces 14 118 14 [3,1,0,10,13,5,11,12,7,0,9,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step158196 : Forces 14 118 14 [3,1,0,10,0,5,11,12,7,13,9,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step127756 : Forces 14 118 13 [3,1,0,10,0,5,11,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step158193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158194⟩, True.intro⟩, step158195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127757 : Forces 14 118 13 [3,1,0,10,0,5,11,0,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79558 : Forces 14 118 12 [3,1,0,10,0,5,11,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step127753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127754⟩, True.intro⟩, step127755⟩, True.intro⟩, True.intro⟩, step127756⟩, True.intro⟩, step127757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127758 : Forces 14 118 13 [3,1,0,10,0,5,0,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127759 : Forces 14 118 13 [3,1,12,10,0,5,0,11,7,0,9,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xd94a49120e61a3148),(476,p 0x14a5111ce61a2948),(476,p 0x14a50839c314a),(1905,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step127760 : Forces 14 118 13 [3,1,0,10,12,5,0,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step127761 : Forces 14 118 13 [3,1,0,10,0,5,12,11,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step127762 : Forces 14 118 13 [3,1,0,10,0,5,0,11,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step79559 : Forces 14 118 12 [3,1,0,10,0,5,0,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step127758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127759⟩, True.intro⟩, step127760⟩, True.intro⟩, step127761⟩, True.intro⟩, True.intro⟩, step127762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79560 : Forces 14 118 12 [3,1,0,10,0,5,0,0,7,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step41409 : Forces 14 118 11 [3,1,0,10,0,5,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step79555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79556⟩, True.intro⟩, step79557⟩, True.intro⟩, step79558⟩, step79559⟩, True.intro⟩, step79560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41410 : Forces 14 118 11 [3,1,0,0,10,5,0,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step41411 : Forces 14 118 11 [3,1,0,0,0,5,10,0,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step41412 : Forces 14 118 11 [3,1,0,0,0,5,0,10,7,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step41413 : Forces 14 118 11 [3,1,0,0,0,5,0,0,7,10,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step22149 : Forces 14 118 10 [3,1,0,0,0,5,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step41407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41408⟩, step41409⟩, step41410⟩, True.intro⟩, step41411⟩, step41412⟩, True.intro⟩, step41413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11993 : Forces 14 118 9 [3,1,0,0,0,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step22142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22143⟩, step22144⟩, step22145⟩, True.intro⟩, step22146⟩, step22147⟩, True.intro⟩, step22148⟩, step22149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5116 : Forces 14 118 8 [3,1,0,0,0,5,0,0,7,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step11993
  decide +kernel

theorem step22150 : Forces 14 118 10 [3,1,0,0,0,5,0,0,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22151 : Forces 14 118 10 [3,1,9,0,0,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b65528e62278c41862083102),(833,p 0xd9ab51555120e61e58841842082102),(417,p 0x16b59544f1ce61a2108),(416,p 0x1344739c294a)] ?_
  decide +kernel

theorem step22152 : Forces 14 118 10 [3,1,0,9,0,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394834518828c2),(1,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step41414 : Forces 14 118 11 [3,1,0,0,9,5,0,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step41415 : Forces 14 118 11 [3,1,10,0,9,5,0,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step41416 : Forces 14 118 11 [3,1,0,10,9,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x6cd5a8daea92730839439c834518828c2),(541,p 0x6cd5a8daaa90730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c82c418820c2),(270,p 0x2239ce)] ?_
  decide +kernel

theorem step41417 : Forces 14 118 11 [3,1,0,0,9,5,10,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(620,p 0x6cd5a8dae520e290612828f34618830c2),(233,p 0x366ad4553210710830d24418818c2),(387,p 0x366ad4553210710830b1c318818c2),(78,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step79561 : Forces 14 118 12 [3,1,0,0,9,5,0,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step79562 : Forces 14 118 12 [3,1,11,0,9,5,0,10,0,7,0,6,2] [] Required := by
  refine priced 10003 [(625,p 0x366ad46cb4a0a92730839478c41862083102),(313,p 0x366ad454a4a0890730739468841842082102),(312,p 0x5ad625291e39cc),(1563,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step79563 : Forces 14 118 12 [3,1,0,11,9,5,0,10,0,7,0,6,2] [] Required := by
  refine priced 51 [(3,p 0x366ad46cc4a0a94730839441c834618830c2),(1,p 0x1b356a2a525044839839ca2c418820c2),(2,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step79564 : Forces 14 118 12 [3,1,0,0,9,5,11,10,0,7,0,6,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0524e292612928f34618830c2),(476,p 0xd9ab515292812938d24418820c2),(477,p 0x6cc5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step79565 : Forces 14 118 12 [3,1,0,0,9,5,0,10,11,7,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step79566 : Forces 14 118 12 [3,1,0,0,9,5,0,10,0,7,11,6,2] [] Required := by
  refine priced 10004 [(323,p 0xd9a941528e612729134618830c2),(322,p 0xb94941120e60e728d24418820c2),(645,p 0xa94941120e60e728d24418818c2),(323,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step41418 : Forces 14 118 11 [3,1,0,0,9,5,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step79561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79562⟩, step79563⟩, True.intro⟩, True.intro⟩, step79564⟩, True.intro⟩, step79565⟩, True.intro⟩, step79566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41419 : Forces 14 118 11 [3,1,0,0,9,5,0,0,10,7,0,6,2] [] Required := by
  refine priced 10001 [(661,p 0x6cd5a86ad265528e612728f34618830c2),(83,p 0x6cd5a86ad25d524e610728f34518828c2),(82,p 0x6cd5a85ad24d11ce60e728b1c318818c2),(331,p 0x1b2d6a2278e73091c318818c2)] ?_
  decide +kernel

theorem step41420 : Forces 14 118 11 [3,1,0,0,9,5,0,0,0,7,10,6,2] [] Required := by
  refine priced 10001 [(175,p 0x1b55320e610728f34618830c2),(878,p 0x1b55120e60e728d24418820c2),(701,p 0x154d120e60e728d1c318818c2),(176,p 0x154511ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step22153 : Forces 14 118 10 [3,1,0,0,9,5,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step41414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41415⟩, step41416⟩, True.intro⟩, True.intro⟩, step41417⟩, step41418⟩, step41419⟩, True.intro⟩, step41420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41421 : Forces 14 118 11 [3,1,0,0,0,5,9,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step41422 : Forces 14 118 11 [3,1,10,0,0,5,9,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step41423 : Forces 14 118 11 [3,1,0,10,0,5,9,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(444,p 0x6cd5a8daa520e290622394834518828c2),(223,p 0x6cd5a8daa520e25062239482c418820c2),(222,p 0x6cd5a8aaa4a0e21061e314824418820c2),(444,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step41424 : Forces 14 118 11 [3,1,0,0,10,5,9,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(566,p 0x6cd5a8dae520e290612828f34618830c2),(189,p 0x6cd5a8baa4a0e210610828d24418820c2),(188,p 0x366ad4553210710830d24418818c2),(189,p 0x366ad4553210710830b1c318818c2),(189,p 0x1b2d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step41425 : Forces 14 118 11 [3,1,0,0,0,5,9,10,0,7,0,6,2] [] Required := by
  refine priced 137 [(2,p 0x6cd5a8d9a940b49c524c5513c718830c2),(2,p 0x6cd5a8d96940a49c524c4cf34618828c2),(1,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(12,p 0x366ad454a4a04a4e3cd24418820c2),(3,p 0x1b2d6a2a4a503c91c318818c2)] ?_
  decide +kernel

theorem step41426 : Forces 14 118 11 [3,1,0,0,0,5,9,0,10,7,0,6,2] [] Required := by
  refine priced 10001 [(189,p 0x6cd5a86ad254a41c520c44f34618828c2),(566,p 0x6cd5a86ad254a41c4a0c44f2c518820c2),(377,p 0x6cd5a85ad254941c4a0c3cd24418820c2),(189,p 0xc5ac42103491c318818c2),(188,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step41427 : Forces 14 118 11 [3,1,0,0,0,5,9,0,0,7,10,6,2] [] Required := by
  refine priced 9999 [(333,p 0x1b5ca41c4a0c44f24418820c2),(1000,p 0x174c841c420c3cd24418820c2),(667,p 0x154c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step22154 : Forces 14 118 10 [3,1,0,0,0,5,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step41421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41422⟩, step41423⟩, step41424⟩, True.intro⟩, True.intro⟩, step41425⟩, step41426⟩, True.intro⟩, step41427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41428 : Forces 14 118 11 [3,1,0,0,0,5,0,9,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step41429 : Forces 14 118 11 [3,1,10,0,0,5,0,9,0,7,0,6,2] [] Required := by
  refine priced 10001 [(435,p 0x6cd5a8d98941528e62278c41862083102),(869,p 0x6cd5a8a94941120e61e58841842082102),(870,p 0x12948739c294a)] ?_
  decide +kernel

theorem step41430 : Forces 14 118 11 [3,1,0,10,0,5,0,9,0,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618828c2),(416,p 0x6cd5a8a94941320e61e31482c418820c2),(417,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step79567 : Forces 14 118 12 [3,1,0,0,10,5,0,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step79568 : Forces 14 118 12 [3,1,11,0,10,5,0,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step79569 : Forces 14 118 12 [3,1,0,11,10,5,0,9,0,7,0,6,2] [] Required := by
  refine priced 51 [(3,p 0x366ad46cc4a0a94730839441c834618830c2),(1,p 0x1b356a2a525044839839ca2c418820c2),(2,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step79570 : Forces 14 118 12 [3,1,0,0,10,5,11,9,0,7,0,6,2] [] Required := by
  refine priced 9999 [(133,p 0x366ad46cd4a05a4e292614929134618830c2),(67,p 0x366ad46cb4a0524e292612929134618830c2),(133,p 0x366ad46cb4a0524e292612928f34618830c2),(867,p 0xd9ab515292812938d24418820c2),(267,p 0x6cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step79571 : Forces 14 118 12 [3,1,0,0,10,5,0,9,11,7,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step79572 : Forces 14 118 12 [3,1,0,0,10,5,0,9,0,7,11,6,2] [] Required := by
  refine priced 10004 [(323,p 0xd9a941528e612729134618830c2),(322,p 0xb94941120e60e728d24418820c2),(645,p 0xa94941120e60e728d24418818c2),(323,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step41431 : Forces 14 118 11 [3,1,0,0,10,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step79567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79568⟩, step79569⟩, True.intro⟩, True.intro⟩, step79570⟩, True.intro⟩, step79571⟩, True.intro⟩, step79572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41432 : Forces 14 118 11 [3,1,0,0,0,5,10,9,0,7,0,6,2] [] Required := by
  refine priced 9996 [(123,p 0x6cd5a8d96940a49c524c4d134618830c2),(494,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(618,p 0x366ad454a4a04a4e44d24418820c2),(246,p 0x366ad454a4a04a4e3cd24418820c2),(124,p 0xb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step41433 : Forces 14 118 11 [3,1,0,0,0,5,0,9,10,7,0,6,2] [] Required := by
  refine priced 10002 [(309,p 0x6cd5a86ad235682e51cc4cf34618830c2),(103,p 0x6cd5a86ad235682a51cc4cf34618828c2),(103,p 0x6cd5a86ad235682a51cc44d34618828c2),(104,p 0x6cd5a86ad22d682a51cc44d34618828c2),(412,p 0x1b356a2641cc3cd24418820c2),(206,p 0x1ce70e18c4)] ?_
  decide +kernel

theorem step41434 : Forces 14 118 11 [3,1,0,0,0,5,0,9,0,7,10,6,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22155 : Forces 14 118 10 [3,1,0,0,0,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step41428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41429⟩, step41430⟩, step41431⟩, True.intro⟩, step41432⟩, True.intro⟩, step41433⟩, True.intro⟩, step41434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22156 : Forces 14 118 10 [3,1,0,0,0,5,0,0,9,7,0,6,2] [] Required := by
  refine priced 10002 [(662,p 0xd9ab50d5a4baa51cc44f34618828c2),(73,p 0xd9ab50d5a4aa649cc3cd24418820c2),(147,p 0xd9ab50d5a4aa641cc3cd24418820c2),(74,p 0xd9ab50b5a4aa641cc3cd24418820c2),(294,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22157 : Forces 14 118 10 [3,1,0,0,0,5,0,0,0,7,9,6,2] [] Required := by
  refine priced 10001 [(476,p 0x36aa241cc3cd24418820c2),(953,p 0x2e9a241cc3cd24318818c2),(476,p 0x2e9a239cc34d24318818c2),(476,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11994 : Forces 14 118 9 [3,1,0,0,0,5,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step22150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22151⟩, step22152⟩, step22153⟩, True.intro⟩, step22154⟩, step22155⟩, step22156⟩, True.intro⟩, step22157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5117 : Forces 14 118 8 [3,1,0,0,0,5,0,0,0,7,0,6,2] [] Required := by
  refine advance 11 13 ?_ step11994
  decide +kernel

end Pure14L118
