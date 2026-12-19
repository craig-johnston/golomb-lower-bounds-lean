import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5621 : Forces 14 118 9 [1,2,0,0,0,6,0,0,7,0,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5622 : Forces 14 118 9 [1,2,8,0,0,6,0,0,7,0,0,5,4] [] Required := by
  refine priced 9998 [(571,p 0xdb66a925d528e62278c41862083102),(429,p 0xdae52924d11ce61a48841842082102),(286,p 0xdaa52924d11ce61a2108),(143,p 0xdaa52924cf1ce61a2108),(142,p 0xcaa52924cf1ce6162108),(286,p 0x3252944cf1ce6162108),(429,p 0x2e529444739c294a)] ?_
  decide +kernel

theorem step22898 : Forces 14 118 11 [1,2,0,8,0,6,0,0,7,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step22899 : Forces 14 118 11 [1,2,10,8,0,6,0,0,7,0,0,5,4] [] Required := by
  refine priced 10000 [(1667,p 0xdae52924d11ce61a2948),(1666,p 0x32a94a4933c7398314a),(1667,p 0x529444739c294a)] ?_
  decide +kernel

theorem step22900 : Forces 14 118 11 [1,2,0,8,10,6,0,0,7,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6db35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step43344 : Forces 14 118 12 [1,2,0,8,0,6,10,0,7,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step43345 : Forces 14 118 12 [1,2,11,8,0,6,10,0,7,0,0,5,4] [] Required := by
  refine priced 4 [(1,p 0x36b94a49321071a3148),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step43346 : Forces 14 118 12 [1,2,0,8,11,6,10,0,7,0,0,5,4] [] Required := by
  refine priced 10000 [(556,p 0x1b6cd524a948389418420a2c518828c2),(555,p 0x1b6cc524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step43347 : Forces 14 118 12 [1,2,0,8,0,6,10,11,7,0,0,5,4] [] Required := by
  refine priced 9997 [(333,p 0x36d9aa48c520528e294626414834618830c2),(556,p 0xdb65a9229481e314824418820c2),(444,p 0x6d929491e314824418820c2)] ?_
  decide +kernel

theorem step43348 : Forces 14 118 12 [1,2,0,8,0,6,10,0,7,11,0,5,4] [] Required := by
  refine priced 10003 [(233,p 0x366ad435692e520e290622394834618830c2),(232,p 0x366ad435692e520e250622394834518828c2),(233,p 0x366ad435692a520e25061e39482c518828c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step43349 : Forces 14 118 12 [1,2,0,8,0,6,10,0,7,0,11,5,4] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step22901 : Forces 14 118 11 [1,2,0,8,0,6,10,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step43344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43345⟩, True.intro⟩, step43346⟩, True.intro⟩, True.intro⟩, step43347⟩, True.intro⟩, step43348⟩, step43349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43350 : Forces 14 118 12 [1,2,0,8,0,6,0,10,7,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step43351 : Forces 14 118 12 [1,2,11,8,0,6,0,10,7,0,0,5,4] [] Required := by
  refine priced 10001 [(476,p 0x36d9aa48b520a9473111ca40c51862883142),(953,p 0x6d7294914a41320e61a3148)] ?_
  decide +kernel

theorem step43352 : Forces 14 118 12 [1,2,0,8,11,6,0,10,7,0,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step43353 : Forces 14 118 12 [1,2,0,8,0,6,11,10,7,0,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step43354 : Forces 14 118 12 [1,2,0,8,0,6,0,10,7,11,0,5,4] [] Required := by
  refine priced 10002 [(62,p 0x366ad435691ab41728e626414834618828c2),(63,p 0x366ad435691ab41528e622394834518828c2),(625,p 0x366ad4356916b41524e622394834518828c2),(63,p 0x366ad4356916b41524e62239482c518828c2),(312,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step82539 : Forces 14 118 13 [1,2,0,8,0,6,0,10,7,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82540 : Forces 14 118 13 [1,2,12,8,0,6,0,10,7,0,11,5,4] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step82541 : Forces 14 118 13 [1,2,0,8,12,6,0,10,7,0,11,5,4] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step82542 : Forces 14 118 13 [1,2,0,8,0,6,12,10,7,0,11,5,4] [] Required := by
  refine priced 10002 [(357,p 0xd9aa48c520528e294626414834618830c2),(833,p 0x325a9229481e314824418820c2),(120,p 0x1729491a314824418820c2)] ?_
  decide +kernel

theorem step82543 : Forces 14 118 13 [1,2,0,8,0,6,0,10,7,12,11,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43355 : Forces 14 118 12 [1,2,0,8,0,6,0,10,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step82539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82540⟩, True.intro⟩, step82541⟩, True.intro⟩, step82542⟩, True.intro⟩, True.intro⟩, step82543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22902 : Forces 14 118 11 [1,2,0,8,0,6,0,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step43350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43351⟩, True.intro⟩, step43352⟩, True.intro⟩, step43353⟩, True.intro⟩, True.intro⟩, step43354⟩, step43355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22903 : Forces 14 118 11 [1,2,0,8,0,6,0,0,7,10,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d524e622394834518828c2),(527,p 0x6cd5a86ad255524e61e31482c518828c2),(526,p 0x39ce)] ?_
  decide +kernel

theorem step43356 : Forces 14 118 12 [1,2,0,8,0,6,0,0,7,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step43357 : Forces 14 118 12 [1,2,11,8,0,6,0,0,7,0,10,5,4] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step43358 : Forces 14 118 12 [1,2,0,8,11,6,0,0,7,0,10,5,4] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step82544 : Forces 14 118 13 [1,2,0,8,0,6,11,0,7,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82545 : Forces 14 118 13 [1,2,12,8,0,6,11,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step82546 : Forces 14 118 13 [1,2,0,8,12,6,11,0,7,0,10,5,4] [] Required := by
  refine priced 20 [(1,p 0xd9aa4972907128309414420834618828c2),(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step82547 : Forces 14 118 13 [1,2,0,8,0,6,11,12,7,0,10,5,4] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step82548 : Forces 14 118 13 [1,2,0,8,0,6,11,0,7,12,10,5,4] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step43359 : Forces 14 118 12 [1,2,0,8,0,6,11,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step82544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82545⟩, True.intro⟩, step82546⟩, True.intro⟩, True.intro⟩, step82547⟩, True.intro⟩, step82548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82549 : Forces 14 118 13 [1,2,0,8,0,6,0,11,7,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82550 : Forces 14 118 13 [1,2,12,8,0,6,0,11,7,0,10,5,4] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step82551 : Forces 14 118 13 [1,2,0,8,12,6,0,11,7,0,10,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step82552 : Forces 14 118 13 [1,2,0,8,0,6,12,11,7,0,10,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step82553 : Forces 14 118 13 [1,2,0,8,0,6,0,11,7,12,10,5,4] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step43360 : Forces 14 118 12 [1,2,0,8,0,6,0,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step82549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82550⟩, True.intro⟩, step82551⟩, True.intro⟩, step82552⟩, True.intro⟩, True.intro⟩, step82553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43361 : Forces 14 118 12 [1,2,0,8,0,6,0,0,7,11,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step22904 : Forces 14 118 11 [1,2,0,8,0,6,0,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step43356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43357⟩, True.intro⟩, step43358⟩, True.intro⟩, step43359⟩, step43360⟩, True.intro⟩, step43361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12421 : Forces 14 118 10 [1,2,0,8,0,6,0,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step22898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22899⟩, True.intro⟩, step22900⟩, True.intro⟩, step22901⟩, step22902⟩, True.intro⟩, step22903⟩, step22904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5623 : Forces 14 118 9 [1,2,0,8,0,6,0,0,7,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12421
  decide +kernel

theorem step5624 : Forces 14 118 9 [1,2,0,0,8,6,0,0,7,0,0,5,4] [] Required := by
  refine priced 10000 [(190,p 0xdb66a9265524e612728f34618830c2),(381,p 0xdb66a925d524e612728f34618830c2),(191,p 0xdb66a925d524e612728f2c518828c2),(190,p 0xdae52924d11ce60e728b1c318818c2),(286,p 0x6d729492688e73091c318818c2),(286,p 0x5ad6)] ?_
  decide +kernel

theorem step22905 : Forces 14 118 11 [1,2,0,0,0,6,8,0,7,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step22906 : Forces 14 118 11 [1,2,10,0,0,6,8,0,7,0,0,5,4] [] Required := by
  refine priced 10000 [(294,p 0x6db35492a520e25062278c41862083102),(588,p 0x6d72949264a0e21061e58841842082102),(589,p 0x32a94a49321071a2108),(1176,p 0xcaa52922108162108),(294,p 0xbaa52922108162108),(1177,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step43362 : Forces 14 118 12 [1,2,0,10,0,6,8,0,7,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step43363 : Forces 14 118 12 [1,2,11,10,0,6,8,0,7,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step43364 : Forces 14 118 12 [1,2,0,10,11,6,8,0,7,0,0,5,4] [] Required := by
  refine priced 10000 [(556,p 0x1b6cd524a948389418420a2c518828c2),(555,p 0x1b6cc524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step43365 : Forces 14 118 12 [1,2,0,10,0,6,8,11,7,0,0,5,4] [] Required := by
  refine priced 9997 [(333,p 0x36d9aa48c520528e294626414834618830c2),(556,p 0xdb65a9229481e314824418820c2),(444,p 0x6d929491e314824418820c2)] ?_
  decide +kernel

theorem step43366 : Forces 14 118 12 [1,2,0,10,0,6,8,0,7,11,0,5,4] [] Required := by
  refine priced 10003 [(233,p 0x366ad435692e520e290622394834618830c2),(232,p 0x366ad435692e520e250622394834518828c2),(233,p 0x366ad435692a520e25061e39482c518828c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step82554 : Forces 14 118 13 [1,2,0,10,0,6,8,0,7,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82555 : Forces 14 118 13 [1,2,12,10,0,6,8,0,7,0,11,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step82556 : Forces 14 118 13 [1,2,0,10,12,6,8,0,7,0,11,5,4] [] Required := by
  refine priced 20 [(1,p 0xd9aa4972907128309414420834618828c2),(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step82557 : Forces 14 118 13 [1,2,0,10,0,6,8,12,7,0,11,5,4] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step82558 : Forces 14 118 13 [1,2,0,10,0,6,8,0,7,12,11,5,4] [] Required := by
  refine priced 10001 [(313,p 0x2a520e290622394834618828c2),(312,p 0x2a520e25062239482c518828c2),(312,p 0x2a4a0e25061e314824418820c2),(313,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step43367 : Forces 14 118 12 [1,2,0,10,0,6,8,0,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step82554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82555⟩, True.intro⟩, step82556⟩, True.intro⟩, True.intro⟩, step82557⟩, True.intro⟩, step82558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22907 : Forces 14 118 11 [1,2,0,10,0,6,8,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step43362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43363⟩, True.intro⟩, step43364⟩, True.intro⟩, True.intro⟩, step43365⟩, True.intro⟩, step43366⟩, step43367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43368 : Forces 14 118 12 [1,2,0,0,10,6,8,0,7,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step43369 : Forces 14 118 12 [1,2,11,0,10,6,8,0,7,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step43370 : Forces 14 118 12 [1,2,0,11,10,6,8,0,7,0,0,5,4] [] Required := by
  refine priced 10000 [(556,p 0x1b6cd524a948389418420a2c518828c2),(555,p 0x1b6cc524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step43371 : Forces 14 118 12 [1,2,0,0,10,6,8,11,7,0,0,5,4] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step43372 : Forces 14 118 12 [1,2,0,0,10,6,8,0,7,11,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x366ad435692a520e290610828f34518828c2),(454,p 0x366ad435692a520e250610828f2c518828c2),(455,p 0x6cb5a899083891c318818c2)] ?_
  decide +kernel

theorem step43373 : Forces 14 118 12 [1,2,0,0,10,6,8,0,7,0,11,5,4] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step22908 : Forces 14 118 11 [1,2,0,0,10,6,8,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step43368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43369⟩, step43370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43371⟩, True.intro⟩, step43372⟩, step43373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22909 : Forces 14 118 11 [1,2,0,0,0,6,8,10,7,0,0,5,4] [] Required := by
  refine priced 10000 [(247,p 0x6db35491aa40c51c5a8c5533c718838c2),(864,p 0x1b6ca52452903cd24418820c2),(370,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step22910 : Forces 14 118 11 [1,2,0,0,0,6,8,0,7,10,0,5,4] [] Required := by
  refine priced 10002 [(533,p 0x6cd5a86ad254a41c520c44f2c518828c2),(267,p 0x6cd5a86ad254a41c4a0c44f2c518828c2),(267,p 0x6cd5a862d254941c4a0c3cd24418820c2),(266,p 0xc5ac42103491c318818c2),(134,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step43374 : Forces 14 118 12 [1,2,0,0,0,6,8,0,7,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step43375 : Forces 14 118 12 [1,2,11,0,0,6,8,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step82559 : Forces 14 118 13 [1,2,0,11,0,6,8,0,7,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82560 : Forces 14 118 13 [1,2,12,11,0,6,8,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step82561 : Forces 14 118 13 [1,2,0,11,12,6,8,0,7,0,10,5,4] [] Required := by
  refine priced 28 [(1,p 0xd9aa4972907128309414420834618830c2),(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x6cc524a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step82562 : Forces 14 118 13 [1,2,0,11,0,6,8,12,7,0,10,5,4] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step82563 : Forces 14 118 13 [1,2,0,11,0,6,8,0,7,12,10,5,4] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step43376 : Forces 14 118 12 [1,2,0,11,0,6,8,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step82559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82560⟩, True.intro⟩, step82561⟩, True.intro⟩, True.intro⟩, step82562⟩, True.intro⟩, step82563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82564 : Forces 14 118 13 [1,2,0,0,11,6,8,0,7,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step82565 : Forces 14 118 13 [1,2,12,0,11,6,8,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step82566 : Forces 14 118 13 [1,2,0,12,11,6,8,0,7,0,10,5,4] [] Required := by
  refine priced 28 [(1,p 0xd9aa4972907128309414420834618830c2),(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x6cc524a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step82567 : Forces 14 118 13 [1,2,0,0,11,6,8,12,7,0,10,5,4] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step82568 : Forces 14 118 13 [1,2,0,0,11,6,8,0,7,12,10,5,4] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step43377 : Forces 14 118 12 [1,2,0,0,11,6,8,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step82564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82565⟩, step82566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82567⟩, True.intro⟩, step82568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43378 : Forces 14 118 12 [1,2,0,0,0,6,8,11,7,0,10,5,4] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step43379 : Forces 14 118 12 [1,2,0,0,0,6,8,0,7,11,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step22911 : Forces 14 118 11 [1,2,0,0,0,6,8,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step43374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43375⟩, step43376⟩, step43377⟩, True.intro⟩, True.intro⟩, step43378⟩, True.intro⟩, step43379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12422 : Forces 14 118 10 [1,2,0,0,0,6,8,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step22905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22906⟩, step22907⟩, step22908⟩, True.intro⟩, True.intro⟩, step22909⟩, True.intro⟩, step22910⟩, step22911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5625 : Forces 14 118 9 [1,2,0,0,0,6,8,0,7,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12422
  decide +kernel

theorem step22912 : Forces 14 118 11 [1,2,0,0,0,6,0,8,7,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step22913 : Forces 14 118 11 [1,2,10,0,0,6,0,8,7,0,0,5,4] [] Required := by
  refine priced 10002 [(497,p 0x6db354918a41528e62678c41862083102),(186,p 0x6d9294914a41324e61e58841842082102),(62,p 0x6d9294914a41120e61a58841842082102),(187,p 0x6d7294914a41120e61a58841842082102),(186,p 0x32a94a4911ce61a2108),(994,p 0x3252941ce7162108),(186,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step43380 : Forces 14 118 12 [1,2,0,10,0,6,0,8,7,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step43381 : Forces 14 118 12 [1,2,11,10,0,6,0,8,7,0,0,5,4] [] Required := by
  refine priced 10001 [(476,p 0x36d9aa48b520a9473111ca40c51862883142),(953,p 0x6d7294914a41320e61a3148)] ?_
  decide +kernel

theorem step43382 : Forces 14 118 12 [1,2,0,10,11,6,0,8,7,0,0,5,4] [] Required := by
  refine priced 33 [(1,p 0x36d9aa48d520a94730939441c834618830c2),(1,p 0x36d9aa48d520a92730939439c834618830c2),(3,p 0x6d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step43383 : Forces 14 118 12 [1,2,0,10,0,6,11,8,7,0,0,5,4] [] Required := by
  refine priced 42 [(2,p 0x36d9aa48d5205a8e294626414834618830c2),(3,p 0xdae529229481a314824418820c2)] ?_
  decide +kernel

theorem step43384 : Forces 14 118 12 [1,2,0,10,0,6,0,8,7,11,0,5,4] [] Required := by
  refine priced 10002 [(62,p 0x366ad435691ab41728e626414834618828c2),(63,p 0x366ad435691ab41528e622394834518828c2),(625,p 0x366ad4356916b41524e622394834518828c2),(63,p 0x366ad4356916b41524e62239482c518828c2),(312,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step82569 : Forces 14 118 13 [1,2,0,10,0,6,0,8,7,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82570 : Forces 14 118 13 [1,2,12,10,0,6,0,8,7,0,11,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step82571 : Forces 14 118 13 [1,2,0,10,12,6,0,8,7,0,11,5,4] [] Required := by
  refine priced 10003 [(351,p 0xd9aa48d520a94730939441c834618830c2),(351,p 0xd9aa48d520a92730939439c834618830c2),(526,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step82572 : Forces 14 118 13 [1,2,0,10,0,6,12,8,7,0,11,5,4] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step82573 : Forces 14 118 13 [1,2,0,10,0,6,0,8,7,12,11,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43385 : Forces 14 118 12 [1,2,0,10,0,6,0,8,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step82569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82570⟩, True.intro⟩, step82571⟩, True.intro⟩, step82572⟩, True.intro⟩, True.intro⟩, step82573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22914 : Forces 14 118 11 [1,2,0,10,0,6,0,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step43380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43381⟩, True.intro⟩, step43382⟩, True.intro⟩, step43383⟩, True.intro⟩, True.intro⟩, step43384⟩, step43385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22915 : Forces 14 118 11 [1,2,0,0,10,6,0,8,7,0,0,5,4] [] Required := by
  refine priced 10003 [(235,p 0x6db35491aa41528e612729134618830c2),(236,p 0x6db354918a41528e612729134618830c2),(235,p 0x6db354918a41524e612728d34618830c2),(78,p 0x36c94a48a52088e730b1c318818c2),(432,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step22916 : Forces 14 118 11 [1,2,0,0,0,6,10,8,7,0,0,5,4] [] Required := by
  refine priced 10000 [(247,p 0x6db35491aa40c51c5a8c5533c718838c2),(864,p 0x1b6ca52452903cd24418820c2),(370,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step22917 : Forces 14 118 11 [1,2,0,0,0,6,0,8,7,10,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x6cd5a86ad235682a51cc4cf34618828c2),(454,p 0x6cd5a86ad22d682a51cc44d2c518828c2)] ?_
  decide +kernel

theorem step22918 : Forces 14 118 11 [1,2,0,0,0,6,0,8,7,0,10,5,4] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step12423 : Forces 14 118 10 [1,2,0,0,0,6,0,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step22912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22913⟩, step22914⟩, step22915⟩, True.intro⟩, step22916⟩, True.intro⟩, True.intro⟩, step22917⟩, step22918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5626 : Forces 14 118 9 [1,2,0,0,0,6,0,8,7,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12423
  decide +kernel

theorem step5627 : Forces 14 118 9 [1,2,0,0,0,6,0,0,7,8,0,5,4] [] Required := by
  refine priced 10001 [(379,p 0xd9ab50d5a4caa51cc4cf34618830c2),(227,p 0xd9ab50d5a4baa49cc44f34518828c2),(227,p 0xd9ab50d5a4aa649cc3cd24418820c2),(152,p 0x6cd5a8aa641cc3cd24418820c2),(303,p 0xc5ac89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step22919 : Forces 14 118 11 [1,2,0,0,0,6,0,0,7,0,8,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22920 : Forces 14 118 11 [1,2,10,0,0,6,0,0,7,0,8,5,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step43386 : Forces 14 118 12 [1,2,0,10,0,6,0,0,7,0,8,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step43387 : Forces 14 118 12 [1,2,11,10,0,6,0,0,7,0,8,5,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step43388 : Forces 14 118 12 [1,2,0,10,11,6,0,0,7,0,8,5,4] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step43389 : Forces 14 118 12 [1,2,0,10,0,6,11,0,7,0,8,5,4] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step82574 : Forces 14 118 13 [1,2,0,10,0,6,0,11,7,0,8,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82575 : Forces 14 118 13 [1,2,12,10,0,6,0,11,7,0,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step82576 : Forces 14 118 13 [1,2,0,10,12,6,0,11,7,0,8,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step82577 : Forces 14 118 13 [1,2,0,10,0,6,12,11,7,0,8,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step82578 : Forces 14 118 13 [1,2,0,10,0,6,0,11,7,12,8,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43390 : Forces 14 118 12 [1,2,0,10,0,6,0,11,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step82574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82575⟩, True.intro⟩, step82576⟩, True.intro⟩, step82577⟩, True.intro⟩, True.intro⟩, step82578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43391 : Forces 14 118 12 [1,2,0,10,0,6,0,0,7,11,8,5,4] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step22921 : Forces 14 118 11 [1,2,0,10,0,6,0,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step43386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43387⟩, True.intro⟩, step43388⟩, True.intro⟩, step43389⟩, step43390⟩, True.intro⟩, step43391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43392 : Forces 14 118 12 [1,2,0,0,10,6,0,0,7,0,8,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step43393 : Forces 14 118 12 [1,2,11,0,10,6,0,0,7,0,8,5,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step43394 : Forces 14 118 12 [1,2,0,11,10,6,0,0,7,0,8,5,4] [] Required := by
  refine priced 21 [(1,p 0x1b354932a92730939441c834618830c2),(1,p 0x1b35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step43395 : Forces 14 118 12 [1,2,0,0,10,6,11,0,7,0,8,5,4] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step43396 : Forces 14 118 12 [1,2,0,0,10,6,0,11,7,0,8,5,4] [] Required := by
  refine priced 10000 [(370,p 0x1b35491aa41728e612729134618830c2),(124,p 0x1b35491aa41524e612729134618830c2),(62,p 0x1b354918a41524e612729134618830c2),(123,p 0x1b354918a41524e612728f34618830c2),(617,p 0xa52878e73091c318818c2)] ?_
  decide +kernel

theorem step43397 : Forces 14 118 12 [1,2,0,0,10,6,0,0,7,11,8,5,4] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step22922 : Forces 14 118 11 [1,2,0,0,10,6,0,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step43392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43393⟩, step43394⟩, True.intro⟩, True.intro⟩, step43395⟩, step43396⟩, True.intro⟩, step43397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43398 : Forces 14 118 12 [1,2,0,0,0,6,10,0,7,0,8,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step43399 : Forces 14 118 12 [1,2,11,0,0,6,10,0,7,0,8,5,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step82579 : Forces 14 118 13 [1,2,0,11,0,6,10,0,7,0,8,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82580 : Forces 14 118 13 [1,2,12,11,0,6,10,0,7,0,8,5,4] [] Required := by
  refine priced 3 [(1,p 0xb94a49321071a2948)] ?_
  decide +kernel

theorem step159590 : Forces 14 118 15 [1,2,0,11,12,6,10,0,7,0,8,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159591 : Forces 14 118 15 [1,2,14,11,12,6,10,0,7,0,8,5,4] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step173242 : Forces 14 118 16 [1,2,0,11,12,6,10,14,7,0,8,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173243 : Forces 14 118 16 [1,2,15,11,12,6,10,14,7,0,8,5,4] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step173244 : Forces 14 118 16 [1,2,0,11,12,6,10,14,7,15,8,5,4] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step159592 : Forces 14 118 15 [1,2,0,11,12,6,10,14,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step173242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159593 : Forces 14 118 15 [1,2,0,11,12,6,10,0,7,14,8,5,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step130767 : Forces 14 118 14 [1,2,0,11,12,6,10,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step159590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159592⟩, True.intro⟩, step159593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82581 : Forces 14 118 13 [1,2,0,11,12,6,10,0,7,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step130767
  decide +kernel

theorem step82582 : Forces 14 118 13 [1,2,0,11,0,6,10,12,7,0,8,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step82583 : Forces 14 118 13 [1,2,0,11,0,6,10,0,7,12,8,5,4] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step43400 : Forces 14 118 12 [1,2,0,11,0,6,10,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step82579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82580⟩, True.intro⟩, step82581⟩, True.intro⟩, True.intro⟩, step82582⟩, True.intro⟩, step82583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43401 : Forces 14 118 12 [1,2,0,0,11,6,10,0,7,0,8,5,4] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step43402 : Forces 14 118 12 [1,2,0,0,0,6,10,11,7,0,8,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cc524529044d24418820c2),(1,p 0x52943491c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step43403 : Forces 14 118 12 [1,2,0,0,0,6,10,0,7,11,8,5,4] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step22923 : Forces 14 118 11 [1,2,0,0,0,6,10,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step43398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43399⟩, step43400⟩, step43401⟩, True.intro⟩, True.intro⟩, step43402⟩, True.intro⟩, step43403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22924 : Forces 14 118 11 [1,2,0,0,0,6,0,10,7,0,8,5,4] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step22925 : Forces 14 118 11 [1,2,0,0,0,6,0,0,7,10,8,5,4] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step12424 : Forces 14 118 10 [1,2,0,0,0,6,0,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step22919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22920⟩, step22921⟩, step22922⟩, True.intro⟩, step22923⟩, step22924⟩, True.intro⟩, step22925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5628 : Forces 14 118 9 [1,2,0,0,0,6,0,0,7,0,8,5,4] [] Required := by
  refine advance 11 13 ?_ step12424
  decide +kernel

theorem step2410 : Forces 14 118 8 [1,2,0,0,0,6,0,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step5621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5622⟩, step5623⟩, step5624⟩, True.intro⟩, step5625⟩, step5626⟩, True.intro⟩, step5627⟩, step5628⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
