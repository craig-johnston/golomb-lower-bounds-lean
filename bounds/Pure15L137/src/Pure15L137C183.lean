import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5898 : Forces 15 137 11 [1,3,0,0,0,8,0,0,6,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa49cc44f34518828c2),(2,p 0x1d5cb524aa641cc3cd24418820c2),(2,p 0x1754a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5899 : Forces 15 137 11 [1,3,10,0,0,8,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step13585 : Forces 15 137 12 [1,3,0,10,0,8,0,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step13586 : Forces 15 137 12 [1,3,11,10,0,8,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step13587 : Forces 15 137 12 [1,3,0,10,11,8,0,0,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(217,p 0x75d39492ea94730939441c83c618830c2),(435,p 0x75d39492ea92730939441c834618830c2),(218,p 0x7592d492a992730739439c82c518828c2)] ?_
  decide +kernel

theorem step24314 : Forces 15 137 13 [1,3,0,10,0,8,11,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24315 : Forces 15 137 13 [1,3,12,10,0,8,11,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step24316 : Forces 15 137 13 [1,3,0,10,12,8,11,0,6,0,0,9,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3ae9ca497290714830941442083c618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step24317 : Forces 15 137 13 [1,3,0,10,0,8,11,12,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step32478 : Forces 15 137 14 [1,3,0,10,0,8,11,0,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32479 : Forces 15 137 14 [1,3,13,10,0,8,11,0,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32480 : Forces 15 137 14 [1,3,0,10,13,8,11,0,6,12,0,9,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step32481 : Forces 15 137 14 [1,3,0,10,0,8,11,13,6,12,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32482 : Forces 15 137 14 [1,3,0,10,0,8,11,0,6,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24318 : Forces 15 137 13 [1,3,0,10,0,8,11,0,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step32478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32479⟩, True.intro⟩, step32480⟩, True.intro⟩, True.intro⟩, step32481⟩, True.intro⟩, True.intro⟩, step32482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24319 : Forces 15 137 13 [1,3,0,10,0,8,11,0,6,0,12,9,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13588 : Forces 15 137 12 [1,3,0,10,0,8,11,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24315⟩, True.intro⟩, step24316⟩, True.intro⟩, True.intro⟩, step24317⟩, True.intro⟩, step24318⟩, step24319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24320 : Forces 15 137 13 [1,3,0,10,0,8,0,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step24321 : Forces 15 137 13 [1,3,12,10,0,8,0,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step24322 : Forces 15 137 13 [1,3,0,10,12,8,0,11,6,0,0,9,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca48b520a94730939441c834618830c2),(322,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step24323 : Forces 15 137 13 [1,3,0,10,0,8,12,11,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step32483 : Forces 15 137 14 [1,3,0,10,0,8,0,11,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step32484 : Forces 15 137 14 [1,3,13,10,0,8,0,11,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32485 : Forces 15 137 14 [1,3,0,10,13,8,0,11,6,12,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step39717 : Forces 15 137 16 [1,3,0,10,0,8,13,11,6,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39718 : Forces 15 137 16 [1,3,15,10,0,8,13,11,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39719 : Forces 15 137 16 [1,3,0,10,15,8,13,11,6,12,0,9,5,2] [] Required := by
  refine priced 9997 [(769,p 0xe9cb50e5a45ad034618830c2),(769,p 0x18c6)] ?_
  decide +kernel

theorem step39720 : Forces 15 137 16 [1,3,0,10,0,8,13,11,6,12,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step37159 : Forces 15 137 15 [1,3,0,10,0,8,13,11,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step39717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39718⟩, True.intro⟩, step39719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32486 : Forces 15 137 14 [1,3,0,10,0,8,13,11,6,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37159
  decide +kernel

theorem step32487 : Forces 15 137 14 [1,3,0,10,0,8,0,11,6,12,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step24324 : Forces 15 137 13 [1,3,0,10,0,8,0,11,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step32483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32484⟩, True.intro⟩, step32485⟩, True.intro⟩, step32486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24325 : Forces 15 137 13 [1,3,0,10,0,8,0,11,6,0,12,9,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1d39491ca41728e626414834618830c2),(333,p 0x192d4914a41320e61e314824418820c2),(667,p 0x172d4914a41320e61e314824418820c2),(333,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step13589 : Forces 15 137 12 [1,3,0,10,0,8,0,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24321⟩, True.intro⟩, step24322⟩, True.intro⟩, step24323⟩, True.intro⟩, True.intro⟩, step24324⟩, step24325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24326 : Forces 15 137 13 [1,3,0,10,0,8,0,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step24327 : Forces 15 137 13 [1,3,12,10,0,8,0,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step24328 : Forces 15 137 13 [1,3,0,10,12,8,0,0,6,11,0,9,5,2] [] Required := by
  refine priced 9997 [(127,p 0x3a72d439692ea94730939441c83c618830c2),(506,p 0x3a72d439692ea94730939441c834618830c2),(126,p 0x3a72d439692ea94730839439c834618830c2),(127,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step32488 : Forces 15 137 14 [1,3,0,10,0,8,12,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32489 : Forces 15 137 14 [1,3,13,10,0,8,12,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32490 : Forces 15 137 14 [1,3,0,10,13,8,12,0,6,11,0,9,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step39721 : Forces 15 137 16 [1,3,0,10,0,8,12,13,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39722 : Forces 15 137 16 [1,3,15,10,0,8,12,13,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step39723 : Forces 15 137 16 [1,3,0,10,15,8,12,13,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step39724 : Forces 15 137 16 [1,3,0,10,0,8,12,13,6,11,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step37160 : Forces 15 137 15 [1,3,0,10,0,8,12,13,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39722⟩, True.intro⟩, step39723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32491 : Forces 15 137 14 [1,3,0,10,0,8,12,13,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37160
  decide +kernel

theorem step32492 : Forces 15 137 14 [1,3,0,10,0,8,12,0,6,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24329 : Forces 15 137 13 [1,3,0,10,0,8,12,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32489⟩, True.intro⟩, step32490⟩, True.intro⟩, True.intro⟩, step32491⟩, True.intro⟩, True.intro⟩, step32492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32493 : Forces 15 137 14 [1,3,0,10,0,8,0,12,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step32494 : Forces 15 137 14 [1,3,13,10,0,8,0,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32495 : Forces 15 137 14 [1,3,0,10,13,8,0,12,6,11,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step39725 : Forces 15 137 16 [1,3,0,10,0,8,13,12,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39726 : Forces 15 137 16 [1,3,15,10,0,8,13,12,6,11,0,9,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step39727 : Forces 15 137 16 [1,3,0,10,15,8,13,12,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step39728 : Forces 15 137 16 [1,3,0,10,0,8,13,12,6,11,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step37161 : Forces 15 137 15 [1,3,0,10,0,8,13,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39726⟩, True.intro⟩, step39727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32496 : Forces 15 137 14 [1,3,0,10,0,8,13,12,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37161
  decide +kernel

theorem step32497 : Forces 15 137 14 [1,3,0,10,0,8,0,12,6,11,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step24330 : Forces 15 137 13 [1,3,0,10,0,8,0,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32494⟩, True.intro⟩, step32495⟩, True.intro⟩, step32496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24331 : Forces 15 137 13 [1,3,0,10,0,8,0,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step13590 : Forces 15 137 12 [1,3,0,10,0,8,0,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step24326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24327⟩, True.intro⟩, step24328⟩, True.intro⟩, step24329⟩, step24330⟩, True.intro⟩, True.intro⟩, step24331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13591 : Forces 15 137 12 [1,3,0,10,0,8,0,0,6,0,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x325a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step5900 : Forces 15 137 11 [1,3,0,10,0,8,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13586⟩, True.intro⟩, step13587⟩, True.intro⟩, step13588⟩, step13589⟩, True.intro⟩, step13590⟩, step13591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13592 : Forces 15 137 12 [1,3,0,0,10,8,0,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e610728f34518828c2),(2,p 0xeae5a9255320e60e728d24418820c2),(2,p 0x5d529492688e73091c318818c2)] ?_
  decide +kernel

theorem step13593 : Forces 15 137 12 [1,3,11,0,10,8,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step13594 : Forces 15 137 12 [1,3,0,11,10,8,0,0,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(217,p 0x75d39492ea94730939441c83c618830c2),(435,p 0x75d39492ea92730939441c834618830c2),(218,p 0x7592d492a992730739439c82c518828c2)] ?_
  decide +kernel

theorem step24332 : Forces 15 137 13 [1,3,0,0,10,8,11,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step24333 : Forces 15 137 13 [1,3,12,0,10,8,11,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step24334 : Forces 15 137 13 [1,3,0,12,10,8,11,0,6,0,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9ca4972907128309414420834618830c2),(1,p 0x1d64b524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step24335 : Forces 15 137 13 [1,3,0,0,10,8,11,12,6,0,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step24336 : Forces 15 137 13 [1,3,0,0,10,8,11,0,6,12,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step24337 : Forces 15 137 13 [1,3,0,0,10,8,11,0,6,0,12,9,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d39492e520e250612828f34618830c2),(238,p 0x5cb524992838d24418820c2),(953,p 0x5ca524992838b1c318818c2)] ?_
  decide +kernel

theorem step13595 : Forces 15 137 12 [1,3,0,0,10,8,11,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24333⟩, step24334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24335⟩, True.intro⟩, step24336⟩, step24337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13596 : Forces 15 137 12 [1,3,0,0,10,8,0,11,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(196,p 0x75d394918a41528e612729134618830c2),(196,p 0x75d394916a41524e612729134618830c2),(196,p 0x75d394916a41524e612728f34618830c2),(98,p 0x1d54a52488e730b1c318818c2),(883,p 0x1954a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step13597 : Forces 15 137 12 [1,3,0,0,10,8,0,0,6,11,0,9,5,2] [] Required := by
  refine priced 10001 [(482,p 0x74e5a872d25d528e612729134618830c2),(241,p 0x74e5a872d25d524e610728f34518828c2),(120,p 0x2d6b2688e73091c318818c2),(482,p 0xb5ac98e73891c318818c2)] ?_
  decide +kernel

theorem step13598 : Forces 15 137 12 [1,3,0,0,10,8,0,0,6,0,11,9,5,2] [] Required := by
  refine priced 9999 [(526,p 0x3a72925d524e612728f34618830c2),(351,p 0x2e5a9255320e60e728d24418820c2),(351,p 0x2e52924d31ce60e728b1c318818c2),(176,p 0x1529492678e730b1c318818c2)] ?_
  decide +kernel

theorem step5901 : Forces 15 137 11 [1,3,0,0,10,8,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13593⟩, step13594⟩, True.intro⟩, True.intro⟩, step13595⟩, step13596⟩, True.intro⟩, step13597⟩, step13598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13599 : Forces 15 137 12 [1,3,0,0,0,8,10,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step13600 : Forces 15 137 12 [1,3,11,0,0,8,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step24338 : Forces 15 137 13 [1,3,0,11,0,8,10,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24339 : Forces 15 137 13 [1,3,12,11,0,8,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step24340 : Forces 15 137 13 [1,3,0,11,12,8,10,0,6,0,0,9,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step24341 : Forces 15 137 13 [1,3,0,11,0,8,10,12,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24342 : Forces 15 137 13 [1,3,0,11,0,8,10,0,6,12,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step24343 : Forces 15 137 13 [1,3,0,11,0,8,10,0,6,0,12,9,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13601 : Forces 15 137 12 [1,3,0,11,0,8,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24339⟩, True.intro⟩, step24340⟩, True.intro⟩, True.intro⟩, step24341⟩, True.intro⟩, step24342⟩, step24343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24344 : Forces 15 137 13 [1,3,0,0,11,8,10,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step24345 : Forces 15 137 13 [1,3,12,0,11,8,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step24346 : Forces 15 137 13 [1,3,0,12,11,8,10,0,6,0,0,9,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step24347 : Forces 15 137 13 [1,3,0,0,11,8,10,12,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24348 : Forces 15 137 13 [1,3,0,0,11,8,10,0,6,12,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step24349 : Forces 15 137 13 [1,3,0,0,11,8,10,0,6,0,12,9,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d39492e520e250612828f34618830c2),(238,p 0x5cb524992838d24418820c2),(953,p 0x5ca524992838b1c318818c2)] ?_
  decide +kernel

theorem step13602 : Forces 15 137 12 [1,3,0,0,11,8,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24345⟩, step24346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24347⟩, True.intro⟩, step24348⟩, step24349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13603 : Forces 15 137 12 [1,3,0,0,0,8,10,11,6,0,0,9,5,2] [] Required := by
  refine priced 10001 [(294,p 0x3ac96a48a520528e44d24418820c2),(882,p 0x1d5cb52452903cd24418820c2),(295,p 0x1d5ca52452903cd24318818c2),(588,p 0x1954a524529034b1c318818c2),(588,p 0x294a162108)] ?_
  decide +kernel

theorem step24350 : Forces 15 137 13 [1,3,0,0,0,8,10,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step24351 : Forces 15 137 13 [1,3,12,0,0,8,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32498 : Forces 15 137 14 [1,3,0,12,0,8,10,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32499 : Forces 15 137 14 [1,3,13,12,0,8,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32500 : Forces 15 137 14 [1,3,0,12,13,8,10,0,6,11,0,9,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step32501 : Forces 15 137 14 [1,3,0,12,0,8,10,13,6,11,0,9,5,2] [] Required := by
  refine priced 10004 [(385,p 0x74e5a872d22d6826414834618830c2),(641,p 0x3a62d42d691e314824418820c2),(512,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step32502 : Forces 15 137 14 [1,3,0,12,0,8,10,0,6,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24352 : Forces 15 137 13 [1,3,0,12,0,8,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32499⟩, True.intro⟩, step32500⟩, True.intro⟩, True.intro⟩, step32501⟩, True.intro⟩, True.intro⟩, step32502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24353 : Forces 15 137 13 [1,3,0,0,12,8,10,0,6,11,0,9,5,2] [] Required := by
  refine priced 9998 [(288,p 0x3a72d439692e520e290612828f34618830c2),(144,p 0x3a72d439692e520e250612828f34618830c2),(287,p 0x3a72d439692e520e250612828f34518828c2),(576,p 0xb5ac990838b1c318818c2),(72,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step24354 : Forces 15 137 13 [1,3,0,0,0,8,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24355 : Forces 15 137 13 [1,3,0,0,0,8,10,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step13604 : Forces 15 137 12 [1,3,0,0,0,8,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step24350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24351⟩, step24352⟩, step24353⟩, True.intro⟩, True.intro⟩, step24354⟩, True.intro⟩, True.intro⟩, step24355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13605 : Forces 15 137 12 [1,3,0,0,0,8,10,0,6,0,11,9,5,2] [] Required := by
  refine priced 10002 [(833,p 0x365a9254941c4a0c3cd24418820c2),(834,p 0x325a924c941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step5902 : Forces 15 137 11 [1,3,0,0,0,8,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13600⟩, step13601⟩, step13602⟩, True.intro⟩, True.intro⟩, step13603⟩, True.intro⟩, step13604⟩, step13605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5903 : Forces 15 137 11 [1,3,0,0,0,8,0,10,6,0,0,9,5,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step5904 : Forces 15 137 11 [1,3,0,0,0,8,0,0,6,10,0,9,5,2] [] Required := by
  refine collision 8 10 11 14 16 ?_
  decide +kernel

theorem step5905 : Forces 15 137 11 [1,3,0,0,0,8,0,0,6,0,10,9,5,2] [] Required := by
  refine priced 10002 [(233,p 0x74e524caa49cc4cf34618830c2),(67,p 0x74e524ba649cc44f34618830c2),(100,p 0x74c524aa649cc44f24418820c2),(767,p 0x5cb524aa641cc3cd24418820c2),(400,p 0x5ca5249a239cc34b1c318818c2),(133,p 0x739c294a)] ?_
  decide +kernel

theorem step2525 : Forces 15 137 10 [1,3,0,0,0,8,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step5898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5899⟩, step5900⟩, step5901⟩, True.intro⟩, step5902⟩, step5903⟩, True.intro⟩, step5904⟩, step5905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2526 : Forces 15 137 10 [1,3,0,0,0,0,8,0,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524b94839344f34518828c2),(2,p 0x75d5cb524a9283913cd24418820c2),(2,p 0x75754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step5906 : Forces 15 137 11 [1,3,9,0,0,0,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a278c41852082902),(2,p 0x3aeae5a9254941c89e68841842082102),(2,p 0x3abaa52924c841c79a2108)] ?_
  decide +kernel

theorem step5907 : Forces 15 137 11 [1,3,9,10,0,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3abae52924c841c79a2948)] ?_
  decide +kernel

theorem step13606 : Forces 15 137 12 [1,3,9,0,10,0,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step13607 : Forces 15 137 12 [1,3,9,11,10,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step37162 : Forces 15 137 15 [1,3,9,0,10,11,8,0,6,0,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step37163 : Forces 15 137 15 [1,3,9,14,10,11,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x75d74c524b948389418420a),(2,p 0x3aeae5a9254941c420c),(2,p 0x1d5d5294926420e)] ?_
  decide +kernel

theorem step37164 : Forces 15 137 15 [1,3,9,0,10,11,8,14,6,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d7572d4914a40a51c78c41852082902),(5,p 0x6d754a5242108)] ?_
  decide +kernel

theorem step37165 : Forces 15 137 15 [1,3,9,0,10,11,8,0,6,14,0,0,5,2] [] Required := by
  refine priced 9997 [(571,p 0x75d396a1cb4972d0714830941478e41872083902),(858,p 0x3a5ad64c841c2108),(571,p 0x325ad6)] ?_
  decide +kernel

theorem step39729 : Forces 15 137 16 [1,3,9,0,10,11,8,0,6,0,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39730 : Forces 15 137 16 [1,3,9,15,10,11,8,0,6,0,14,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step39731 : Forces 15 137 16 [1,3,9,0,10,11,8,15,6,0,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step39732 : Forces 15 137 16 [1,3,9,0,10,11,8,0,6,15,14,0,5,2] [] Required := by
  refine collision 4 7 9 11 29 ?_
  decide +kernel

theorem step39733 : Forces 15 137 16 [1,3,9,0,10,11,8,0,6,0,14,15,5,2] [] Required := by
  refine collision 4 7 10 12 29 ?_
  decide +kernel

theorem step37166 : Forces 15 137 15 [1,3,9,0,10,11,8,0,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step39729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39731⟩, True.intro⟩, step39732⟩, True.intro⟩, step39733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37167 : Forces 15 137 15 [1,3,9,0,10,11,8,0,6,0,0,14,5,2] [] Required := by
  refine collision 4 6 11 14 21 ?_
  decide +kernel

theorem step32503 : Forces 15 137 14 [1,3,9,0,10,11,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step37162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37164⟩, True.intro⟩, step37165⟩, step37166⟩, step37167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24356 : Forces 15 137 13 [1,3,9,0,10,11,8,0,6,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step32503
  decide +kernel

theorem step13608 : Forces 15 137 12 [1,3,9,0,10,11,8,0,6,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step24356
  decide +kernel

theorem step13609 : Forces 15 137 12 [1,3,9,0,10,0,8,11,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xebac96a48b520528e4c831468a41852082902),(526,p 0x3ab94a5063182108),(1053,p 0x195ca528318c)] ?_
  decide +kernel

theorem step13610 : Forces 15 137 12 [1,3,9,0,10,0,8,0,6,11,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step37168 : Forces 15 137 15 [1,3,9,0,10,0,8,0,6,0,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step37169 : Forces 15 137 15 [1,3,9,14,10,0,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39734 : Forces 15 137 16 [1,3,9,0,10,14,8,0,6,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39735 : Forces 15 137 16 [1,3,9,15,10,14,8,0,6,0,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step39736 : Forces 15 137 16 [1,3,9,0,10,14,8,15,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52058a41842082102),(1666,p 0x5294)] ?_
  decide +kernel

theorem step39737 : Forces 15 137 16 [1,3,9,0,10,14,8,0,6,15,11,0,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step39738 : Forces 15 137 16 [1,3,9,0,10,14,8,0,6,0,11,15,5,2] [] Required := by
  refine collision 5 7 11 14 22 ?_
  decide +kernel

theorem step37170 : Forces 15 137 15 [1,3,9,0,10,14,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39736⟩, True.intro⟩, step39737⟩, True.intro⟩, step39738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37171 : Forces 15 137 15 [1,3,9,0,10,0,8,14,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3a73165cb524529044731458a41842082102),(1666,p 0xa528318c)] ?_
  decide +kernel

theorem step39739 : Forces 15 137 16 [1,3,9,0,10,0,8,0,6,14,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step39740 : Forces 15 137 16 [1,3,9,15,10,0,8,0,6,14,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step39741 : Forces 15 137 16 [1,3,9,0,10,15,8,0,6,14,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step39742 : Forces 15 137 16 [1,3,9,0,10,0,8,15,6,14,11,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3a731644731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step39743 : Forces 15 137 16 [1,3,9,0,10,0,8,0,6,14,11,15,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step37172 : Forces 15 137 15 [1,3,9,0,10,0,8,0,6,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step39739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39740⟩, True.intro⟩, step39741⟩, True.intro⟩, step39742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37173 : Forces 15 137 15 [1,3,9,0,10,0,8,0,6,0,11,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x172d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step32504 : Forces 15 137 14 [1,3,9,0,10,0,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step37168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37169⟩, True.intro⟩, step37170⟩, True.intro⟩, step37171⟩, True.intro⟩, step37172⟩, True.intro⟩, step37173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24357 : Forces 15 137 13 [1,3,9,0,10,0,8,0,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step32504
  decide +kernel

theorem step13611 : Forces 15 137 12 [1,3,9,0,10,0,8,0,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step24357
  decide +kernel

theorem step13612 : Forces 15 137 12 [1,3,9,0,10,0,8,0,6,0,0,11,5,2] [] Required := by
  refine priced 73 [(1,p 0x7572d492a4a0e3c731468a41852082902),(10,p 0x7572d49264a0e3c731458841842082102),(7,p 0x5d5294926420e3c63142108),(7,p 0x1529491084063182108)] ?_
  decide +kernel

theorem step5908 : Forces 15 137 11 [1,3,9,0,10,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13607⟩, True.intro⟩, step13608⟩, True.intro⟩, step13609⟩, True.intro⟩, step13610⟩, step13611⟩, step13612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13613 : Forces 15 137 12 [1,3,9,0,0,10,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e25062278c41852082902),(2,p 0x1d7572d492a4a0e21061e68841842082102),(2,p 0xeaea94a49321071a2108)] ?_
  decide +kernel

theorem step13614 : Forces 15 137 12 [1,3,9,11,0,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0xebab96a495250710830f18a40a51852882942),(1667,p 0x3abaa52924c841c314a),(2500,p 0x2e5294)] ?_
  decide +kernel

theorem step13615 : Forces 15 137 12 [1,3,9,0,11,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(450,p 0xebae9ca4972d0714830941478e41872083902),(181,p 0x75d5cb524a92838941868a41852082902),(540,p 0x3abaa52924c841c2108),(631,p 0xeaea94a4894202108),(1441,p 0x5ad6)] ?_
  decide +kernel

theorem step13616 : Forces 15 137 12 [1,3,9,0,0,10,8,11,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x3aeae5a9229481e68841842082102),(476,p 0x1d5d529491a2108),(952,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step13617 : Forces 15 137 12 [1,3,9,0,0,10,8,0,6,11,0,0,5,2] [] Required := by
  refine priced 9998 [(588,p 0xeba72d439692e5a0e29062678c41862083102),(294,p 0x3ab96b51321071a48841842082102),(294,p 0x365ad62508162108),(589,p 0x365ad62108162108),(294,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step13618 : Forces 15 137 12 [1,3,9,0,0,10,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xe9cc59d39492e5a0e29062678e41872083902),(833,p 0xe9cc5972d492a4a0e21061e58841842082102),(278,p 0xe9cc5972d49264a0e21061e58841842082102),(555,p 0xa528294a),(278,p 0x294a)] ?_
  decide +kernel

theorem step13619 : Forces 15 137 12 [1,3,9,0,0,10,8,0,6,0,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step5909 : Forces 15 137 11 [1,3,9,0,0,10,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13614⟩, step13615⟩, True.intro⟩, True.intro⟩, step13616⟩, True.intro⟩, step13617⟩, step13618⟩, step13619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5910 : Forces 15 137 11 [1,3,9,0,0,0,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x195ca5286962108)] ?_
  decide +kernel

theorem step5911 : Forces 15 137 11 [1,3,9,0,0,0,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5884206962108)] ?_
  decide +kernel

theorem step5912 : Forces 15 137 11 [1,3,9,0,0,0,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9254941c89e58a41842082102),(1666,p 0x294a1a294a)] ?_
  decide +kernel

theorem step5913 : Forces 15 137 11 [1,3,9,0,0,0,8,0,6,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084206962108)] ?_
  decide +kernel

theorem step2527 : Forces 15 137 10 [1,3,9,0,0,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5907⟩, step5908⟩, step5909⟩, True.intro⟩, step5910⟩, True.intro⟩, step5911⟩, step5912⟩, step5913⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
