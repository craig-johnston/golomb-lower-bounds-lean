import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17902 : Forces 14 118 10 [1,7,0,3,0,0,0,0,5,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step17903 : Forces 14 118 10 [1,7,9,3,0,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x1b54a5249a279a2948)] ?_
  decide +kernel

theorem step17904 : Forces 14 118 10 [1,7,0,3,9,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 10005 [(896,p 0xdb66a925d54c8314398834518828c2),(149,p 0x3652944d33c631431882c418820c2),(448,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step33662 : Forces 14 118 11 [1,7,0,3,0,9,0,0,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step33663 : Forces 14 118 11 [1,7,10,3,0,9,0,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(1667,p 0xdae52924d11ce61a2948),(1666,p 0xcaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step33664 : Forces 14 118 11 [1,7,0,3,10,9,0,0,5,0,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x6db354932a92730939441c834618830c2),(1,p 0x6db35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step64380 : Forces 14 118 12 [1,7,0,3,0,9,10,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step64381 : Forces 14 118 12 [1,7,11,3,0,9,10,0,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step64382 : Forces 14 118 12 [1,7,0,3,11,9,10,0,5,0,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa4972907128309414420834618830c2),(1,p 0x36d9aa4972907128309414420834518828c2),(2,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step111325 : Forces 14 118 13 [1,7,0,3,0,9,10,11,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111326 : Forces 14 118 13 [1,7,12,3,0,9,10,11,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step111327 : Forces 14 118 13 [1,7,0,3,12,9,10,11,5,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step111328 : Forces 14 118 13 [1,7,0,3,0,9,10,11,5,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad22d682239482c518828c2),(417,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step111329 : Forces 14 118 13 [1,7,0,3,0,9,10,11,5,0,12,4,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step64383 : Forces 14 118 12 [1,7,0,3,0,9,10,11,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step111325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111326⟩, True.intro⟩, step111327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111328⟩, step111329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64384 : Forces 14 118 12 [1,7,0,3,0,9,10,0,5,11,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad431692a520e25061e39482c518828c2),(1,p 0x366ad431692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step111330 : Forces 14 118 13 [1,7,0,3,0,9,10,0,5,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step111331 : Forces 14 118 13 [1,7,12,3,0,9,10,0,5,0,11,4,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step111332 : Forces 14 118 13 [1,7,0,3,12,9,10,0,5,0,11,4,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step111333 : Forces 14 118 13 [1,7,0,3,0,9,10,12,5,0,11,4,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step111334 : Forces 14 118 13 [1,7,0,3,0,9,10,0,5,12,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step64385 : Forces 14 118 12 [1,7,0,3,0,9,10,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step111330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111331⟩, True.intro⟩, step111332⟩, True.intro⟩, True.intro⟩, step111333⟩, True.intro⟩, step111334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33665 : Forces 14 118 11 [1,7,0,3,0,9,10,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step64380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64381⟩, True.intro⟩, step64382⟩, True.intro⟩, True.intro⟩, step64383⟩, True.intro⟩, step64384⟩, step64385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64386 : Forces 14 118 12 [1,7,0,3,0,9,0,10,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step64387 : Forces 14 118 12 [1,7,11,3,0,9,0,10,5,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48b520a92730f1ca40c51852882942),(1,p 0x36a94a4931ce6162948)] ?_
  decide +kernel

theorem step64388 : Forces 14 118 12 [1,7,0,3,11,9,0,10,5,0,0,4,2] [] Required := by
  refine priced 10004 [(234,p 0x36d9aa48b520a92730939449c834618830c2),(78,p 0x36d9aa48b520a92730839439c834618830c2),(547,p 0x36d9aa48b520a92730839439c834518828c2),(79,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step111335 : Forces 14 118 13 [1,7,0,3,0,9,11,10,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111336 : Forces 14 118 13 [1,7,12,3,0,9,11,10,5,0,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step111337 : Forces 14 118 13 [1,7,0,3,12,9,11,10,5,0,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step111338 : Forces 14 118 13 [1,7,0,3,0,9,11,10,5,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad22d682239482c518828c2),(417,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step149697 : Forces 14 118 14 [1,7,0,3,0,9,11,10,5,0,12,4,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149698 : Forces 14 118 14 [1,7,13,3,0,9,11,10,5,0,12,4,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step149699 : Forces 14 118 14 [1,7,0,3,13,9,11,10,5,0,12,4,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step149700 : Forces 14 118 14 [1,7,0,3,0,9,11,10,5,13,12,4,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step111339 : Forces 14 118 13 [1,7,0,3,0,9,11,10,5,0,12,4,2] [] Required := by
  refine splitGap ?_ step149697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149698⟩, True.intro⟩, step149699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64389 : Forces 14 118 12 [1,7,0,3,0,9,11,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step111335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111336⟩, True.intro⟩, step111337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111338⟩, step111339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64390 : Forces 14 118 12 [1,7,0,3,0,9,0,10,5,11,0,4,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step64391 : Forces 14 118 12 [1,7,0,3,0,9,0,10,5,0,11,4,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step33666 : Forces 14 118 11 [1,7,0,3,0,9,0,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step64386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64387⟩, True.intro⟩, step64388⟩, True.intro⟩, step64389⟩, True.intro⟩, True.intro⟩, step64390⟩, step64391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33667 : Forces 14 118 11 [1,7,0,3,0,9,0,0,5,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d524e61e394834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step64392 : Forces 14 118 12 [1,7,0,3,0,9,0,0,5,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step64393 : Forces 14 118 12 [1,7,11,3,0,9,0,0,5,0,10,4,2] [] Required := by
  refine collision 2 4 10 12 14 ?_
  decide +kernel

theorem step64394 : Forces 14 118 12 [1,7,0,3,11,9,0,0,5,0,10,4,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step64395 : Forces 14 118 12 [1,7,0,3,0,9,11,0,5,0,10,4,2] [] Required := by
  refine priced 10000 [(741,p 0x1b35492a4a0e25061e394834518828c2),(370,p 0x1b35492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step64396 : Forces 14 118 12 [1,7,0,3,0,9,0,11,5,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step64397 : Forces 14 118 12 [1,7,0,3,0,9,0,0,5,11,10,4,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step33668 : Forces 14 118 11 [1,7,0,3,0,9,0,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step64392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64393⟩, True.intro⟩, step64394⟩, True.intro⟩, step64395⟩, step64396⟩, True.intro⟩, step64397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17905 : Forces 14 118 10 [1,7,0,3,0,9,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step33662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33663⟩, True.intro⟩, step33664⟩, True.intro⟩, step33665⟩, step33666⟩, True.intro⟩, step33667⟩, step33668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33669 : Forces 14 118 11 [1,7,0,3,0,0,9,0,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33670 : Forces 14 118 11 [1,7,10,3,0,0,9,0,5,0,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x6db2d492a520e4cf18a40a51852882942),(1,p 0xdae52924c841c79a2948)] ?_
  decide +kernel

theorem step33671 : Forces 14 118 11 [1,7,0,3,10,0,9,0,5,0,0,4,2] [] Required := by
  refine priced 4999 [(345,p 0x6db35492e520e4c8314398834518828c2),(172,p 0x6db2d492a4a0e44731439882c518828c2),(345,p 0x16b588420318c)] ?_
  decide +kernel

theorem step64398 : Forces 14 118 12 [1,7,0,3,0,10,9,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step64399 : Forces 14 118 12 [1,7,11,3,0,10,9,0,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step64400 : Forces 14 118 12 [1,7,0,3,11,10,9,0,5,0,0,4,2] [] Required := by
  refine priced 9997 [(189,p 0x36d9aa497290712830941442083c618830c2),(566,p 0x1b6cd524b948389418420a34518828c2),(188,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step111340 : Forces 14 118 13 [1,7,0,3,0,10,9,11,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111341 : Forces 14 118 13 [1,7,12,3,0,10,9,11,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step111342 : Forces 14 118 13 [1,7,0,3,12,10,9,11,5,0,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step111343 : Forces 14 118 13 [1,7,0,3,0,10,9,11,5,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad22d682239482c518828c2),(417,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step111344 : Forces 14 118 13 [1,7,0,3,0,10,9,11,5,0,12,4,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step64401 : Forces 14 118 12 [1,7,0,3,0,10,9,11,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step111340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111341⟩, True.intro⟩, step111342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111343⟩, step111344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64402 : Forces 14 118 12 [1,7,0,3,0,10,9,0,5,11,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad431692a520e25061e39482c518828c2),(1,p 0x366ad431692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step111345 : Forces 14 118 13 [1,7,0,3,0,10,9,0,5,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step111346 : Forces 14 118 13 [1,7,12,3,0,10,9,0,5,0,11,4,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step111347 : Forces 14 118 13 [1,7,0,3,12,10,9,0,5,0,11,4,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step111348 : Forces 14 118 13 [1,7,0,3,0,10,9,12,5,0,11,4,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step111349 : Forces 14 118 13 [1,7,0,3,0,10,9,0,5,12,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step64403 : Forces 14 118 12 [1,7,0,3,0,10,9,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step111345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111346⟩, True.intro⟩, step111347⟩, True.intro⟩, True.intro⟩, step111348⟩, True.intro⟩, step111349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33672 : Forces 14 118 11 [1,7,0,3,0,10,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step64398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64399⟩, True.intro⟩, step64400⟩, True.intro⟩, True.intro⟩, step64401⟩, True.intro⟩, step64402⟩, step64403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64404 : Forces 14 118 12 [1,7,0,3,0,0,9,10,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step64405 : Forces 14 118 12 [1,7,11,3,0,0,9,10,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step64406 : Forces 14 118 12 [1,7,0,3,11,0,9,10,5,0,0,4,2] [] Required := by
  refine priced 4999 [(115,p 0x36d9aa48b520528e4c8314418834518828c2),(230,p 0x36d9aa48b520528e4c8314398834518828c2),(115,p 0x1b6cb52452904c831439882c518828c2),(57,p 0x1b6cb524529044731439882c518828c2)] ?_
  decide +kernel

theorem step111350 : Forces 14 118 13 [1,7,0,3,0,11,9,10,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111351 : Forces 14 118 13 [1,7,12,3,0,11,9,10,5,0,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step111352 : Forces 14 118 13 [1,7,0,3,12,11,9,10,5,0,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step111353 : Forces 14 118 13 [1,7,0,3,0,11,9,10,5,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad22d682239482c518828c2),(417,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step149701 : Forces 14 118 14 [1,7,0,3,0,11,9,10,5,0,12,4,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149702 : Forces 14 118 14 [1,7,13,3,0,11,9,10,5,0,12,4,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step149703 : Forces 14 118 14 [1,7,0,3,13,11,9,10,5,0,12,4,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step149704 : Forces 14 118 14 [1,7,0,3,0,11,9,10,5,13,12,4,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step111354 : Forces 14 118 13 [1,7,0,3,0,11,9,10,5,0,12,4,2] [] Required := by
  refine splitGap ?_ step149701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149702⟩, True.intro⟩, step149703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64407 : Forces 14 118 12 [1,7,0,3,0,11,9,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step111350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111351⟩, True.intro⟩, step111352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111353⟩, step111354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64408 : Forces 14 118 12 [1,7,0,3,0,0,9,10,5,11,0,4,2] [] Required := by
  refine priced 10001 [(545,p 0x1b356a1ab48b5a09a239482c518828c2),(91,p 0xd9ab50b5a499e39482c518828c2),(455,p 0xd9ab50b5a499e39482c418820c2),(182,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step64409 : Forces 14 118 12 [1,7,0,3,0,0,9,10,5,0,11,4,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step33673 : Forces 14 118 11 [1,7,0,3,0,0,9,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step64404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64405⟩, True.intro⟩, step64406⟩, step64407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64408⟩, step64409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33674 : Forces 14 118 11 [1,7,0,3,0,0,9,0,5,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step64410 : Forces 14 118 12 [1,7,0,3,0,0,9,0,5,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step64411 : Forces 14 118 12 [1,7,11,3,0,0,9,0,5,0,10,4,2] [] Required := by
  refine collision 2 4 10 12 14 ?_
  decide +kernel

theorem step64412 : Forces 14 118 12 [1,7,0,3,11,0,9,0,5,0,10,4,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step64413 : Forces 14 118 12 [1,7,0,3,0,11,9,0,5,0,10,4,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2)] ?_
  decide +kernel

theorem step64414 : Forces 14 118 12 [1,7,0,3,0,0,9,11,5,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step64415 : Forces 14 118 12 [1,7,0,3,0,0,9,0,5,11,10,4,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step33675 : Forces 14 118 11 [1,7,0,3,0,0,9,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step64410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64411⟩, True.intro⟩, step64412⟩, step64413⟩, True.intro⟩, step64414⟩, True.intro⟩, step64415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17906 : Forces 14 118 10 [1,7,0,3,0,0,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step33669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33670⟩, True.intro⟩, step33671⟩, step33672⟩, True.intro⟩, step33673⟩, True.intro⟩, step33674⟩, step33675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33676 : Forces 14 118 11 [1,7,0,3,0,0,0,9,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step33677 : Forces 14 118 11 [1,7,10,3,0,0,0,9,5,0,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x6db294914a41344d18a40a51852882942),(1,p 0xdaa52922948267962948)] ?_
  decide +kernel

theorem step33678 : Forces 14 118 11 [1,7,0,3,10,0,0,9,5,0,0,4,2] [] Required := by
  refine priced 10004 [(244,p 0x6db354918a4154c9314418834618830c2),(488,p 0x6db354916a4154c8314398834518828c2),(244,p 0x6db2d4914a41344731439882c518828c2),(487,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step64416 : Forces 14 118 12 [1,7,0,3,0,10,0,9,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step64417 : Forces 14 118 12 [1,7,11,3,0,10,0,9,5,0,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step64418 : Forces 14 118 12 [1,7,0,3,11,10,0,9,5,0,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step111355 : Forces 14 118 13 [1,7,0,3,0,10,11,9,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111356 : Forces 14 118 13 [1,7,12,3,0,10,11,9,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step111357 : Forces 14 118 13 [1,7,0,3,12,10,11,9,5,0,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step111358 : Forces 14 118 13 [1,7,0,3,0,10,11,9,5,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad22d682239482c518828c2),(417,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step149705 : Forces 14 118 14 [1,7,0,3,0,10,11,9,5,0,12,4,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149706 : Forces 14 118 14 [1,7,13,3,0,10,11,9,5,0,12,4,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step149707 : Forces 14 118 14 [1,7,0,3,13,10,11,9,5,0,12,4,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step149708 : Forces 14 118 14 [1,7,0,3,0,10,11,9,5,13,12,4,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step111359 : Forces 14 118 13 [1,7,0,3,0,10,11,9,5,0,12,4,2] [] Required := by
  refine splitGap ?_ step149705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149706⟩, True.intro⟩, step149707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64419 : Forces 14 118 12 [1,7,0,3,0,10,11,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step111355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111356⟩, True.intro⟩, step111357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111358⟩, step111359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64420 : Forces 14 118 12 [1,7,0,3,0,10,0,9,5,11,0,4,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step111360 : Forces 14 118 13 [1,7,0,3,0,10,0,9,5,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111361 : Forces 14 118 13 [1,7,12,3,0,10,0,9,5,0,11,4,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step111362 : Forces 14 118 13 [1,7,0,3,12,10,0,9,5,0,11,4,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step149709 : Forces 14 118 14 [1,7,0,3,0,10,12,9,5,0,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149710 : Forces 14 118 14 [1,7,13,3,0,10,12,9,5,0,11,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step149711 : Forces 14 118 14 [1,7,0,3,13,10,12,9,5,0,11,4,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step149712 : Forces 14 118 14 [1,7,0,3,0,10,12,9,5,13,11,4,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step111363 : Forces 14 118 13 [1,7,0,3,0,10,12,9,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step149709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149710⟩, True.intro⟩, step149711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111364 : Forces 14 118 13 [1,7,0,3,0,10,0,9,5,12,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step64421 : Forces 14 118 12 [1,7,0,3,0,10,0,9,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step111360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111361⟩, True.intro⟩, step111362⟩, True.intro⟩, step111363⟩, True.intro⟩, True.intro⟩, step111364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33679 : Forces 14 118 11 [1,7,0,3,0,10,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step64416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64417⟩, True.intro⟩, step64418⟩, True.intro⟩, step64419⟩, True.intro⟩, True.intro⟩, step64420⟩, step64421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64422 : Forces 14 118 12 [1,7,0,3,0,0,10,9,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step64423 : Forces 14 118 12 [1,7,11,3,0,0,10,9,5,0,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step64424 : Forces 14 118 12 [1,7,0,3,11,0,10,9,5,0,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step111365 : Forces 14 118 13 [1,7,0,3,0,11,10,9,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111366 : Forces 14 118 13 [1,7,12,3,0,11,10,9,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step111367 : Forces 14 118 13 [1,7,0,3,12,11,10,9,5,0,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step111368 : Forces 14 118 13 [1,7,0,3,0,11,10,9,5,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad22d682239482c518828c2),(417,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step149713 : Forces 14 118 14 [1,7,0,3,0,11,10,9,5,0,12,4,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149714 : Forces 14 118 14 [1,7,13,3,0,11,10,9,5,0,12,4,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step149715 : Forces 14 118 14 [1,7,0,3,13,11,10,9,5,0,12,4,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step149716 : Forces 14 118 14 [1,7,0,3,0,11,10,9,5,13,12,4,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step111369 : Forces 14 118 13 [1,7,0,3,0,11,10,9,5,0,12,4,2] [] Required := by
  refine splitGap ?_ step149713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149714⟩, True.intro⟩, step149715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64425 : Forces 14 118 12 [1,7,0,3,0,11,10,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step111365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111366⟩, True.intro⟩, step111367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111368⟩, step111369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64426 : Forces 14 118 12 [1,7,0,3,0,0,10,9,5,11,0,4,2] [] Required := by
  refine priced 10001 [(545,p 0x1b356a1ab48b5a09a239482c518828c2),(91,p 0xd9ab50b5a499e39482c518828c2),(455,p 0xd9ab50b5a499e39482c418820c2),(182,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step111370 : Forces 14 118 13 [1,7,0,3,0,0,10,9,5,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step111371 : Forces 14 118 13 [1,7,12,3,0,0,10,9,5,0,11,4,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step111372 : Forces 14 118 13 [1,7,0,3,12,0,10,9,5,0,11,4,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step149717 : Forces 14 118 14 [1,7,0,3,0,12,10,9,5,0,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149718 : Forces 14 118 14 [1,7,13,3,0,12,10,9,5,0,11,4,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step149719 : Forces 14 118 14 [1,7,0,3,13,12,10,9,5,0,11,4,2] [] Required := by
  refine priced 10005 [(312,p 0xd9aa48b520528e34618830c2),(313,p 0xd9aa48b520528e34518828c2),(313,p 0x6cd5245a9034518828c2)] ?_
  decide +kernel

theorem step149720 : Forces 14 118 14 [1,7,0,3,0,12,10,9,5,13,11,4,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step111373 : Forces 14 118 13 [1,7,0,3,0,12,10,9,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step149717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149718⟩, True.intro⟩, step149719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111374 : Forces 14 118 13 [1,7,0,3,0,0,10,9,5,12,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step64427 : Forces 14 118 12 [1,7,0,3,0,0,10,9,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step111370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111371⟩, True.intro⟩, step111372⟩, step111373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33680 : Forces 14 118 11 [1,7,0,3,0,0,10,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step64422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64423⟩, True.intro⟩, step64424⟩, step64425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64426⟩, step64427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33681 : Forces 14 118 11 [1,7,0,3,0,0,0,9,5,10,0,4,2] [] Required := by
  refine priced 9998 [(795,p 0x6cd5a86ad22d682a9a2394834518828c2),(228,p 0x366ad42d692689a314824418820c2),(113,p 0x1b2d6a2689a294824418820c2),(341,p 0x1e318c)] ?_
  decide +kernel

theorem step33682 : Forces 14 118 11 [1,7,0,3,0,0,0,9,5,0,10,4,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step17907 : Forces 14 118 10 [1,7,0,3,0,0,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step33676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33677⟩, True.intro⟩, step33678⟩, step33679⟩, step33680⟩, True.intro⟩, True.intro⟩, step33681⟩, step33682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17908 : Forces 14 118 10 [1,7,0,3,0,0,0,0,5,9,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4baaaa2394834518828c2),(527,p 0xd9ab50d5a4aaa99e31482c518828c2)] ?_
  decide +kernel

theorem step33683 : Forces 14 118 11 [1,7,0,3,0,0,0,0,5,0,9,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step33684 : Forces 14 118 11 [1,7,10,3,0,0,0,0,5,0,9,4,2] [] Required := by
  refine collision 2 4 10 12 13 ?_
  decide +kernel

theorem step33685 : Forces 14 118 11 [1,7,0,3,10,0,0,0,5,0,9,4,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step33686 : Forces 14 118 11 [1,7,0,3,0,10,0,0,5,0,9,4,2] [] Required := by
  refine priced 9 [(1,p 0x366a9255324e61e39482c518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step33687 : Forces 14 118 11 [1,7,0,3,0,0,10,0,5,0,9,4,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step33688 : Forces 14 118 11 [1,7,0,3,0,0,0,10,5,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step33689 : Forces 14 118 11 [1,7,0,3,0,0,0,0,5,10,9,4,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step17909 : Forces 14 118 10 [1,7,0,3,0,0,0,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step33683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33684⟩, True.intro⟩, step33685⟩, step33686⟩, step33687⟩, step33688⟩, True.intro⟩, step33689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8696 : Forces 14 118 9 [1,7,0,3,0,0,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step17902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17903⟩, True.intro⟩, step17904⟩, step17905⟩, step17906⟩, step17907⟩, True.intro⟩, step17908⟩, step17909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3622 : Forces 14 118 8 [1,7,0,3,0,0,0,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step8696
  decide +kernel

theorem step3623 : Forces 14 118 8 [1,0,7,3,0,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1b6cd524aaa99e394818a3162882),(238,p 0x1b6cb524aa699a314814a3122082),(238,p 0x1b54a524aa699a314814a3122082),(239,p 0xdaa52924d13cb14a4122082)] ?_
  decide +kernel

theorem step3624 : Forces 14 118 8 [1,0,0,3,7,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0x1b6cd524baa99062873106962882),(217,p 0x3652944d13c631438e1882)] ?_
  decide +kernel

theorem step8697 : Forces 14 118 9 [1,0,0,3,0,7,0,0,5,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc4472906962882),(2,p 0x1b6ca524aa641cc3c62904922082),(2,p 0x1b294a2688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step33690 : Forces 14 118 11 [1,8,0,3,0,7,0,0,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step33691 : Forces 14 118 11 [1,8,10,3,0,7,0,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(909,p 0x6db35492aa92730f1ca40c51852882942),(455,p 0xdaa52924d31ce6162948)] ?_
  decide +kernel

theorem step33692 : Forces 14 118 11 [1,8,0,3,10,7,0,0,5,0,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x6db354932a92730939441c834618830c2),(1,p 0x6db35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step33693 : Forces 14 118 11 [1,8,0,3,0,7,10,0,5,0,0,4,2] [] Required := by
  refine priced 10005 [(119,p 0x6db354936520e29062649483c618830c2),(39,p 0x6db31492a4a0e25061e394834518828c2),(909,p 0x6db31492a4a0e25061e39482c418820c2),(40,p 0x6db2d492a4a0e25061e39482c418820c2),(237,p 0x6d52949264a0e21061a314824418820c2)] ?_
  decide +kernel

theorem step64428 : Forces 14 118 12 [1,8,0,3,0,7,0,10,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step64429 : Forces 14 118 12 [1,8,11,3,0,7,0,10,5,0,0,4,2] [] Required := by
  refine priced 10001 [(54,p 0x36d9aa48d520a92731324a40e51862883142),(707,p 0x36d9aa48b520a92730f1ca40c51852882942),(163,p 0x6d529492639cc3462902946),(435,p 0x36a94a4931ce6162948),(163,p 0x36a94a4911ce6162948)] ?_
  decide +kernel

theorem step64430 : Forces 14 118 12 [1,8,0,3,11,7,0,10,5,0,0,4,2] [] Required := by
  refine priced 10004 [(234,p 0x36d9aa48b520a92730939449c834618830c2),(78,p 0x36d9aa48b520a92730839439c834618830c2),(547,p 0x36d9aa48b520a92730839439c834518828c2),(79,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step64431 : Forces 14 118 12 [1,8,0,3,0,7,11,10,5,0,0,4,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9229481e39482c418820c2)] ?_
  decide +kernel

theorem step64432 : Forces 14 118 12 [1,8,0,3,0,7,0,10,5,11,0,4,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step64433 : Forces 14 118 12 [1,8,0,3,0,7,0,10,5,0,11,4,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step33694 : Forces 14 118 11 [1,8,0,3,0,7,0,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step64428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64429⟩, True.intro⟩, step64430⟩, True.intro⟩, step64431⟩, True.intro⟩, True.intro⟩, step64432⟩, step64433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33695 : Forces 14 118 11 [1,8,0,3,0,7,0,0,5,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d524e61e394834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step33696 : Forces 14 118 11 [1,8,0,3,0,7,0,0,5,0,10,4,2] [] Required := by
  refine priced 10000 [(741,p 0x366a9255324e61e394834518828c2),(370,p 0x366a9255324e61e39482c418820c2),(1111,p 0x2239ce)] ?_
  decide +kernel

theorem step17910 : Forces 14 118 10 [1,8,0,3,0,7,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step33690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33691⟩, True.intro⟩, step33692⟩, True.intro⟩, step33693⟩, step33694⟩, True.intro⟩, step33695⟩, step33696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8698 : Forces 14 118 9 [1,8,0,3,0,7,0,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step17910
  decide +kernel

theorem step8699 : Forces 14 118 9 [1,0,8,3,0,7,0,0,5,0,0,4,2] [] Required := by
  refine priced 10002 [(773,p 0xdb66a925d524e622394818a3162882),(45,p 0xdb6629255324e61a314814a3122082),(137,p 0x6d529492688e730d14a4122082),(363,p 0x6d529492688e730b14a4122082),(137,p 0x6ca5289a239cc14a50e1882)] ?_
  decide +kernel

theorem step8700 : Forces 14 118 9 [1,0,0,3,8,7,0,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(76,p 0xdb66a9265524e612728739069a3082),(382,p 0xdb66a925d524e61272873906962882),(76,p 0xdb66a9255324e60e72873906962882),(229,p 0x6db35492a99273073945922082),(153,p 0x6db31492a99273073945922082),(382,p 0x36a94a4934c739848e1882),(76,p 0x36a94a4933c739848e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step8701 : Forces 14 118 9 [1,0,0,3,0,7,8,0,5,0,0,4,2] [] Required := by
  refine priced 10003 [(135,p 0xdb66a926ca41c520c4c929089e3882),(33,p 0xdb66a925ca41c4a0c44829079a3082),(34,p 0xdb66a925ca41c4a0c4472906962882),(34,p 0xdb66a9254941c4a0c4472906962882),(673,p 0xdb66a9254941c4a0c3c72905922082),(337,p 0xdae52924c941c4a0c3462904922082)] ?_
  decide +kernel

theorem step8702 : Forces 14 118 9 [1,0,0,3,0,7,0,8,5,0,0,4,2] [] Required := by
  refine priced 10000 [(223,p 0xdb66a9235482e51cc4c929079a3082),(149,p 0xdb66a9235482a49cc4c829069a3082),(37,p 0xdb66a9235482a49cc4482906962882),(706,p 0xdb6529229482649cc3462905922082),(632,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step8703 : Forces 14 118 9 [1,0,0,3,0,7,0,0,5,8,0,4,2] [] Required := by
  refine priced 10001 [(19,p 0xd9ab50d5a4daa49cc4c929079a3082),(651,p 0xd9ab50d5a4baa49cc4472906962882),(10,p 0xd9ab50d5a4aa649cc3c72905922082),(19,p 0x6cd5a8aa649cc3c62904922082),(340,p 0x6cd5a8aa641cc3c62904922082),(9,p 0x6cd5a89a641cc3c62904922082),(142,p 0x6cb5a89a641cc3462904922082),(19,p 0xd5ac9a641cc2c52904922082),(113,p 0x1ab5911ce70a1082),(571,p 0xa1082)] ?_
  decide +kernel

theorem step8704 : Forces 14 118 9 [1,0,0,3,0,7,0,0,5,0,8,4,2] [] Required := by
  refine priced 10002 [(169,p 0x6cd524daa49cc4c929079a3082),(224,p 0x6cd524baa49cc4472906962882),(113,p 0x6cd524aa649cc3c72906962882),(393,p 0x6cd524aa649cc3c72905922082),(112,p 0x6cb524aa649cc3c72905922082),(450,p 0x4c739c48a1082)] ?_
  decide +kernel

theorem step3625 : Forces 14 118 8 [1,0,0,3,0,7,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step8697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8698⟩, step8699⟩, True.intro⟩, step8700⟩, True.intro⟩, step8701⟩, step8702⟩, True.intro⟩, step8703⟩, step8704⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
