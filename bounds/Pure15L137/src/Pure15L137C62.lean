import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4426 : Forces 15 137 11 [1,3,0,6,0,8,0,0,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7595d524e622394834518828c2),(2,p 0x1d5d755320e61e314824418820c2),(2,p 0x5d5553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4427 : Forces 15 137 11 [1,3,10,6,0,8,0,0,0,0,0,9,5,2] [] Required := by
  refine collision 2 4 11 14 16 ?_
  decide +kernel

theorem step4428 : Forces 15 137 11 [1,3,0,6,10,8,0,0,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 11 14 16 ?_
  decide +kernel

theorem step9658 : Forces 15 137 12 [1,3,0,6,0,8,10,0,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebacae520e250622394834518828c2),(2,p 0xeaebaa4a0e21061e314824418820c2),(2,p 0x175554c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9659 : Forces 15 137 12 [1,3,11,6,0,8,10,0,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step9660 : Forces 15 137 12 [1,3,0,6,11,8,10,0,0,0,0,9,5,2] [] Required := by
  refine priced 10004 [(164,p 0x75d7572907148309414420834618830c2),(164,p 0x3aeb2b948389418420a34518828c2),(164,p 0x1d7595ca41c4a0c34518828c2),(164,p 0x1d75754a41c4a0c2c518828c2),(109,p 0x1d65754a41c4a0c2c518828c2),(55,p 0x1d65754a41c4a0c24418820c2),(328,p 0x1d5d554941c420c24418820c2),(163,p 0xaa64210)] ?_
  decide +kernel

theorem step9661 : Forces 15 137 12 [1,3,0,6,0,8,10,11,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0x75d64b4a0524e29262241482c518828c2),(953,p 0x3abaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step18568 : Forces 15 137 13 [1,3,0,6,0,8,10,0,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18569 : Forces 15 137 13 [1,3,12,6,0,8,10,0,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18570 : Forces 15 137 13 [1,3,0,6,12,8,10,0,11,0,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step18571 : Forces 15 137 13 [1,3,0,6,0,8,10,12,11,0,0,9,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3ae9ca48b520528e294626414834618830c2),(476,p 0xeb25a9229481e394824418820c2),(715,p 0xeae529229481e314824418820c2)] ?_
  decide +kernel

theorem step29087 : Forces 15 137 14 [1,3,0,6,0,8,10,0,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29088 : Forces 15 137 14 [1,3,13,6,0,8,10,0,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29089 : Forces 15 137 14 [1,3,0,6,13,8,10,0,11,12,0,9,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step29090 : Forces 15 137 14 [1,3,0,6,0,8,10,13,11,12,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step29091 : Forces 15 137 14 [1,3,0,6,0,8,10,0,11,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18572 : Forces 15 137 13 [1,3,0,6,0,8,10,0,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29088⟩, True.intro⟩, step29089⟩, True.intro⟩, True.intro⟩, step29090⟩, True.intro⟩, True.intro⟩, step29091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18573 : Forces 15 137 13 [1,3,0,6,0,8,10,0,11,0,12,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9662 : Forces 15 137 12 [1,3,0,6,0,8,10,0,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18569⟩, True.intro⟩, step18570⟩, True.intro⟩, True.intro⟩, step18571⟩, True.intro⟩, step18572⟩, step18573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9663 : Forces 15 137 12 [1,3,0,6,0,8,10,0,0,11,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x74e5a8baa520e25062239482c518828c2),(666,p 0x74c5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9664 : Forces 15 137 12 [1,3,0,6,0,8,10,0,0,0,11,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x3acae520e250622394834518828c2),(1,p 0x2ebaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step4429 : Forces 15 137 11 [1,3,0,6,0,8,10,0,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step9658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9659⟩, True.intro⟩, step9660⟩, True.intro⟩, True.intro⟩, step9661⟩, step9662⟩, step9663⟩, step9664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9665 : Forces 15 137 12 [1,3,0,6,0,8,0,10,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9666 : Forces 15 137 12 [1,3,11,6,0,8,0,10,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step9667 : Forces 15 137 12 [1,3,0,6,11,8,0,10,0,0,0,9,5,2] [] Required := by
  refine priced 42 [(1,p 0x75d64b4a0a92730939441c834618830c2),(2,p 0x75d64b4a0a92730839439c834518828c2),(1,p 0x75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step9668 : Forces 15 137 12 [1,3,0,6,0,8,11,10,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0x75d64b4a0524e29262241482c518828c2),(953,p 0x3abaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step18574 : Forces 15 137 13 [1,3,0,6,0,8,0,10,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step18575 : Forces 15 137 13 [1,3,12,6,0,8,0,10,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18576 : Forces 15 137 13 [1,3,0,6,12,8,0,10,11,0,0,9,5,2] [] Required := by
  refine priced 99 [(4,p 0x3ae9ca48c520a94730939441c834618830c2),(2,p 0x3ae98a48b520a92730939441c834618830c2),(1,p 0x1d64a52452904c839839ca2c518828c2),(2,p 0x1d5ca52452904c839839ca24418820c2),(1,p 0xeae529229482641cc24418820c2)] ?_
  decide +kernel

theorem step18577 : Forces 15 137 13 [1,3,0,6,0,8,12,10,11,0,0,9,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3ae9ca48b520528e294626414834618830c2),(476,p 0xeb25a9229481e394824418820c2),(715,p 0xeae529229481e314824418820c2)] ?_
  decide +kernel

theorem step29092 : Forces 15 137 14 [1,3,0,6,0,8,0,10,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29093 : Forces 15 137 14 [1,3,13,6,0,8,0,10,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29094 : Forces 15 137 14 [1,3,0,6,13,8,0,10,11,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step29095 : Forces 15 137 14 [1,3,0,6,0,8,13,10,11,12,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step29096 : Forces 15 137 14 [1,3,0,6,0,8,0,10,11,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18578 : Forces 15 137 13 [1,3,0,6,0,8,0,10,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29093⟩, True.intro⟩, step29094⟩, True.intro⟩, step29095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18579 : Forces 15 137 13 [1,3,0,6,0,8,0,10,11,0,12,9,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step9669 : Forces 15 137 12 [1,3,0,6,0,8,0,10,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18575⟩, True.intro⟩, step18576⟩, True.intro⟩, step18577⟩, True.intro⟩, True.intro⟩, step18578⟩, step18579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18580 : Forces 15 137 13 [1,3,0,6,0,8,0,10,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18581 : Forces 15 137 13 [1,3,12,6,0,8,0,10,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18582 : Forces 15 137 13 [1,3,0,6,12,8,0,10,0,11,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step18583 : Forces 15 137 13 [1,3,0,6,0,8,12,10,0,11,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3a72d45ca4a0524e25262239482c518828c2),(666,p 0x1d316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step29097 : Forces 15 137 14 [1,3,0,6,0,8,0,10,12,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29098 : Forces 15 137 14 [1,3,13,6,0,8,0,10,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29099 : Forces 15 137 14 [1,3,0,6,13,8,0,10,12,11,0,9,5,2] [] Required := by
  refine priced 9995 [(312,p 0x1d396a18b48b5a0a94730839441c834618830c2),(313,p 0x1d396a18b48b5a0a92730839439c834518828c2),(312,p 0xe9cb50c5a4a92730839439c834518828c2)] ?_
  decide +kernel

theorem step29100 : Forces 15 137 14 [1,3,0,6,0,8,13,10,12,11,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step29101 : Forces 15 137 14 [1,3,0,6,0,8,0,10,12,11,13,9,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step18584 : Forces 15 137 13 [1,3,0,6,0,8,0,10,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step29097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29098⟩, True.intro⟩, step29099⟩, True.intro⟩, step29100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18585 : Forces 15 137 13 [1,3,0,6,0,8,0,10,0,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9670 : Forces 15 137 12 [1,3,0,6,0,8,0,10,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18581⟩, True.intro⟩, step18582⟩, True.intro⟩, step18583⟩, True.intro⟩, step18584⟩, True.intro⟩, step18585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9671 : Forces 15 137 12 [1,3,0,6,0,8,0,10,0,0,11,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x3ac96941524e622394834518828c2),(1,p 0x2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step4430 : Forces 15 137 11 [1,3,0,6,0,8,0,10,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step9665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9666⟩, True.intro⟩, step9667⟩, True.intro⟩, step9668⟩, True.intro⟩, step9669⟩, step9670⟩, step9671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9672 : Forces 15 137 12 [1,3,0,6,0,8,0,0,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step9673 : Forces 15 137 12 [1,3,11,6,0,8,0,0,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step9674 : Forces 15 137 12 [1,3,0,6,11,8,0,0,10,0,0,9,5,2] [] Required := by
  refine priced 10006 [(313,p 0x75d31492ea92730939441c834618830c2),(312,p 0x75d31492ea92730839439c834518828c2),(313,p 0x75d31492aa92730839439c834518828c2)] ?_
  decide +kernel

theorem step18586 : Forces 15 137 13 [1,3,0,6,0,8,11,0,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18587 : Forces 15 137 13 [1,3,12,6,0,8,11,0,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18588 : Forces 15 137 13 [1,3,0,6,12,8,11,0,10,0,0,9,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step18589 : Forces 15 137 13 [1,3,0,6,0,8,11,12,10,0,0,9,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3ae9ca48b520528e294626414834618830c2),(476,p 0xeb25a9229481e394824418820c2),(715,p 0xeae529229481e314824418820c2)] ?_
  decide +kernel

theorem step29102 : Forces 15 137 14 [1,3,0,6,0,8,11,0,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29103 : Forces 15 137 14 [1,3,13,6,0,8,11,0,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29104 : Forces 15 137 14 [1,3,0,6,13,8,11,0,10,12,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step38587 : Forces 15 137 16 [1,3,0,6,0,8,11,13,10,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38588 : Forces 15 137 16 [1,3,15,6,0,8,11,13,10,12,0,9,5,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step38589 : Forces 15 137 16 [1,3,0,6,15,8,11,13,10,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step38590 : Forces 15 137 16 [1,3,0,6,0,8,11,13,10,12,15,9,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step35653 : Forces 15 137 15 [1,3,0,6,0,8,11,13,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step38587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38588⟩, True.intro⟩, step38589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29105 : Forces 15 137 14 [1,3,0,6,0,8,11,13,10,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35653
  decide +kernel

theorem step29106 : Forces 15 137 14 [1,3,0,6,0,8,11,0,10,12,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step18590 : Forces 15 137 13 [1,3,0,6,0,8,11,0,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29103⟩, True.intro⟩, step29104⟩, True.intro⟩, True.intro⟩, step29105⟩, True.intro⟩, True.intro⟩, step29106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18591 : Forces 15 137 13 [1,3,0,6,0,8,11,0,10,0,12,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9675 : Forces 15 137 12 [1,3,0,6,0,8,11,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18587⟩, True.intro⟩, step18588⟩, True.intro⟩, True.intro⟩, step18589⟩, True.intro⟩, step18590⟩, step18591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18592 : Forces 15 137 13 [1,3,0,6,0,8,0,11,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step18593 : Forces 15 137 13 [1,3,12,6,0,8,0,11,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18594 : Forces 15 137 13 [1,3,0,6,12,8,0,11,10,0,0,9,5,2] [] Required := by
  refine priced 99 [(3,p 0x3ae9ca48c520a94730939449c834618830c2),(2,p 0x3ae9ca48c520a92730939441c834618830c2),(4,p 0x3ac96a48a520992730739439c82c518828c2),(1,p 0x1754a52439ce1c318818c2)] ?_
  decide +kernel

theorem step18595 : Forces 15 137 13 [1,3,0,6,0,8,12,11,10,0,0,9,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3ae9ca48b520528e294626414834618830c2),(476,p 0xeb25a9229481e394824418820c2),(715,p 0xeae529229481e314824418820c2)] ?_
  decide +kernel

theorem step29107 : Forces 15 137 14 [1,3,0,6,0,8,0,11,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29108 : Forces 15 137 14 [1,3,13,6,0,8,0,11,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29109 : Forces 15 137 14 [1,3,0,6,13,8,0,11,10,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step29110 : Forces 15 137 14 [1,3,0,6,0,8,13,11,10,12,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29111 : Forces 15 137 14 [1,3,0,6,0,8,0,11,10,12,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step18596 : Forces 15 137 13 [1,3,0,6,0,8,0,11,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29108⟩, True.intro⟩, step29109⟩, True.intro⟩, step29110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18597 : Forces 15 137 13 [1,3,0,6,0,8,0,11,10,0,12,9,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step9676 : Forces 15 137 12 [1,3,0,6,0,8,0,11,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18593⟩, True.intro⟩, step18594⟩, True.intro⟩, step18595⟩, True.intro⟩, True.intro⟩, step18596⟩, step18597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18598 : Forces 15 137 13 [1,3,0,6,0,8,0,0,10,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step18599 : Forces 15 137 13 [1,3,12,6,0,8,0,0,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18600 : Forces 15 137 13 [1,3,0,6,12,8,0,0,10,11,0,9,5,2] [] Required := by
  refine priced 102 [(7,p 0x3a72d439692ea94730939441c834618830c2),(1,p 0x3a72d431692aa92730739439c834618830c2),(1,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step29112 : Forces 15 137 14 [1,3,0,6,0,8,12,0,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29113 : Forces 15 137 14 [1,3,13,6,0,8,12,0,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29114 : Forces 15 137 14 [1,3,0,6,13,8,12,0,10,11,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step38591 : Forces 15 137 16 [1,3,0,6,0,8,12,13,10,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38592 : Forces 15 137 16 [1,3,15,6,0,8,12,13,10,11,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step38593 : Forces 15 137 16 [1,3,0,6,15,8,12,13,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38594 : Forces 15 137 16 [1,3,0,6,0,8,12,13,10,11,15,9,5,2] [] Required := by
  refine collision 6 9 9 12 35 ?_
  decide +kernel

theorem step35654 : Forces 15 137 15 [1,3,0,6,0,8,12,13,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38592⟩, True.intro⟩, step38593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29115 : Forces 15 137 14 [1,3,0,6,0,8,12,13,10,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35654
  decide +kernel

theorem step29116 : Forces 15 137 14 [1,3,0,6,0,8,12,0,10,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18601 : Forces 15 137 13 [1,3,0,6,0,8,12,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step29112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29113⟩, True.intro⟩, step29114⟩, True.intro⟩, True.intro⟩, step29115⟩, True.intro⟩, True.intro⟩, step29116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29117 : Forces 15 137 14 [1,3,0,6,0,8,0,12,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29118 : Forces 15 137 14 [1,3,13,6,0,8,0,12,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29119 : Forces 15 137 14 [1,3,0,6,13,8,0,12,10,11,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step29120 : Forces 15 137 14 [1,3,0,6,0,8,13,12,10,11,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29121 : Forces 15 137 14 [1,3,0,6,0,8,0,12,10,11,13,9,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step18602 : Forces 15 137 13 [1,3,0,6,0,8,0,12,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step29117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29118⟩, True.intro⟩, step29119⟩, True.intro⟩, step29120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18603 : Forces 15 137 13 [1,3,0,6,0,8,0,0,10,11,12,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step9677 : Forces 15 137 12 [1,3,0,6,0,8,0,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18599⟩, True.intro⟩, step18600⟩, True.intro⟩, step18601⟩, step18602⟩, True.intro⟩, True.intro⟩, step18603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9678 : Forces 15 137 12 [1,3,0,6,0,8,0,0,10,0,11,9,5,2] [] Required := by
  refine priced 9997 [(222,p 0x3a72925d524e626394834618830c2),(222,p 0x3a72925d324e62239482c518828c2),(889,p 0x2e5a9255320e61e314824418820c2),(223,p 0x44739c294a)] ?_
  decide +kernel

theorem step4431 : Forces 15 137 11 [1,3,0,6,0,8,0,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step9672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9673⟩, True.intro⟩, step9674⟩, True.intro⟩, step9675⟩, step9676⟩, True.intro⟩, step9677⟩, step9678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9679 : Forces 15 137 12 [1,3,0,6,0,8,0,0,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step9680 : Forces 15 137 12 [1,3,11,6,0,8,0,0,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step9681 : Forces 15 137 12 [1,3,0,6,11,8,0,0,0,10,0,9,5,2] [] Required := by
  refine priced 10006 [(149,p 0x74e5a8daea94730939441c83c618830c2),(150,p 0x74e5a8daea94730939441c834618830c2),(149,p 0x74e5a8caea92730839439c834618830c2),(298,p 0x74e5a8caea92730839439c834518828c2),(150,p 0x74e5a8caaa92730839439c834518828c2)] ?_
  decide +kernel

theorem step18604 : Forces 15 137 13 [1,3,0,6,0,8,11,0,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18605 : Forces 15 137 13 [1,3,12,6,0,8,11,0,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18606 : Forces 15 137 13 [1,3,0,6,12,8,11,0,0,10,0,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d396a32a94838a418420a34518828c2)] ?_
  decide +kernel

theorem step18607 : Forces 15 137 13 [1,3,0,6,0,8,11,12,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3a72d45ca4a0524e25262239482c518828c2),(666,p 0x1d316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step29122 : Forces 15 137 14 [1,3,0,6,0,8,11,0,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29123 : Forces 15 137 14 [1,3,13,6,0,8,11,0,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29124 : Forces 15 137 14 [1,3,0,6,13,8,11,0,12,10,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step38595 : Forces 15 137 16 [1,3,0,6,0,8,11,13,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38596 : Forces 15 137 16 [1,3,15,6,0,8,11,13,12,10,0,9,5,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step38597 : Forces 15 137 16 [1,3,0,6,15,8,11,13,12,10,0,9,5,2] [] Required := by
  refine priced 10004 [(312,p 0xe9cb50d5a45ad034618830c2),(313,p 0xe9cb50c5a45ad034518828c2),(313,p 0x74e5a85ad234518828c2)] ?_
  decide +kernel

theorem step38598 : Forces 15 137 16 [1,3,0,6,0,8,11,13,12,10,15,9,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step35655 : Forces 15 137 15 [1,3,0,6,0,8,11,13,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38596⟩, True.intro⟩, step38597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29125 : Forces 15 137 14 [1,3,0,6,0,8,11,13,12,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35655
  decide +kernel

theorem step29126 : Forces 15 137 14 [1,3,0,6,0,8,11,0,12,10,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step18608 : Forces 15 137 13 [1,3,0,6,0,8,11,0,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29123⟩, True.intro⟩, step29124⟩, True.intro⟩, True.intro⟩, step29125⟩, True.intro⟩, True.intro⟩, step29126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18609 : Forces 15 137 13 [1,3,0,6,0,8,11,0,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9682 : Forces 15 137 12 [1,3,0,6,0,8,11,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18605⟩, True.intro⟩, step18606⟩, True.intro⟩, True.intro⟩, step18607⟩, step18608⟩, True.intro⟩, step18609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18610 : Forces 15 137 13 [1,3,0,6,0,8,0,11,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18611 : Forces 15 137 13 [1,3,12,6,0,8,0,11,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18612 : Forces 15 137 13 [1,3,0,6,12,8,0,11,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step18613 : Forces 15 137 13 [1,3,0,6,0,8,12,11,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(208,p 0x3a72d474b4a0524e292622414834618830c2),(209,p 0x3a72d464b4a0524e292622414834618830c2),(833,p 0x1d316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step29127 : Forces 15 137 14 [1,3,0,6,0,8,0,11,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29128 : Forces 15 137 14 [1,3,13,6,0,8,0,11,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29129 : Forces 15 137 14 [1,3,0,6,13,8,0,11,12,10,0,9,5,2] [] Required := by
  refine priced 9995 [(312,p 0x1d396a18b48b5a0a94730839441c834618830c2),(313,p 0x1d396a18b48b5a0a92730839439c834518828c2),(312,p 0xe9cb50c5a4a92730839439c834518828c2)] ?_
  decide +kernel

theorem step38599 : Forces 15 137 16 [1,3,0,6,0,8,13,11,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38600 : Forces 15 137 16 [1,3,15,6,0,8,13,11,12,10,0,9,5,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step38601 : Forces 15 137 16 [1,3,0,6,15,8,13,11,12,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step38602 : Forces 15 137 16 [1,3,0,6,0,8,13,11,12,10,15,9,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step35656 : Forces 15 137 15 [1,3,0,6,0,8,13,11,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38600⟩, True.intro⟩, step38601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29130 : Forces 15 137 14 [1,3,0,6,0,8,13,11,12,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35656
  decide +kernel

theorem step29131 : Forces 15 137 14 [1,3,0,6,0,8,0,11,12,10,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step18614 : Forces 15 137 13 [1,3,0,6,0,8,0,11,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29128⟩, True.intro⟩, step29129⟩, True.intro⟩, step29130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18615 : Forces 15 137 13 [1,3,0,6,0,8,0,11,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9683 : Forces 15 137 12 [1,3,0,6,0,8,0,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18611⟩, True.intro⟩, step18612⟩, True.intro⟩, step18613⟩, True.intro⟩, step18614⟩, True.intro⟩, step18615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18616 : Forces 15 137 13 [1,3,0,6,0,8,0,0,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step18617 : Forces 15 137 13 [1,3,12,6,0,8,0,0,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18618 : Forces 15 137 13 [1,3,0,6,12,8,0,0,11,10,0,9,5,2] [] Required := by
  refine priced 102 [(7,p 0x3a72d439692ea94730939441c834618830c2),(1,p 0x3a72d431692aa92730739439c834618830c2),(1,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step29132 : Forces 15 137 14 [1,3,0,6,0,8,12,0,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29133 : Forces 15 137 14 [1,3,13,6,0,8,12,0,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29134 : Forces 15 137 14 [1,3,0,6,13,8,12,0,11,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step38603 : Forces 15 137 16 [1,3,0,6,0,8,12,13,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38604 : Forces 15 137 16 [1,3,15,6,0,8,12,13,11,10,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step38605 : Forces 15 137 16 [1,3,0,6,15,8,12,13,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38606 : Forces 15 137 16 [1,3,0,6,0,8,12,13,11,10,15,9,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step35657 : Forces 15 137 15 [1,3,0,6,0,8,12,13,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38604⟩, True.intro⟩, step38605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29135 : Forces 15 137 14 [1,3,0,6,0,8,12,13,11,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35657
  decide +kernel

theorem step29136 : Forces 15 137 14 [1,3,0,6,0,8,12,0,11,10,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18619 : Forces 15 137 13 [1,3,0,6,0,8,12,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29133⟩, True.intro⟩, step29134⟩, True.intro⟩, True.intro⟩, step29135⟩, True.intro⟩, True.intro⟩, step29136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29137 : Forces 15 137 14 [1,3,0,6,0,8,0,12,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29138 : Forces 15 137 14 [1,3,13,6,0,8,0,12,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29139 : Forces 15 137 14 [1,3,0,6,13,8,0,12,11,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step29140 : Forces 15 137 14 [1,3,0,6,0,8,13,12,11,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29141 : Forces 15 137 14 [1,3,0,6,0,8,0,12,11,10,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step18620 : Forces 15 137 13 [1,3,0,6,0,8,0,12,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29138⟩, True.intro⟩, step29139⟩, True.intro⟩, step29140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18621 : Forces 15 137 13 [1,3,0,6,0,8,0,0,11,10,12,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step9684 : Forces 15 137 12 [1,3,0,6,0,8,0,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18617⟩, True.intro⟩, step18618⟩, True.intro⟩, step18619⟩, step18620⟩, True.intro⟩, True.intro⟩, step18621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9685 : Forces 15 137 12 [1,3,0,6,0,8,0,0,0,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4432 : Forces 15 137 11 [1,3,0,6,0,8,0,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step9679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9680⟩, True.intro⟩, step9681⟩, True.intro⟩, step9682⟩, step9683⟩, step9684⟩, True.intro⟩, step9685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4433 : Forces 15 137 11 [1,3,0,6,0,8,0,0,0,0,10,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x7595d524e622394834518828c2),(1,p 0x5d755320e61e314824418820c2)] ?_
  decide +kernel

theorem step2192 : Forces 15 137 10 [1,3,0,6,0,8,0,0,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step4426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4427⟩, True.intro⟩, step4428⟩, True.intro⟩, step4429⟩, step4430⟩, step4431⟩, step4432⟩, step4433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2193 : Forces 15 137 10 [1,3,0,6,0,0,8,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c9a2394834518828c2),(2,p 0x75d5d754941c89e314824418820c2),(2,p 0x1d5d555321071e314a1c318818c2)] ?_
  decide +kernel

theorem step2194 : Forces 15 137 10 [1,3,9,6,0,0,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aebacae520e4d11ca40c51852882942),(2,p 0x75d5d754941c89e3148),(2,p 0x1d5d555321071e314a)] ?_
  decide +kernel

theorem step2195 : Forces 15 137 10 [1,3,0,6,9,0,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(128,p 0x3aebacae520e4c8314418834518828c2),(641,p 0x3aebacae520e4c8314398834518828c2),(128,p 0x3aeb2baa520e4c831439882c518828c2),(129,p 0x3aeaeaaa4a0e44731439882c518828c2),(128,p 0x1ac6154c8420318c),(128,p 0x318c264210)] ?_
  decide +kernel

end Pure15L137
