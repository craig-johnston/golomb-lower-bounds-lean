import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18315 : Forces 14 118 10 [1,4,0,7,0,3,0,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step18316 : Forces 14 118 10 [1,4,9,7,0,3,0,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(769,p 0x1b65555120e61a3148),(769,p 0x1b5d555120e61a3148),(770,p 0x1b5d54cf1ce61a3148),(769,p 0x154d13c7398294a)] ?_
  decide +kernel

theorem step18317 : Forces 14 118 10 [1,4,0,7,9,3,0,0,0,0,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0xdb6daea92730839441c834618830c2),(417,p 0xdaa9a239ce),(417,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step18318 : Forces 14 118 10 [1,4,0,7,0,3,9,0,0,0,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step34414 : Forces 14 118 11 [1,4,0,7,0,3,0,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step34415 : Forces 14 118 11 [1,4,10,7,0,3,0,9,0,0,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x1b6d729282641cc3c62902946),(454,p 0xdb6a94941120e61a3148),(1364,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step34416 : Forces 14 118 11 [1,4,0,7,10,3,0,9,0,0,0,6,2] [] Required := by
  refine priced 23 [(1,p 0x6db6cb4a0a92730939441c83c618830c2),(1,p 0x6db6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step34417 : Forces 14 118 11 [1,4,0,7,0,3,10,9,0,0,0,6,2] [] Required := by
  refine priced 9999 [(58,p 0x6db6cb4a0524e29262649483c718838c2),(527,p 0x6db5ca4a04a4e252622394824418820c2),(117,p 0x6db54a4a04a4e252622394824418820c2),(760,p 0x36daa525025271e314824418820c2),(117,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step65650 : Forces 14 118 12 [1,4,0,7,0,3,0,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step65651 : Forces 14 118 12 [1,4,11,7,0,3,0,9,10,0,0,6,2] [] Required := by
  refine priced 10001 [(476,p 0xdb65a9229482641cc3462902946),(953,p 0x36b94a49320e61a3148),(952,p 0x36a94a4911ce61a3148)] ?_
  decide +kernel

theorem step65652 : Forces 14 118 12 [1,4,0,7,11,3,0,9,10,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48b520a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step65653 : Forces 14 118 12 [1,4,0,7,0,3,11,9,10,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb65a9229482239482c418820c2),(1,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step65654 : Forces 14 118 12 [1,4,0,7,0,3,0,9,10,11,0,6,2] [] Required := by
  refine priced 42 [(2,p 0x366ad435691ab41528e622414834618830c2),(2,p 0x1b356a16b49324e61e314824418820c2),(1,p 0xd96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step65655 : Forces 14 118 12 [1,4,0,7,0,3,0,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step34418 : Forces 14 118 11 [1,4,0,7,0,3,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step65650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65651⟩, True.intro⟩, step65652⟩, True.intro⟩, step65653⟩, True.intro⟩, True.intro⟩, step65654⟩, step65655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34419 : Forces 14 118 11 [1,4,0,7,0,3,0,9,0,10,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step65656 : Forces 14 118 12 [1,4,0,7,0,3,0,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65657 : Forces 14 118 12 [1,4,11,7,0,3,0,9,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step65658 : Forces 14 118 12 [1,4,0,7,11,3,0,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step65659 : Forces 14 118 12 [1,4,0,7,0,3,11,9,0,0,10,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1b5ca4a04a4e252622394824418820c2),(834,p 0x1b5494a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step112465 : Forces 14 118 13 [1,4,0,7,0,3,0,9,11,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112466 : Forces 14 118 13 [1,4,12,7,0,3,0,9,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step112467 : Forces 14 118 13 [1,4,0,7,12,3,0,9,11,0,10,6,2] [] Required := by
  refine priced 9996 [(333,p 0xd9aa48d520b94730939449c834618830c2),(500,p 0xd9aa48b520992730939439c834618830c2)] ?_
  decide +kernel

theorem step150109 : Forces 14 118 14 [1,4,0,7,0,3,12,9,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150110 : Forces 14 118 14 [1,4,13,7,0,3,12,9,11,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150111 : Forces 14 118 14 [1,4,0,7,13,3,12,9,11,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step150112 : Forces 14 118 14 [1,4,0,7,0,3,12,9,11,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step112468 : Forces 14 118 13 [1,4,0,7,0,3,12,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step150109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150110⟩, True.intro⟩, step150111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112469 : Forces 14 118 13 [1,4,0,7,0,3,0,9,11,12,10,6,2] [] Required := by
  refine priced 4999 [(139,p 0x1528e626414834618830c2),(46,p 0x1324e622394834618830c2),(463,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step65660 : Forces 14 118 12 [1,4,0,7,0,3,0,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step112465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112466⟩, True.intro⟩, step112467⟩, True.intro⟩, step112468⟩, True.intro⟩, True.intro⟩, step112469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65661 : Forces 14 118 12 [1,4,0,7,0,3,0,9,0,11,10,6,2] [] Required := by
  refine priced 10002 [(238,p 0xd9a941528e626414834618830c2),(238,p 0xb94941324e622394824418820c2),(953,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34420 : Forces 14 118 11 [1,4,0,7,0,3,0,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step65656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65657⟩, True.intro⟩, step65658⟩, True.intro⟩, step65659⟩, True.intro⟩, step65660⟩, step65661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18319 : Forces 14 118 10 [1,4,0,7,0,3,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step34414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34415⟩, True.intro⟩, step34416⟩, True.intro⟩, step34417⟩, True.intro⟩, step34418⟩, step34419⟩, step34420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34421 : Forces 14 118 11 [1,4,0,7,0,3,0,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step34422 : Forces 14 118 11 [1,4,10,7,0,3,0,0,9,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step34423 : Forces 14 118 11 [1,4,0,7,10,3,0,0,9,0,0,6,2] [] Required := by
  refine priced 119 [(1,p 0x6db354932a94730939449c83c718838c2),(2,p 0x6db35492ea92730939441c834618830c2),(6,p 0x6db35492ea92730839439c834518828c2),(2,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step65662 : Forces 14 118 12 [1,4,0,7,0,3,10,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step65663 : Forces 14 118 12 [1,4,11,7,0,3,10,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(164,p 0x36d9aa49729071483111ca40e51862883142),(82,p 0x36d9aa495250712830f1ca40c51862883142),(902,p 0xdb65a9254941c4a0c3c62902946),(327,p 0x6d7294926420e21061a3148)] ?_
  decide +kernel

theorem step65664 : Forces 14 118 12 [1,4,0,7,11,3,10,0,9,0,0,6,2] [] Required := by
  refine priced 9997 [(189,p 0x36d9aa497290712830941442083c618830c2),(566,p 0x1b6cd524b948389418420a34518828c2),(188,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step65665 : Forces 14 118 12 [1,4,0,7,0,3,10,11,9,0,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x36d9aa48c520528e29462649483c618830c2),(6,p 0xdb65a9229481e394824418820c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step65666 : Forces 14 118 12 [1,4,0,7,0,3,10,0,9,11,0,6,2] [] Required := by
  refine priced 10002 [(417,p 0x366ad435692e520e290622394834618830c2),(416,p 0x366ad42d692a4a0e25061e394824418820c2),(417,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step65667 : Forces 14 118 12 [1,4,0,7,0,3,10,0,9,0,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step34424 : Forces 14 118 11 [1,4,0,7,0,3,10,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step65662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65663⟩, True.intro⟩, step65664⟩, True.intro⟩, True.intro⟩, step65665⟩, True.intro⟩, step65666⟩, step65667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65668 : Forces 14 118 12 [1,4,0,7,0,3,0,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step65669 : Forces 14 118 12 [1,4,11,7,0,3,0,10,9,0,0,6,2] [] Required := by
  refine priced 10001 [(476,p 0xdb65a9229482641cc3462902946),(953,p 0x36b94a49320e61a3148),(952,p 0x36a94a4911ce61a3148)] ?_
  decide +kernel

theorem step65670 : Forces 14 118 12 [1,4,0,7,11,3,0,10,9,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48b520a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step65671 : Forces 14 118 12 [1,4,0,7,0,3,11,10,9,0,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x36d9aa48c520528e29462649483c618830c2),(6,p 0xdb65a9229481e394824418820c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step65672 : Forces 14 118 12 [1,4,0,7,0,3,0,10,9,11,0,6,2] [] Required := by
  refine priced 42 [(2,p 0x366ad435691ab41528e622414834618830c2),(2,p 0x1b356a16b49324e61e314824418820c2),(1,p 0xd96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step65673 : Forces 14 118 12 [1,4,0,7,0,3,0,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step34425 : Forces 14 118 11 [1,4,0,7,0,3,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step65668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65669⟩, True.intro⟩, step65670⟩, True.intro⟩, step65671⟩, True.intro⟩, True.intro⟩, step65672⟩, step65673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34426 : Forces 14 118 11 [1,4,0,7,0,3,0,0,9,10,0,6,2] [] Required := by
  refine priced 204 [(1,p 0x6cd5a86ad26d528e626414834618830c2),(9,p 0x6cd5a86ad25d528e622394834618830c2),(2,p 0x6cd5a86ad255324e61e394824418820c2),(4,p 0x6cd5a85ad255324e61e314824418820c2),(8,p 0x6cd5a85ad255320e61e314824418820c2)] ?_
  decide +kernel

theorem step65674 : Forces 14 118 12 [1,4,0,7,0,3,0,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65675 : Forces 14 118 12 [1,4,11,7,0,3,0,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step65676 : Forces 14 118 12 [1,4,0,7,11,3,0,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step112470 : Forces 14 118 13 [1,4,0,7,0,3,11,0,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112471 : Forces 14 118 13 [1,4,12,7,0,3,11,0,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step112472 : Forces 14 118 13 [1,4,0,7,12,3,11,0,9,0,10,6,2] [] Required := by
  refine priced 10000 [(465,p 0xd9aa4972907148309414420834618830c2),(233,p 0x6cd524b9283894184a0a34618830c2),(232,p 0x366a9254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step150113 : Forces 14 118 14 [1,4,0,7,0,3,11,12,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150114 : Forces 14 118 14 [1,4,13,7,0,3,11,12,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150115 : Forces 14 118 14 [1,4,0,7,13,3,11,12,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step150116 : Forces 14 118 14 [1,4,0,7,0,3,11,12,9,13,10,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step112473 : Forces 14 118 13 [1,4,0,7,0,3,11,12,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step150113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150114⟩, True.intro⟩, step150115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112474 : Forces 14 118 13 [1,4,0,7,0,3,11,0,9,12,10,6,2] [] Required := by
  refine priced 10002 [(1111,p 0x2a4a0e25061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step65677 : Forces 14 118 12 [1,4,0,7,0,3,11,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step112470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112471⟩, True.intro⟩, step112472⟩, True.intro⟩, True.intro⟩, step112473⟩, True.intro⟩, step112474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112475 : Forces 14 118 13 [1,4,0,7,0,3,0,11,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112476 : Forces 14 118 13 [1,4,12,7,0,3,0,11,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step112477 : Forces 14 118 13 [1,4,0,7,12,3,0,11,9,0,10,6,2] [] Required := by
  refine priced 9996 [(333,p 0xd9aa48d520b94730939449c834618830c2),(500,p 0xd9aa48b520992730939439c834618830c2)] ?_
  decide +kernel

theorem step150117 : Forces 14 118 14 [1,4,0,7,0,3,12,11,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150118 : Forces 14 118 14 [1,4,13,7,0,3,12,11,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150119 : Forces 14 118 14 [1,4,0,7,13,3,12,11,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step150120 : Forces 14 118 14 [1,4,0,7,0,3,12,11,9,13,10,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step112478 : Forces 14 118 13 [1,4,0,7,0,3,12,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step150117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150118⟩, True.intro⟩, step150119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112479 : Forces 14 118 13 [1,4,0,7,0,3,0,11,9,12,10,6,2] [] Required := by
  refine priced 4999 [(139,p 0x1528e626414834618830c2),(46,p 0x1324e622394834618830c2),(463,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step65678 : Forces 14 118 12 [1,4,0,7,0,3,0,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step112475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112476⟩, True.intro⟩, step112477⟩, True.intro⟩, step112478⟩, True.intro⟩, True.intro⟩, step112479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65679 : Forces 14 118 12 [1,4,0,7,0,3,0,0,9,11,10,6,2] [] Required := by
  refine priced 16 [(1,p 0x5d524e622394834518828c2),(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step34427 : Forces 14 118 11 [1,4,0,7,0,3,0,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step65674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65675⟩, True.intro⟩, step65676⟩, True.intro⟩, step65677⟩, step65678⟩, True.intro⟩, step65679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18320 : Forces 14 118 10 [1,4,0,7,0,3,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step34421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34422⟩, True.intro⟩, step34423⟩, True.intro⟩, step34424⟩, step34425⟩, True.intro⟩, step34426⟩, step34427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18321 : Forces 14 118 10 [1,4,0,7,0,3,0,0,0,9,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b5d528e622414834618830c2),(833,p 0xd9ab51755320e61e314824418820c2)] ?_
  decide +kernel

theorem step34428 : Forces 14 118 11 [1,4,0,7,0,3,0,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step34429 : Forces 14 118 11 [1,4,10,7,0,3,0,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step34430 : Forces 14 118 11 [1,4,0,7,10,3,0,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step34431 : Forces 14 118 11 [1,4,0,7,0,3,10,0,0,0,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x36ba64a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step65680 : Forces 14 118 12 [1,4,0,7,0,3,0,10,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65681 : Forces 14 118 12 [1,4,11,7,0,3,0,10,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step65682 : Forces 14 118 12 [1,4,0,7,11,3,0,10,0,0,9,6,2] [] Required := by
  refine priced 10004 [(286,p 0x1b6cd4a0a94730939441c834618830c2),(500,p 0x1b6cb4a0992730839441c834618830c2),(143,p 0xdaa4a5044839839ca24318818c2),(285,p 0x1525291e39cc)] ?_
  decide +kernel

theorem step65683 : Forces 14 118 12 [1,4,0,7,0,3,11,10,0,0,9,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1b5ca4a04a4e252622394824418820c2),(834,p 0x1b5494a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step112480 : Forces 14 118 13 [1,4,0,7,0,3,0,10,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112481 : Forces 14 118 13 [1,4,12,7,0,3,0,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112482 : Forces 14 118 13 [1,4,0,7,12,3,0,10,11,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112483 : Forces 14 118 13 [1,4,0,7,0,3,12,10,11,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step112484 : Forces 14 118 13 [1,4,0,7,0,3,0,10,11,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step65684 : Forces 14 118 12 [1,4,0,7,0,3,0,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step112480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112481⟩, True.intro⟩, step112482⟩, True.intro⟩, step112483⟩, True.intro⟩, True.intro⟩, step112484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65685 : Forces 14 118 12 [1,4,0,7,0,3,0,10,0,11,9,6,2] [] Required := by
  refine priced 10002 [(238,p 0xd9a941528e626414834618830c2),(238,p 0xb94941324e622394824418820c2),(953,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34432 : Forces 14 118 11 [1,4,0,7,0,3,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step65680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65681⟩, True.intro⟩, step65682⟩, True.intro⟩, step65683⟩, True.intro⟩, step65684⟩, step65685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65686 : Forces 14 118 12 [1,4,0,7,0,3,0,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65687 : Forces 14 118 12 [1,4,11,7,0,3,0,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step65688 : Forces 14 118 12 [1,4,0,7,11,3,0,0,10,0,9,6,2] [] Required := by
  refine priced 9999 [(278,p 0x1b354936a94730939441c834618830c2),(139,p 0x1b35492e992730939441c834618830c2),(416,p 0x1b35492e992730839439c834618830c2),(556,p 0xa52889e39cc)] ?_
  decide +kernel

theorem step65689 : Forces 14 118 12 [1,4,0,7,0,3,11,0,10,0,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step112485 : Forces 14 118 13 [1,4,0,7,0,3,0,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112486 : Forces 14 118 13 [1,4,12,7,0,3,0,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112487 : Forces 14 118 13 [1,4,0,7,12,3,0,11,10,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112488 : Forces 14 118 13 [1,4,0,7,0,3,12,11,10,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step112489 : Forces 14 118 13 [1,4,0,7,0,3,0,11,10,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step65690 : Forces 14 118 12 [1,4,0,7,0,3,0,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step112485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112486⟩, True.intro⟩, step112487⟩, True.intro⟩, step112488⟩, True.intro⟩, True.intro⟩, step112489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65691 : Forces 14 118 12 [1,4,0,7,0,3,0,0,10,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step34433 : Forces 14 118 11 [1,4,0,7,0,3,0,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step65686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65687⟩, True.intro⟩, step65688⟩, True.intro⟩, step65689⟩, step65690⟩, True.intro⟩, step65691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34434 : Forces 14 118 11 [1,4,0,7,0,3,0,0,0,10,9,6,2] [] Required := by
  refine priced 9996 [(222,p 0x1b6d528e622414834618830c2),(222,p 0x1b5d324e622394824418820c2),(334,p 0x1755120e61e394824418820c2),(333,p 0x1755120e61e314824418820c2),(333,p 0x174d120e61e314824418820c2)] ?_
  decide +kernel

theorem step18322 : Forces 14 118 10 [1,4,0,7,0,3,0,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step34428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34429⟩, True.intro⟩, step34430⟩, True.intro⟩, step34431⟩, step34432⟩, step34433⟩, step34434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9132 : Forces 14 118 9 [1,4,0,7,0,3,0,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step18315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18316⟩, True.intro⟩, step18317⟩, True.intro⟩, step18318⟩, step18319⟩, step18320⟩, step18321⟩, step18322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3807 : Forces 14 118 8 [1,4,0,7,0,3,0,0,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step9132
  decide +kernel

end Pure14L118
