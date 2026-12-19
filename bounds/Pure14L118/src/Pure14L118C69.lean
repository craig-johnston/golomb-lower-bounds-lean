import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12980 : Forces 14 118 10 [1,3,0,0,0,8,0,0,6,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12981 : Forces 14 118 10 [1,3,9,0,0,8,0,0,6,0,0,2,5] [] Required := by
  refine priced 9999 [(357,p 0xdb66a925d528e62678c41862083102),(357,p 0xdb66a9255524e61e68a41852082902),(715,p 0x36a94a4934473986922106),(357,p 0x36a94a4933c73986922106)] ?_
  decide +kernel

theorem step24344 : Forces 14 118 11 [1,3,0,9,0,8,0,0,6,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step24345 : Forces 14 118 11 [1,3,10,9,0,8,0,0,6,0,0,2,5] [] Required := by
  refine priced 10000 [(76,p 0x6db354932a9273131ca40c51862883142),(382,p 0x6db35492ea9273131ca40c51852882942),(76,p 0x6db35492a992730f1ca40c51852882942),(229,p 0x1b6cd524aa649cc3c62902946),(153,p 0x1b6cc524aa649cc3c62902946),(382,p 0xdaa52924d31ce61a2948),(76,p 0x36a94a4933c7398314a)] ?_
  decide +kernel

theorem step24346 : Forces 14 118 11 [1,3,0,9,10,8,0,0,6,0,0,2,5] [] Required := by
  refine priced 10001 [(455,p 0x6db354932a92730939441c834618830c2),(227,p 0x6db35492ea92730839439c834518828c2),(227,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step45122 : Forces 14 118 12 [1,3,0,9,0,8,10,0,6,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step45123 : Forces 14 118 12 [1,3,11,9,0,8,10,0,6,0,0,2,5] [] Required := by
  refine priced 9999 [(426,p 0x36d9aa49729071283111ca40c51852882942),(212,p 0x36d9aa495290712830f1ca40c51852882942),(213,p 0xdb66a9254941c4a0c3c62902946),(638,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step45124 : Forces 14 118 12 [1,3,0,9,11,8,10,0,6,0,0,2,5] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b9483894184a0a34618830c2),(2,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step83692 : Forces 14 118 13 [1,3,0,9,0,8,10,11,6,0,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83693 : Forces 14 118 13 [1,3,12,9,0,8,10,11,6,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step83694 : Forces 14 118 13 [1,3,0,9,12,8,10,11,6,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step83695 : Forces 14 118 13 [1,3,0,9,0,8,10,11,6,12,0,2,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step131255 : Forces 14 118 14 [1,3,0,9,0,8,10,11,6,0,12,2,5] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131256 : Forces 14 118 14 [1,3,13,9,0,8,10,11,6,0,12,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step131257 : Forces 14 118 14 [1,3,0,9,13,8,10,11,6,0,12,2,5] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step131258 : Forces 14 118 14 [1,3,0,9,0,8,10,11,6,13,12,2,5] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step83696 : Forces 14 118 13 [1,3,0,9,0,8,10,11,6,0,12,2,5] [] Required := by
  refine splitGap ?_ step131255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131256⟩, True.intro⟩, step131257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45125 : Forces 14 118 12 [1,3,0,9,0,8,10,11,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step83692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83693⟩, True.intro⟩, step83694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83695⟩, step83696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45126 : Forces 14 118 12 [1,3,0,9,0,8,10,0,6,11,0,2,5] [] Required := by
  refine priced 1667 [(145,p 0x366ad435692e520e250622394834518828c2),(24,p 0x366ad435692a520e25061a294824418820c2)] ?_
  decide +kernel

theorem step45127 : Forces 14 118 12 [1,3,0,9,0,8,10,0,6,0,11,2,5] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step24347 : Forces 14 118 11 [1,3,0,9,0,8,10,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step45122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45123⟩, True.intro⟩, step45124⟩, True.intro⟩, True.intro⟩, step45125⟩, True.intro⟩, step45126⟩, step45127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45128 : Forces 14 118 12 [1,3,0,9,0,8,0,10,6,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45129 : Forces 14 118 12 [1,3,11,9,0,8,0,10,6,0,0,2,5] [] Required := by
  refine priced 10002 [(139,p 0x36d9aa48d520b9473131ca40c51862883142),(278,p 0x36d9aa48b520a9273131ca40c51862883142),(416,p 0xdb66a9229482649cc3c62902946),(556,p 0x36a94a4931ce61a2948)] ?_
  decide +kernel

theorem step45130 : Forces 14 118 12 [1,3,0,9,11,8,0,10,6,0,0,2,5] [] Required := by
  refine priced 5002 [(230,p 0x36d9aa48d520a94730939441c834618830c2),(115,p 0x36d9aa48d520a92730839439c834618830c2),(287,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83697 : Forces 14 118 13 [1,3,0,9,0,8,11,10,6,0,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83698 : Forces 14 118 13 [1,3,12,9,0,8,11,10,6,0,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step83699 : Forces 14 118 13 [1,3,0,9,12,8,11,10,6,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step83700 : Forces 14 118 13 [1,3,0,9,0,8,11,10,6,12,0,2,5] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad22d6822394834518828c2),(527,p 0x366ad435691e31482c518828c2)] ?_
  decide +kernel

theorem step83701 : Forces 14 118 13 [1,3,0,9,0,8,11,10,6,0,12,2,5] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step45131 : Forces 14 118 12 [1,3,0,9,0,8,11,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step83697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83698⟩, True.intro⟩, step83699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83700⟩, step83701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45132 : Forces 14 118 12 [1,3,0,9,0,8,0,10,6,11,0,2,5] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step83702 : Forces 14 118 13 [1,3,0,9,0,8,0,10,6,0,11,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83703 : Forces 14 118 13 [1,3,12,9,0,8,0,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step83704 : Forces 14 118 13 [1,3,0,9,12,8,0,10,6,0,11,2,5] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159814 : Forces 14 118 15 [1,3,0,9,0,8,12,10,6,0,11,2,5] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159815 : Forces 14 118 15 [1,3,14,9,0,8,12,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step159816 : Forces 14 118 15 [1,3,0,9,14,8,12,10,6,0,11,2,5] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step159817 : Forces 14 118 15 [1,3,0,9,0,8,12,10,6,14,11,2,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step131259 : Forces 14 118 14 [1,3,0,9,0,8,12,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step159814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159815⟩, True.intro⟩, step159816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83705 : Forces 14 118 13 [1,3,0,9,0,8,12,10,6,0,11,2,5] [] Required := by
  refine advance 10 12 ?_ step131259
  decide +kernel

theorem step83706 : Forces 14 118 13 [1,3,0,9,0,8,0,10,6,12,11,2,5] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step45133 : Forces 14 118 12 [1,3,0,9,0,8,0,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step83702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83703⟩, True.intro⟩, step83704⟩, True.intro⟩, step83705⟩, True.intro⟩, True.intro⟩, step83706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24348 : Forces 14 118 11 [1,3,0,9,0,8,0,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step45128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45129⟩, True.intro⟩, step45130⟩, True.intro⟩, step45131⟩, True.intro⟩, True.intro⟩, step45132⟩, step45133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24349 : Forces 14 118 11 [1,3,0,9,0,8,0,0,6,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad25d524e622394834518828c2),(1,p 0x366ad455320e61e314824418820c2)] ?_
  decide +kernel

theorem step45134 : Forces 14 118 12 [1,3,0,9,0,8,0,0,6,0,10,2,5] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step45135 : Forces 14 118 12 [1,3,11,9,0,8,0,0,6,0,10,2,5] [] Required := by
  refine priced 4 [(1,p 0x2a52924cf1ce61a2948),(1,p 0xa94a4933c7398294a)] ?_
  decide +kernel

theorem step45136 : Forces 14 118 12 [1,3,0,9,11,8,0,0,6,0,10,2,5] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730939439c834518828c2)] ?_
  decide +kernel

theorem step45137 : Forces 14 118 12 [1,3,0,9,0,8,11,0,6,0,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step45138 : Forces 14 118 12 [1,3,0,9,0,8,0,11,6,0,10,2,5] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step45139 : Forces 14 118 12 [1,3,0,9,0,8,0,0,6,11,10,2,5] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step24350 : Forces 14 118 11 [1,3,0,9,0,8,0,0,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step45134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45135⟩, True.intro⟩, step45136⟩, True.intro⟩, step45137⟩, step45138⟩, True.intro⟩, step45139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12982 : Forces 14 118 10 [1,3,0,9,0,8,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step24344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24345⟩, True.intro⟩, step24346⟩, True.intro⟩, step24347⟩, step24348⟩, True.intro⟩, step24349⟩, step24350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12983 : Forces 14 118 10 [1,3,0,0,9,8,0,0,6,0,0,2,5] [] Required := by
  refine priced 25 [(1,p 0xdb66a9265524e612728f34618830c2),(1,p 0xdb66a925d524e612728f34518828c2),(1,p 0x6d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step24351 : Forces 14 118 11 [1,3,0,0,0,8,9,0,6,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step24352 : Forces 14 118 11 [1,3,10,0,0,8,9,0,6,0,0,2,5] [] Required := by
  refine priced 10002 [(233,p 0x6db354932520e29062678c41862083102),(348,p 0x6db35492a520e25062278c41852082902),(233,p 0x6db31492a4a0e25061e68a41842082102),(698,p 0xdaa52924c841c6922106),(116,p 0xdaa52922108162108)] ?_
  decide +kernel

theorem step45140 : Forces 14 118 12 [1,3,0,10,0,8,9,0,6,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step45141 : Forces 14 118 12 [1,3,11,10,0,8,9,0,6,0,0,2,5] [] Required := by
  refine priced 9999 [(426,p 0x36d9aa49729071283111ca40c51852882942),(212,p 0x36d9aa495290712830f1ca40c51852882942),(213,p 0xdb66a9254941c4a0c3c62902946),(638,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step45142 : Forces 14 118 12 [1,3,0,10,11,8,9,0,6,0,0,2,5] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b9483894184a0a34618830c2),(2,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step45143 : Forces 14 118 12 [1,3,0,10,0,8,9,11,6,0,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step45144 : Forces 14 118 12 [1,3,0,10,0,8,9,0,6,11,0,2,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step83707 : Forces 14 118 13 [1,3,0,10,0,8,9,0,6,0,11,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83708 : Forces 14 118 13 [1,3,12,10,0,8,9,0,6,0,11,2,5] [] Required := by
  refine priced 33 [(2,p 0xd9aa495250712830f1ca40a51852882942),(1,p 0x366a9254941c4a0c3c62902946),(3,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step83709 : Forces 14 118 13 [1,3,0,10,12,8,9,0,6,0,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step83710 : Forces 14 118 13 [1,3,0,10,0,8,9,12,6,0,11,2,5] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step83711 : Forces 14 118 13 [1,3,0,10,0,8,9,0,6,12,11,2,5] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step45145 : Forces 14 118 12 [1,3,0,10,0,8,9,0,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step83707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83708⟩, True.intro⟩, step83709⟩, True.intro⟩, True.intro⟩, step83710⟩, True.intro⟩, step83711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24353 : Forces 14 118 11 [1,3,0,10,0,8,9,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step45140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45141⟩, True.intro⟩, step45142⟩, True.intro⟩, True.intro⟩, step45143⟩, True.intro⟩, step45144⟩, step45145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24354 : Forces 14 118 11 [1,3,0,0,10,8,9,0,6,0,0,2,5] [] Required := by
  refine priced 9999 [(833,p 0x6db35492a520e250610828f2c518828c2),(834,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step24355 : Forces 14 118 11 [1,3,0,0,0,8,9,10,6,0,0,2,5] [] Required := by
  refine priced 10003 [(278,p 0x6db35491aa40b51c528c4d134618830c2),(185,p 0x1b6cc52452903cd24418820c2),(648,p 0x1b64a52452903cd24418820c2),(556,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step24356 : Forces 14 118 11 [1,3,0,0,0,8,9,0,6,10,0,2,5] [] Required := by
  refine priced 10001 [(625,p 0x6cd5a86ad254a41c520c44f34518828c2),(78,p 0x6cd5a862d254a41c4a0c44d24418820c2),(391,p 0x6cd5a862d254941c4a0c3cd24418820c2),(312,p 0xc5ac42103491c318818c2)] ?_
  decide +kernel

theorem step24357 : Forces 14 118 11 [1,3,0,0,0,8,9,0,6,0,10,2,5] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step12984 : Forces 14 118 10 [1,3,0,0,0,8,9,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step24351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24352⟩, step24353⟩, step24354⟩, True.intro⟩, True.intro⟩, step24355⟩, True.intro⟩, step24356⟩, step24357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24358 : Forces 14 118 11 [1,3,0,0,0,8,0,9,6,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step24359 : Forces 14 118 11 [1,3,10,0,0,8,0,9,6,0,0,2,5] [] Required := by
  refine priced 10005 [(541,p 0x6db354918a41528e62678c41862083102),(270,p 0x6d9294914a41320e61a58841842082102),(540,p 0xdaa52924473986922106),(541,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step45146 : Forces 14 118 12 [1,3,0,10,0,8,0,9,6,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45147 : Forces 14 118 12 [1,3,11,10,0,8,0,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step45148 : Forces 14 118 12 [1,3,0,10,11,8,0,9,6,0,0,2,5] [] Required := by
  refine priced 5002 [(230,p 0x36d9aa48d520a94730939441c834618830c2),(115,p 0x36d9aa48d520a92730839439c834618830c2),(287,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step45149 : Forces 14 118 12 [1,3,0,10,0,8,11,9,6,0,0,2,5] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48d520528e294626414834618830c2),(334,p 0xdb6529229481e314824418820c2),(666,p 0xdb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step45150 : Forces 14 118 12 [1,3,0,10,0,8,0,9,6,11,0,2,5] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step83712 : Forces 14 118 13 [1,3,0,10,0,8,0,9,6,0,11,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83713 : Forces 14 118 13 [1,3,12,10,0,8,0,9,6,0,11,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step83714 : Forces 14 118 13 [1,3,0,10,12,8,0,9,6,0,11,2,5] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159818 : Forces 14 118 15 [1,3,0,10,0,8,12,9,6,0,11,2,5] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159819 : Forces 14 118 15 [1,3,14,10,0,8,12,9,6,0,11,2,5] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step180458 : Forces 14 118 17 [1,3,0,10,14,8,12,9,6,0,11,2,5] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180459 : Forces 14 118 17 [1,3,16,10,14,8,12,9,6,0,11,2,5] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step180460 : Forces 14 118 17 [1,3,0,10,14,8,12,9,6,16,11,2,5] [] Required := by
  refine collision 4 7 9 13 34 ?_
  decide +kernel

theorem step173323 : Forces 14 118 16 [1,3,0,10,14,8,12,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step180458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159820 : Forces 14 118 15 [1,3,0,10,14,8,12,9,6,0,11,2,5] [] Required := by
  refine advance 7 9 ?_ step173323
  decide +kernel

theorem step159821 : Forces 14 118 15 [1,3,0,10,0,8,12,9,6,14,11,2,5] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step131260 : Forces 14 118 14 [1,3,0,10,0,8,12,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step159818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159819⟩, True.intro⟩, step159820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83715 : Forces 14 118 13 [1,3,0,10,0,8,12,9,6,0,11,2,5] [] Required := by
  refine advance 10 12 ?_ step131260
  decide +kernel

theorem step83716 : Forces 14 118 13 [1,3,0,10,0,8,0,9,6,12,11,2,5] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step45151 : Forces 14 118 12 [1,3,0,10,0,8,0,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step83712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83713⟩, True.intro⟩, step83714⟩, True.intro⟩, step83715⟩, True.intro⟩, True.intro⟩, step83716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24360 : Forces 14 118 11 [1,3,0,10,0,8,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step45146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45147⟩, True.intro⟩, step45148⟩, True.intro⟩, step45149⟩, True.intro⟩, True.intro⟩, step45150⟩, step45151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24361 : Forces 14 118 11 [1,3,0,0,10,8,0,9,6,0,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612728f34618830c2),(666,p 0x6ca52888e730b1c318818c2)] ?_
  decide +kernel

theorem step24362 : Forces 14 118 11 [1,3,0,0,0,8,10,9,6,0,0,2,5] [] Required := by
  refine priced 10003 [(278,p 0x6db35491aa40b51c528c4d134618830c2),(185,p 0x1b6cc52452903cd24418820c2),(648,p 0x1b64a52452903cd24418820c2),(556,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step24363 : Forces 14 118 11 [1,3,0,0,0,8,0,9,6,10,0,2,5] [] Required := by
  refine priced 10000 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(263,p 0x366ad431692649cc3cd24418820c2),(264,p 0x1b356a2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step24364 : Forces 14 118 11 [1,3,0,0,0,8,0,9,6,0,10,2,5] [] Required := by
  refine priced 10004 [(414,p 0x366a9235482a49cc4cf34618830c2),(552,p 0x36629229482649cc3cd24418820c2),(137,p 0x294a2239cc3491c318818c2),(69,p 0xa52839ce2c91c318818c2),(1104,p 0x739c59218c6)] ?_
  decide +kernel

theorem step12985 : Forces 14 118 10 [1,3,0,0,0,8,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step24358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24359⟩, step24360⟩, step24361⟩, True.intro⟩, step24362⟩, True.intro⟩, True.intro⟩, step24363⟩, step24364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12986 : Forces 14 118 10 [1,3,0,0,0,8,0,0,6,9,0,2,5] [] Required := by
  refine priced 33 [(2,p 0xd9ab50d5a4caa51cc44f34618830c2),(1,p 0xd9ab50c5a4aa641cc3cd24418820c2),(1,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12987 : Forces 14 118 10 [1,3,0,0,0,8,0,0,6,0,9,2,5] [] Required := by
  refine priced 9999 [(37,p 0x6cd524daa49cc4cf34618830c2),(111,p 0x6cd524ca649cc44f34618830c2),(185,p 0x6cd524aa649cc44f2c518828c2),(741,p 0x6cc524aa641cc3cd24418820c2),(704,p 0xa52899e39cc3491c318818c2),(1074,p 0x111ce7162108)] ?_
  decide +kernel

theorem step6135 : Forces 14 118 9 [1,3,0,0,0,8,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step12980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12981⟩, step12982⟩, step12983⟩, True.intro⟩, step12984⟩, step12985⟩, True.intro⟩, step12986⟩, step12987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12988 : Forces 14 118 10 [1,3,0,0,0,0,8,0,6,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step12989 : Forces 14 118 10 [1,3,9,0,0,0,8,0,6,0,0,2,5] [] Required := by
  refine priced 10001 [(417,p 0xdb66a9254a41c9a678c41852082902),(416,p 0xdb66a9254a41c99e68a41852082902),(834,p 0x36a94a49321071e6922106)] ?_
  decide +kernel

theorem step12990 : Forces 14 118 10 [1,3,0,9,0,0,8,0,6,0,0,2,5] [] Required := by
  refine priced 10001 [(804,p 0xdb66a9254a41c9a239482c518828c2),(89,p 0xdb6629254941c99e31482c418820c2),(178,p 0xdb252924c941c89e314824418820c2),(179,p 0xdae52924c941c89a294824418820c2),(89,p 0x18b588420318c),(268,p 0x16b588420318c)] ?_
  decide +kernel

theorem step12991 : Forces 14 118 10 [1,3,0,0,9,0,8,0,6,0,0,2,5] [] Required := by
  refine priced 9999 [(833,p 0xdb66a9254a41c990628f2c518828c2),(834,p 0xdaa52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step24365 : Forces 14 118 11 [1,3,0,0,0,9,8,0,6,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step24366 : Forces 14 118 11 [1,3,10,0,0,9,8,0,6,0,0,2,5] [] Required := by
  refine priced 9999 [(714,p 0x6db35492a520e25062278c41852082902),(715,p 0xdaa52924c841c6922106),(357,p 0x32a94a4932107162108),(357,p 0xcaa52922108162108)] ?_
  decide +kernel

theorem step45152 : Forces 14 118 12 [1,3,0,10,0,9,8,0,6,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step45153 : Forces 14 118 12 [1,3,11,10,0,9,8,0,6,0,0,2,5] [] Required := by
  refine priced 9999 [(426,p 0x36d9aa49729071283111ca40c51852882942),(212,p 0x36d9aa495290712830f1ca40c51852882942),(213,p 0xdb66a9254941c4a0c3c62902946),(638,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step45154 : Forces 14 118 12 [1,3,0,10,11,9,8,0,6,0,0,2,5] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b9483894184a0a34618830c2),(2,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step45155 : Forces 14 118 12 [1,3,0,10,0,9,8,11,6,0,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step45156 : Forces 14 118 12 [1,3,0,10,0,9,8,0,6,11,0,2,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step83717 : Forces 14 118 13 [1,3,0,10,0,9,8,0,6,0,11,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83718 : Forces 14 118 13 [1,3,12,10,0,9,8,0,6,0,11,2,5] [] Required := by
  refine priced 33 [(2,p 0xd9aa495250712830f1ca40a51852882942),(1,p 0x366a9254941c4a0c3c62902946),(3,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step83719 : Forces 14 118 13 [1,3,0,10,12,9,8,0,6,0,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step83720 : Forces 14 118 13 [1,3,0,10,0,9,8,12,6,0,11,2,5] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step83721 : Forces 14 118 13 [1,3,0,10,0,9,8,0,6,12,11,2,5] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step45157 : Forces 14 118 12 [1,3,0,10,0,9,8,0,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step83717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83718⟩, True.intro⟩, step83719⟩, True.intro⟩, True.intro⟩, step83720⟩, True.intro⟩, step83721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24367 : Forces 14 118 11 [1,3,0,10,0,9,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step45152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45153⟩, True.intro⟩, step45154⟩, True.intro⟩, True.intro⟩, step45155⟩, True.intro⟩, step45156⟩, step45157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24368 : Forces 14 118 11 [1,3,0,0,10,9,8,0,6,0,0,2,5] [] Required := by
  refine priced 9999 [(476,p 0x6db35492a520e250612828f2c518828c2),(476,p 0x6db35492a4a0e250610828f2c518828c2),(477,p 0x1b54a52499083891c318818c2)] ?_
  decide +kernel

theorem step24369 : Forces 14 118 11 [1,3,0,0,0,9,8,10,6,0,0,2,5] [] Required := by
  refine priced 10003 [(278,p 0x6db35491aa40b51c528c4d134618830c2),(185,p 0x1b6cc52452903cd24418820c2),(648,p 0x1b64a52452903cd24418820c2),(556,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step24370 : Forces 14 118 11 [1,3,0,0,0,9,8,0,6,10,0,2,5] [] Required := by
  refine priced 10001 [(625,p 0x6cd5a86ad254a41c520c44f34518828c2),(78,p 0x6cd5a862d254a41c4a0c44d24418820c2),(391,p 0x6cd5a862d254941c4a0c3cd24418820c2),(312,p 0xc5ac42103491c318818c2)] ?_
  decide +kernel

theorem step24371 : Forces 14 118 11 [1,3,0,0,0,9,8,0,6,0,10,2,5] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step12992 : Forces 14 118 10 [1,3,0,0,0,9,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step24365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24366⟩, step24367⟩, step24368⟩, True.intro⟩, True.intro⟩, step24369⟩, True.intro⟩, step24370⟩, step24371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12993 : Forces 14 118 10 [1,3,0,0,0,0,8,9,6,0,0,2,5] [] Required := by
  refine priced 9998 [(513,p 0xdb66a92314814a39344f2c518828c2),(256,p 0xdb66292294814a39344f2c518828c2),(769,p 0x36a94a49134b24318818c2)] ?_
  decide +kernel

theorem step12994 : Forces 14 118 10 [1,3,0,0,0,0,8,0,6,9,0,2,5] [] Required := by
  refine priced 10001 [(857,p 0xd9ab50d5a4a94839344f2c518828c2),(286,p 0xd9ab50c5a4a9483933cb24418820c2),(286,p 0x34529418c6),(285,p 0x631818c6)] ?_
  decide +kernel

theorem step12995 : Forces 14 118 10 [1,3,0,0,0,0,8,0,6,0,9,2,5] [] Required := by
  refine priced 10003 [(108,p 0x6cd524c94839344f2c518828c2),(537,p 0x6cd524a92839344f2c518828c2),(323,p 0x6cd524a9283933cd2c418820c2),(322,p 0x54a524990838f34b1c318818c2),(323,p 0xa528990838f2c91c318818c2),(322,p 0x84206962108)] ?_
  decide +kernel

theorem step6136 : Forces 14 118 9 [1,3,0,0,0,0,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step12988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12989⟩, step12990⟩, step12991⟩, step12992⟩, True.intro⟩, step12993⟩, True.intro⟩, step12994⟩, step12995⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
