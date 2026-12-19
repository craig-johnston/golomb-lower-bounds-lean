import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24530 : Forces 14 118 11 [1,6,0,4,0,0,0,8,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step24531 : Forces 14 118 11 [1,6,10,4,0,0,0,8,0,0,9,2,3] [] Required := by
  refine collision 2 4 10 13 14 ?_
  decide +kernel

theorem step24532 : Forces 14 118 11 [1,6,0,4,10,0,0,8,0,0,9,2,3] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step24533 : Forces 14 118 11 [1,6,0,4,0,10,0,8,0,0,9,2,3] [] Required := by
  refine priced 9998 [(769,p 0x36c94941320e61e31482c418820c2),(769,p 0x36a92941120e61a314824418820c2),(2308,p 0x12948739c294a)] ?_
  decide +kernel

theorem step24534 : Forces 14 118 11 [1,6,0,4,0,0,10,8,0,0,9,2,3] [] Required := by
  refine priced 10002 [(714,p 0x36c94940949c89e31482c418820c2),(715,p 0x36a92940949c89a314824418820c2),(714,p 0xa92948d2c529018c6),(1428,p 0x25291a294a)] ?_
  decide +kernel

theorem step24535 : Forces 14 118 11 [1,6,0,4,0,0,0,8,10,0,9,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x365a9229482689a31482c418820c2),(2857,p 0x79a294a)] ?_
  decide +kernel

theorem step24536 : Forces 14 118 11 [1,6,0,4,0,0,0,8,0,10,9,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1729282689a31482c418820c2),(1428,p 0x25291e6962948)] ?_
  decide +kernel

theorem step13086 : Forces 14 118 10 [1,6,0,4,0,0,0,8,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step24530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24531⟩, True.intro⟩, step24532⟩, step24533⟩, step24534⟩, True.intro⟩, step24535⟩, step24536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13087 : Forces 14 118 10 [1,6,0,4,0,0,0,0,8,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step13088 : Forces 14 118 10 [1,6,9,4,0,0,0,0,8,0,0,2,3] [] Required := by
  refine priced 13 [(1,p 0xdb66a925d54d11ca40c51852882942),(1,p 0x1b54a5249a27962948)] ?_
  decide +kernel

theorem step13089 : Forces 14 118 10 [1,6,0,4,9,0,0,0,8,0,0,2,3] [] Required := by
  refine priced 10000 [(154,p 0xdb66a925d54c9314398834518828c2),(615,p 0xdb66a925d54c8314398834518828c2),(154,p 0xdb66a925534c8314398834518828c2),(154,p 0x1b294a2699e318a24318818c2),(154,p 0x1ab5933c631818c6)] ?_
  decide +kernel

theorem step24537 : Forces 14 118 11 [1,6,0,4,0,9,0,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step24538 : Forces 14 118 11 [1,6,10,4,0,9,0,0,8,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step24539 : Forces 14 118 11 [1,6,0,4,10,9,0,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x6db354932a92730939441c834618830c2),(227,p 0x6db35492ea92730839439c834518828c2),(227,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step45446 : Forces 14 118 12 [1,6,0,4,0,9,10,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step45447 : Forces 14 118 12 [1,6,11,4,0,9,10,0,8,0,0,2,3] [] Required := by
  refine priced 9999 [(426,p 0x36d9aa49729071283111ca40c51852882942),(212,p 0x36d9aa495290712830f1ca40c51852882942),(213,p 0xdb66a9254941c4a0c3c62902946),(638,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step45448 : Forces 14 118 12 [1,6,0,4,11,9,10,0,8,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step45449 : Forces 14 118 12 [1,6,0,4,0,9,10,11,8,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step45450 : Forces 14 118 12 [1,6,0,4,0,9,10,0,8,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step83962 : Forces 14 118 13 [1,6,0,4,0,9,10,0,8,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83963 : Forces 14 118 13 [1,6,12,4,0,9,10,0,8,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83964 : Forces 14 118 13 [1,6,0,4,12,9,10,0,8,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159972 : Forces 14 118 15 [1,6,0,4,0,9,10,12,8,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159973 : Forces 14 118 15 [1,6,14,4,0,9,10,12,8,0,11,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step173385 : Forces 14 118 16 [1,6,0,4,14,9,10,12,8,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173386 : Forces 14 118 16 [1,6,15,4,14,9,10,12,8,0,11,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step173387 : Forces 14 118 16 [1,6,0,4,14,9,10,12,8,15,11,2,3] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step159974 : Forces 14 118 15 [1,6,0,4,14,9,10,12,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step173385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159975 : Forces 14 118 15 [1,6,0,4,0,9,10,12,8,14,11,2,3] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step131415 : Forces 14 118 14 [1,6,0,4,0,9,10,12,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step159972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159973⟩, True.intro⟩, step159974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83965 : Forces 14 118 13 [1,6,0,4,0,9,10,12,8,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131415
  decide +kernel

theorem step83966 : Forces 14 118 13 [1,6,0,4,0,9,10,0,8,12,11,2,3] [] Required := by
  refine priced 10001 [(417,p 0x32520e250622414834518828c2),(416,p 0x2a4a0e25061e39482c418820c2),(417,p 0x264a0e21061a31482c418820c2)] ?_
  decide +kernel

theorem step45451 : Forces 14 118 12 [1,6,0,4,0,9,10,0,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step83962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83963⟩, True.intro⟩, step83964⟩, True.intro⟩, True.intro⟩, step83965⟩, True.intro⟩, step83966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24540 : Forces 14 118 11 [1,6,0,4,0,9,10,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step45446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45447⟩, True.intro⟩, step45448⟩, True.intro⟩, True.intro⟩, step45449⟩, True.intro⟩, step45450⟩, step45451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45452 : Forces 14 118 12 [1,6,0,4,0,9,0,10,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45453 : Forces 14 118 12 [1,6,11,4,0,9,0,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step45454 : Forces 14 118 12 [1,6,0,4,11,9,0,10,8,0,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step83967 : Forces 14 118 13 [1,6,0,4,0,9,11,10,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83968 : Forces 14 118 13 [1,6,12,4,0,9,11,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step83969 : Forces 14 118 13 [1,6,0,4,12,9,11,10,8,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step83970 : Forces 14 118 13 [1,6,0,4,0,9,11,10,8,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step131416 : Forces 14 118 14 [1,6,0,4,0,9,11,10,8,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131417 : Forces 14 118 14 [1,6,13,4,0,9,11,10,8,0,12,2,3] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step131418 : Forces 14 118 14 [1,6,0,4,13,9,11,10,8,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step131419 : Forces 14 118 14 [1,6,0,4,0,9,11,10,8,13,12,2,3] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step83971 : Forces 14 118 13 [1,6,0,4,0,9,11,10,8,0,12,2,3] [] Required := by
  refine splitGap ?_ step131416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131417⟩, True.intro⟩, step131418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45455 : Forces 14 118 12 [1,6,0,4,0,9,11,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step83967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83968⟩, True.intro⟩, step83969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83970⟩, step83971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45456 : Forces 14 118 12 [1,6,0,4,0,9,0,10,8,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(555,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step83972 : Forces 14 118 13 [1,6,0,4,0,9,0,10,8,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83973 : Forces 14 118 13 [1,6,12,4,0,9,0,10,8,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83974 : Forces 14 118 13 [1,6,0,4,12,9,0,10,8,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159976 : Forces 14 118 15 [1,6,0,4,0,9,12,10,8,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159977 : Forces 14 118 15 [1,6,14,4,0,9,12,10,8,0,11,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step159978 : Forces 14 118 15 [1,6,0,4,14,9,12,10,8,0,11,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step159979 : Forces 14 118 15 [1,6,0,4,0,9,12,10,8,14,11,2,3] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step131420 : Forces 14 118 14 [1,6,0,4,0,9,12,10,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step159976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159977⟩, True.intro⟩, step159978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83975 : Forces 14 118 13 [1,6,0,4,0,9,12,10,8,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131420
  decide +kernel

theorem step83976 : Forces 14 118 13 [1,6,0,4,0,9,0,10,8,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step45457 : Forces 14 118 12 [1,6,0,4,0,9,0,10,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step83972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83973⟩, True.intro⟩, step83974⟩, True.intro⟩, step83975⟩, True.intro⟩, True.intro⟩, step83976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24541 : Forces 14 118 11 [1,6,0,4,0,9,0,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step45452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45453⟩, True.intro⟩, step45454⟩, True.intro⟩, step45455⟩, True.intro⟩, True.intro⟩, step45456⟩, step45457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24542 : Forces 14 118 11 [1,6,0,4,0,9,0,0,8,10,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad255524e61e394834518828c2),(370,p 0x6cd5a86ad255524e61e39482c418820c2)] ?_
  decide +kernel

theorem step24543 : Forces 14 118 11 [1,6,0,4,0,9,0,0,8,0,10,2,3] [] Required := by
  refine priced 10000 [(741,p 0x366a9255324e61e394834518828c2),(370,p 0x366a9255324e61e39482c418820c2),(1111,p 0x2239ce)] ?_
  decide +kernel

theorem step13090 : Forces 14 118 10 [1,6,0,4,0,9,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step24537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24538⟩, True.intro⟩, step24539⟩, True.intro⟩, step24540⟩, step24541⟩, True.intro⟩, step24542⟩, step24543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24544 : Forces 14 118 11 [1,6,0,4,0,0,9,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step24545 : Forces 14 118 11 [1,6,10,4,0,0,9,0,8,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x6db31492a520e4cf1ca40c51852882942),(1429,p 0xdaa52924c841c7962948)] ?_
  decide +kernel

theorem step24546 : Forces 14 118 11 [1,6,0,4,10,0,9,0,8,0,0,2,3] [] Required := by
  refine priced 10000 [(339,p 0x6db35492e520e4c8314418834518828c2),(169,p 0x6db35492e520e4c8314398834518828c2),(339,p 0x6db35492a4a0e4c8314398834518828c2),(170,p 0x6db31492a4a0e44731439882c518828c2),(508,p 0xb5ac4210)] ?_
  decide +kernel

theorem step45458 : Forces 14 118 12 [1,6,0,4,0,10,9,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step45459 : Forces 14 118 12 [1,6,11,4,0,10,9,0,8,0,0,2,3] [] Required := by
  refine priced 9999 [(426,p 0x36d9aa49729071283111ca40c51852882942),(212,p 0x36d9aa495290712830f1ca40c51852882942),(213,p 0xdb66a9254941c4a0c3c62902946),(638,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step45460 : Forces 14 118 12 [1,6,0,4,11,10,9,0,8,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step45461 : Forces 14 118 12 [1,6,0,4,0,10,9,11,8,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step45462 : Forces 14 118 12 [1,6,0,4,0,10,9,0,8,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step83977 : Forces 14 118 13 [1,6,0,4,0,10,9,0,8,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83978 : Forces 14 118 13 [1,6,12,4,0,10,9,0,8,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83979 : Forces 14 118 13 [1,6,0,4,12,10,9,0,8,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159980 : Forces 14 118 15 [1,6,0,4,0,10,9,12,8,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159981 : Forces 14 118 15 [1,6,14,4,0,10,9,12,8,0,11,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step173388 : Forces 14 118 16 [1,6,0,4,14,10,9,12,8,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173389 : Forces 14 118 16 [1,6,15,4,14,10,9,12,8,0,11,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step173390 : Forces 14 118 16 [1,6,0,4,14,10,9,12,8,15,11,2,3] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step159982 : Forces 14 118 15 [1,6,0,4,14,10,9,12,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step173388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159983 : Forces 14 118 15 [1,6,0,4,0,10,9,12,8,14,11,2,3] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step131421 : Forces 14 118 14 [1,6,0,4,0,10,9,12,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step159980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159981⟩, True.intro⟩, step159982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83980 : Forces 14 118 13 [1,6,0,4,0,10,9,12,8,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131421
  decide +kernel

theorem step83981 : Forces 14 118 13 [1,6,0,4,0,10,9,0,8,12,11,2,3] [] Required := by
  refine priced 10003 [(526,p 0x2e520e250622394834518828c2),(527,p 0x2a520e25061e31482c518828c2)] ?_
  decide +kernel

theorem step45463 : Forces 14 118 12 [1,6,0,4,0,10,9,0,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step83977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83978⟩, True.intro⟩, step83979⟩, True.intro⟩, True.intro⟩, step83980⟩, True.intro⟩, step83981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24547 : Forces 14 118 11 [1,6,0,4,0,10,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step45458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45459⟩, True.intro⟩, step45460⟩, True.intro⟩, True.intro⟩, step45461⟩, True.intro⟩, step45462⟩, step45463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45464 : Forces 14 118 12 [1,6,0,4,0,0,9,10,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step45465 : Forces 14 118 12 [1,6,11,4,0,0,9,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step45466 : Forces 14 118 12 [1,6,0,4,11,0,9,10,8,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b6cd52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step83982 : Forces 14 118 13 [1,6,0,4,0,11,9,10,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83983 : Forces 14 118 13 [1,6,12,4,0,11,9,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step83984 : Forces 14 118 13 [1,6,0,4,12,11,9,10,8,0,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step83985 : Forces 14 118 13 [1,6,0,4,0,11,9,10,8,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step131422 : Forces 14 118 14 [1,6,0,4,0,11,9,10,8,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131423 : Forces 14 118 14 [1,6,13,4,0,11,9,10,8,0,12,2,3] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step131424 : Forces 14 118 14 [1,6,0,4,13,11,9,10,8,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step131425 : Forces 14 118 14 [1,6,0,4,0,11,9,10,8,13,12,2,3] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step83986 : Forces 14 118 13 [1,6,0,4,0,11,9,10,8,0,12,2,3] [] Required := by
  refine splitGap ?_ step131422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131423⟩, True.intro⟩, step131424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45467 : Forces 14 118 12 [1,6,0,4,0,11,9,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step83982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83983⟩, True.intro⟩, step83984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83985⟩, step83986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45468 : Forces 14 118 12 [1,6,0,4,0,0,9,10,8,11,0,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step83987 : Forces 14 118 13 [1,6,0,4,0,0,9,10,8,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step83988 : Forces 14 118 13 [1,6,12,4,0,0,9,10,8,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83989 : Forces 14 118 13 [1,6,0,4,12,0,9,10,8,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159984 : Forces 14 118 15 [1,6,0,4,0,12,9,10,8,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159985 : Forces 14 118 15 [1,6,14,4,0,12,9,10,8,0,11,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step159986 : Forces 14 118 15 [1,6,0,4,14,12,9,10,8,0,11,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step159987 : Forces 14 118 15 [1,6,0,4,0,12,9,10,8,14,11,2,3] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step131426 : Forces 14 118 14 [1,6,0,4,0,12,9,10,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step159984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159985⟩, True.intro⟩, step159986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83990 : Forces 14 118 13 [1,6,0,4,0,12,9,10,8,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131426
  decide +kernel

theorem step83991 : Forces 14 118 13 [1,6,0,4,0,0,9,10,8,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step45469 : Forces 14 118 12 [1,6,0,4,0,0,9,10,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step83987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83988⟩, True.intro⟩, step83989⟩, step83990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24548 : Forces 14 118 11 [1,6,0,4,0,0,9,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step45464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45465⟩, True.intro⟩, step45466⟩, step45467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45468⟩, step45469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24549 : Forces 14 118 11 [1,6,0,4,0,0,9,0,8,10,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c99e394834518828c2),(370,p 0x6cd5a86ad254a41c99e39482c418820c2),(370,p 0x8420318c)] ?_
  decide +kernel

theorem step24550 : Forces 14 118 11 [1,6,0,4,0,0,9,0,8,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step13091 : Forces 14 118 10 [1,6,0,4,0,0,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step24544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24545⟩, True.intro⟩, step24546⟩, step24547⟩, True.intro⟩, step24548⟩, True.intro⟩, step24549⟩, step24550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24551 : Forces 14 118 11 [1,6,0,4,0,0,0,9,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step24552 : Forces 14 118 11 [1,6,10,4,0,0,0,9,8,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step24553 : Forces 14 118 11 [1,6,0,4,10,0,0,9,8,0,0,2,3] [] Required := by
  refine priced 10000 [(182,p 0x6db35491aa4154c9314418834618830c2),(363,p 0x6db354916a4154c8314418834518828c2),(182,p 0x6db354916a4154c8314398834518828c2),(182,p 0x6db2d4914a41344731439882c518828c2),(364,p 0x36529444631820c6)] ?_
  decide +kernel

theorem step45470 : Forces 14 118 12 [1,6,0,4,0,10,0,9,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45471 : Forces 14 118 12 [1,6,11,4,0,10,0,9,8,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step45472 : Forces 14 118 12 [1,6,0,4,11,10,0,9,8,0,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step83992 : Forces 14 118 13 [1,6,0,4,0,10,11,9,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83993 : Forces 14 118 13 [1,6,12,4,0,10,11,9,8,0,0,2,3] [] Required := by
  refine priced 10002 [(435,p 0x36b94a48a52078c520528c2944),(435,p 0xdae529229481a3148),(1304,p 0xdae529229481a2948),(435,p 0xdaa529229481a2948)] ?_
  decide +kernel

theorem step83994 : Forces 14 118 13 [1,6,0,4,12,10,11,9,8,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa48b520528e34618828c2),(1,p 0x1b6cd52452902c518828c2)] ?_
  decide +kernel

theorem step83995 : Forces 14 118 13 [1,6,0,4,0,10,11,9,8,12,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83996 : Forces 14 118 13 [1,6,0,4,0,10,11,9,8,0,12,2,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step45473 : Forces 14 118 12 [1,6,0,4,0,10,11,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step83992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83993⟩, True.intro⟩, step83994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83995⟩, step83996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45474 : Forces 14 118 12 [1,6,0,4,0,10,0,9,8,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(555,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step83997 : Forces 14 118 13 [1,6,0,4,0,10,0,9,8,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83998 : Forces 14 118 13 [1,6,12,4,0,10,0,9,8,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83999 : Forces 14 118 13 [1,6,0,4,12,10,0,9,8,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159988 : Forces 14 118 15 [1,6,0,4,0,10,12,9,8,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159989 : Forces 14 118 15 [1,6,14,4,0,10,12,9,8,0,11,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step173391 : Forces 14 118 16 [1,6,0,4,14,10,12,9,8,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173392 : Forces 14 118 16 [1,6,15,4,14,10,12,9,8,0,11,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step173393 : Forces 14 118 16 [1,6,0,4,14,10,12,9,8,15,11,2,3] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step159990 : Forces 14 118 15 [1,6,0,4,14,10,12,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step173391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159991 : Forces 14 118 15 [1,6,0,4,0,10,12,9,8,14,11,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131427 : Forces 14 118 14 [1,6,0,4,0,10,12,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step159988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159989⟩, True.intro⟩, step159990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84000 : Forces 14 118 13 [1,6,0,4,0,10,12,9,8,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131427
  decide +kernel

theorem step84001 : Forces 14 118 13 [1,6,0,4,0,10,0,9,8,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step45475 : Forces 14 118 12 [1,6,0,4,0,10,0,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step83997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83998⟩, True.intro⟩, step83999⟩, True.intro⟩, step84000⟩, True.intro⟩, True.intro⟩, step84001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24554 : Forces 14 118 11 [1,6,0,4,0,10,0,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step45470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45471⟩, True.intro⟩, step45472⟩, True.intro⟩, step45473⟩, True.intro⟩, True.intro⟩, step45474⟩, step45475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45476 : Forces 14 118 12 [1,6,0,4,0,0,10,9,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step45477 : Forces 14 118 12 [1,6,11,4,0,0,10,9,8,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step84002 : Forces 14 118 13 [1,6,0,4,11,0,10,9,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step84003 : Forces 14 118 13 [1,6,12,4,11,0,10,9,8,0,0,2,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step84004 : Forces 14 118 13 [1,6,0,4,11,12,10,9,8,0,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step84005 : Forces 14 118 13 [1,6,0,4,11,0,10,9,8,12,0,2,3] [] Required := by
  refine priced 10001 [(625,p 0xd9ab50d5a45ad04c831441882c518828c2),(208,p 0x6cd5a85ad244831439882c518828c2),(104,p 0x6cd5a85ad244831439882c518820c2),(209,p 0x6cd5a85ad244731431882c518820c2)] ?_
  decide +kernel

theorem step84006 : Forces 14 118 13 [1,6,0,4,11,0,10,9,8,0,12,2,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step45478 : Forces 14 118 12 [1,6,0,4,11,0,10,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step84002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84003⟩, True.intro⟩, True.intro⟩, step84004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84005⟩, step84006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84007 : Forces 14 118 13 [1,6,0,4,0,11,10,9,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step84008 : Forces 14 118 13 [1,6,12,4,0,11,10,9,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step84009 : Forces 14 118 13 [1,6,0,4,12,11,10,9,8,0,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step84010 : Forces 14 118 13 [1,6,0,4,0,11,10,9,8,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435691e39482c518828c2)] ?_
  decide +kernel

theorem step84011 : Forces 14 118 13 [1,6,0,4,0,11,10,9,8,0,12,2,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step45479 : Forces 14 118 12 [1,6,0,4,0,11,10,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step84007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84008⟩, True.intro⟩, step84009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84010⟩, step84011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45480 : Forces 14 118 12 [1,6,0,4,0,0,10,9,8,11,0,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step84012 : Forces 14 118 13 [1,6,0,4,0,0,10,9,8,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step84013 : Forces 14 118 13 [1,6,12,4,0,0,10,9,8,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step84014 : Forces 14 118 13 [1,6,0,4,12,0,10,9,8,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159992 : Forces 14 118 15 [1,6,0,4,0,12,10,9,8,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159993 : Forces 14 118 15 [1,6,14,4,0,12,10,9,8,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x36529229481e3148),(1,p 0x1529491a2948)] ?_
  decide +kernel

theorem step173394 : Forces 14 118 16 [1,6,0,4,14,12,10,9,8,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173395 : Forces 14 118 16 [1,6,15,4,14,12,10,9,8,0,11,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step173396 : Forces 14 118 16 [1,6,0,4,14,12,10,9,8,15,11,2,3] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step159994 : Forces 14 118 15 [1,6,0,4,14,12,10,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step173394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159995 : Forces 14 118 15 [1,6,0,4,0,12,10,9,8,14,11,2,3] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step131428 : Forces 14 118 14 [1,6,0,4,0,12,10,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step159992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159993⟩, True.intro⟩, step159994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84015 : Forces 14 118 13 [1,6,0,4,0,12,10,9,8,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131428
  decide +kernel

theorem step84016 : Forces 14 118 13 [1,6,0,4,0,0,10,9,8,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step45481 : Forces 14 118 12 [1,6,0,4,0,0,10,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step84012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84013⟩, True.intro⟩, step84014⟩, step84015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24555 : Forces 14 118 11 [1,6,0,4,0,0,10,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step45476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45477⟩, True.intro⟩, step45478⟩, step45479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45480⟩, step45481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24556 : Forces 14 118 11 [1,6,0,4,0,0,0,9,8,10,0,2,3] [] Required := by
  refine priced 10000 [(769,p 0x6cd5a86ad22d682a9a2394834518828c2),(385,p 0x1b356a2689a314824418820c2),(384,p 0x1e318c)] ?_
  decide +kernel

theorem step45482 : Forces 14 118 12 [1,6,0,4,0,0,0,9,8,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step45483 : Forces 14 118 12 [1,6,11,4,0,0,0,9,8,0,10,2,3] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step45484 : Forces 14 118 12 [1,6,0,4,11,0,0,9,8,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step131429 : Forces 14 118 14 [1,6,0,4,0,11,0,9,8,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131430 : Forces 14 118 14 [1,6,13,4,0,11,0,9,8,0,10,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step131431 : Forces 14 118 14 [1,6,0,4,13,11,0,9,8,0,10,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step159996 : Forces 14 118 15 [1,6,0,4,0,11,13,9,8,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159997 : Forces 14 118 15 [1,6,14,4,0,11,13,9,8,0,10,2,3] [] Required := by
  refine collision 1 4 5 7 24 ?_
  decide +kernel

theorem step180501 : Forces 14 118 17 [1,6,0,4,14,11,13,9,8,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180502 : Forces 14 118 17 [1,6,16,4,14,11,13,9,8,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step180503 : Forces 14 118 17 [1,6,0,4,14,11,13,9,8,16,10,2,3] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step173397 : Forces 14 118 16 [1,6,0,4,14,11,13,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step180501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159998 : Forces 14 118 15 [1,6,0,4,14,11,13,9,8,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173397
  decide +kernel

theorem step159999 : Forces 14 118 15 [1,6,0,4,0,11,13,9,8,14,10,2,3] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step131432 : Forces 14 118 14 [1,6,0,4,0,11,13,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step159996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159997⟩, True.intro⟩, step159998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131433 : Forces 14 118 14 [1,6,0,4,0,11,0,9,8,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step84017 : Forces 14 118 13 [1,6,0,4,0,11,0,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step131429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131430⟩, True.intro⟩, step131431⟩, True.intro⟩, step131432⟩, True.intro⟩, True.intro⟩, step131433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45485 : Forces 14 118 12 [1,6,0,4,0,11,0,9,8,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step84017
  decide +kernel

theorem step131434 : Forces 14 118 14 [1,6,0,4,0,0,11,9,8,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step131435 : Forces 14 118 14 [1,6,13,4,0,0,11,9,8,0,10,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step131436 : Forces 14 118 14 [1,6,0,4,13,0,11,9,8,0,10,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step160000 : Forces 14 118 15 [1,6,0,4,0,13,11,9,8,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160001 : Forces 14 118 15 [1,6,14,4,0,13,11,9,8,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step180504 : Forces 14 118 17 [1,6,0,4,14,13,11,9,8,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180505 : Forces 14 118 17 [1,6,16,4,14,13,11,9,8,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step180506 : Forces 14 118 17 [1,6,0,4,14,13,11,9,8,16,10,2,3] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173398 : Forces 14 118 16 [1,6,0,4,14,13,11,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step180504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160002 : Forces 14 118 15 [1,6,0,4,14,13,11,9,8,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173398
  decide +kernel

theorem step160003 : Forces 14 118 15 [1,6,0,4,0,13,11,9,8,14,10,2,3] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step131437 : Forces 14 118 14 [1,6,0,4,0,13,11,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step160000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160001⟩, True.intro⟩, step160002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131438 : Forces 14 118 14 [1,6,0,4,0,0,11,9,8,13,10,2,3] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step84018 : Forces 14 118 13 [1,6,0,4,0,0,11,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step131434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131435⟩, True.intro⟩, step131436⟩, step131437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45486 : Forces 14 118 12 [1,6,0,4,0,0,11,9,8,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step84018
  decide +kernel

theorem step45487 : Forces 14 118 12 [1,6,0,4,0,0,0,9,8,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step24557 : Forces 14 118 11 [1,6,0,4,0,0,0,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step45482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45483⟩, True.intro⟩, step45484⟩, step45485⟩, step45486⟩, True.intro⟩, True.intro⟩, step45487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13092 : Forces 14 118 10 [1,6,0,4,0,0,0,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step24551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24552⟩, True.intro⟩, step24553⟩, step24554⟩, step24555⟩, True.intro⟩, True.intro⟩, step24556⟩, step24557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13093 : Forces 14 118 10 [1,6,0,4,0,0,0,0,8,9,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa9a2394834518828c2),(1,p 0x6cd5a8aa689e314824418820c2)] ?_
  decide +kernel

theorem step13094 : Forces 14 118 10 [1,6,0,4,0,0,0,0,8,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524aa699e39482c518828c2),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step6219 : Forces 14 118 9 [1,6,0,4,0,0,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step13087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13088⟩, True.intro⟩, step13089⟩, step13090⟩, step13091⟩, step13092⟩, True.intro⟩, step13093⟩, step13094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6220 : Forces 14 118 9 [1,6,0,4,0,0,0,0,0,8,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa9a2394834518828c2),(1,p 0x1b356a2aaa689e314824418820c2)] ?_
  decide +kernel

theorem step6221 : Forces 14 118 9 [1,6,0,4,0,0,0,0,0,0,8,2,3] [] Required := by
  refine priced 10002 [(357,p 0xdb2aa689e39482c518828c2),(357,p 0xdb2aa689e31482c418820c2),(357,p 0xdaaaa689e314824418820c2),(358,p 0xdaaaa689a314824418820c2),(1428,p 0x9a279a294a)] ?_
  decide +kernel

theorem step1382 : Forces 14 118 7 [1,0,6,4,0,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(28,p 0x36db6baa9a239481ca31a3082),(411,p 0x36db6baa9a2394818a3162882),(28,p 0x36db6aa699e394818a3162882),(369,p 0x36daeaa689e314818a3122082),(14,p 0x36daaaa689e314814a3122082),(184,p 0x36caaaa689a314814a3122082),(14,p 0x1b65555344d18a4122082),(170,p 0x1b6554d344d18a4122082),(198,p 0x1b5554d344b14a4122082),(85,p 0x6d55513cf14a5122082)] ?_
  decide +kernel

theorem step1383 : Forces 14 118 7 [1,0,0,4,6,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(108,p 0x36db6baa99062883106962882),(731,p 0x36db6baa99062873106962882),(107,p 0x36daa9a689062873105962882),(43,p 0x36ba69a278c628631058e1882),(22,p 0x1b5d34d13c631458e1882),(107,p 0x1b5534d13c631438e1882),(43,p 0x1ab59144d18c50a1082),(22,p 0x1ab59120e70a1082),(43,p 0x6ad621080a1082),(763,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
