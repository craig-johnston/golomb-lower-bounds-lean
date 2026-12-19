import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31828 : Forces 13 101 9 [1,3,0,5,0,7,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step31829 : Forces 13 101 9 [1,3,8,5,0,7,0,0,6,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step67513 : Forces 13 101 10 [1,3,0,5,8,7,0,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step67514 : Forces 13 101 10 [1,3,9,5,8,7,0,0,6,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step123469 : Forces 13 101 11 [1,3,0,5,8,7,9,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step123470 : Forces 13 101 11 [1,3,10,5,8,7,9,0,6,0,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step123471 : Forces 13 101 11 [1,3,0,5,8,7,9,10,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step123472 : Forces 13 101 11 [1,3,0,5,8,7,9,0,6,10,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step197142 : Forces 13 101 12 [1,3,0,5,8,7,9,0,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step197143 : Forces 13 101 12 [1,3,11,5,8,7,9,0,6,0,10,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step197144 : Forces 13 101 12 [1,3,0,5,8,7,9,11,6,0,10,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step197145 : Forces 13 101 12 [1,3,0,5,8,7,9,0,6,11,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step123473 : Forces 13 101 11 [1,3,0,5,8,7,9,0,6,0,10,2] [] Required := by
  refine splitGap ?_ step197142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197144⟩, True.intro⟩, step197145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67515 : Forces 13 101 10 [1,3,0,5,8,7,9,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step123469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123471⟩, True.intro⟩, step123472⟩, step123473⟩, True.intro⟩
  decide +kernel

theorem step67516 : Forces 13 101 10 [1,3,0,5,8,7,0,9,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step67517 : Forces 13 101 10 [1,3,0,5,8,7,0,0,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step123474 : Forces 13 101 11 [1,3,0,5,8,7,0,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step123475 : Forces 13 101 11 [1,3,10,5,8,7,0,0,6,0,9,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step286554 : Forces 13 101 13 [1,3,0,5,8,7,10,0,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286555 : Forces 13 101 13 [1,3,12,5,8,7,10,0,6,0,9,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step286556 : Forces 13 101 13 [1,3,0,5,8,7,10,12,6,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step413145 : Forces 13 101 15 [1,3,0,5,8,7,10,0,6,12,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413146 : Forces 13 101 15 [1,3,14,5,8,7,10,0,6,12,9,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step413147 : Forces 13 101 15 [1,3,0,5,8,7,10,14,6,12,9,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step367064 : Forces 13 101 14 [1,3,0,5,8,7,10,0,6,12,9,2] [] Required := by
  refine splitGap ?_ step413145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286557 : Forces 13 101 13 [1,3,0,5,8,7,10,0,6,12,9,2] [] Required := by
  refine advance 3 5 ?_ step367064
  decide +kernel

theorem step197146 : Forces 13 101 12 [1,3,0,5,8,7,10,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step286554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286556⟩, True.intro⟩, step286557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123476 : Forces 13 101 11 [1,3,0,5,8,7,10,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step197146
  decide +kernel

theorem step123477 : Forces 13 101 11 [1,3,0,5,8,7,0,10,6,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step286558 : Forces 13 101 13 [1,3,0,5,8,7,0,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step286559 : Forces 13 101 13 [1,3,12,5,8,7,0,0,6,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286560 : Forces 13 101 13 [1,3,0,5,8,7,12,0,6,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step413148 : Forces 13 101 15 [1,3,0,5,8,7,0,12,6,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413149 : Forces 13 101 15 [1,3,14,5,8,7,0,12,6,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step413150 : Forces 13 101 15 [1,3,0,5,8,7,14,12,6,10,9,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step367065 : Forces 13 101 14 [1,3,0,5,8,7,0,12,6,10,9,2] [] Required := by
  refine splitGap ?_ step413148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286561 : Forces 13 101 13 [1,3,0,5,8,7,0,12,6,10,9,2] [] Required := by
  refine advance 3 5 ?_ step367065
  decide +kernel

theorem step197147 : Forces 13 101 12 [1,3,0,5,8,7,0,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step286558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286560⟩, step286561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123478 : Forces 13 101 11 [1,3,0,5,8,7,0,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step197147
  decide +kernel

theorem step67518 : Forces 13 101 10 [1,3,0,5,8,7,0,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step123474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123476⟩, step123477⟩, True.intro⟩, step123478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31830 : Forces 13 101 9 [1,3,0,5,8,7,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step67513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67515⟩, step67516⟩, True.intro⟩, step67517⟩, step67518⟩, True.intro⟩
  decide +kernel

theorem step67519 : Forces 13 101 10 [1,3,0,5,0,7,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step67520 : Forces 13 101 10 [1,3,9,5,0,7,8,0,6,0,0,2] [] Required := by
  refine priced 5000 [(135,p 0x32c98a495250712830f1ca40c51852882942),(608,p 0x6593149264a0e21061e3148),(203,p 0x6552949264a0e21061a2948)] ?_
  decide +kernel

theorem step123479 : Forces 13 101 11 [1,3,0,5,9,7,8,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step123480 : Forces 13 101 11 [1,3,10,5,9,7,8,0,6,0,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step123481 : Forces 13 101 11 [1,3,0,5,9,7,8,10,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step123482 : Forces 13 101 11 [1,3,0,5,9,7,8,0,6,10,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step197148 : Forces 13 101 12 [1,3,0,5,9,7,8,0,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step197149 : Forces 13 101 12 [1,3,11,5,9,7,8,0,6,0,10,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step197150 : Forces 13 101 12 [1,3,0,5,9,7,8,11,6,0,10,2] [] Required := by
  refine priced 33 [(2,p 0xc98a48c520528e34618830c2),(1,p 0xc98a48c520528e2c518828c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step197151 : Forces 13 101 12 [1,3,0,5,9,7,8,0,6,11,10,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step123483 : Forces 13 101 11 [1,3,0,5,9,7,8,0,6,0,10,2] [] Required := by
  refine splitGap ?_ step197148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197150⟩, True.intro⟩, step197151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67521 : Forces 13 101 10 [1,3,0,5,9,7,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step123479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123481⟩, True.intro⟩, step123482⟩, step123483⟩, True.intro⟩
  decide +kernel

theorem step67522 : Forces 13 101 10 [1,3,0,5,0,7,8,9,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step67523 : Forces 13 101 10 [1,3,0,5,0,7,8,0,6,9,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step123484 : Forces 13 101 11 [1,3,0,5,0,7,8,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step123485 : Forces 13 101 11 [1,3,10,5,0,7,8,0,6,0,9,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step123486 : Forces 13 101 11 [1,3,0,5,10,7,8,0,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step286562 : Forces 13 101 13 [1,3,0,5,0,7,8,10,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286563 : Forces 13 101 13 [1,3,12,5,0,7,8,10,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step286564 : Forces 13 101 13 [1,3,0,5,12,7,8,10,6,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step286565 : Forces 13 101 13 [1,3,0,5,0,7,8,10,6,12,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step197152 : Forces 13 101 12 [1,3,0,5,0,7,8,10,6,0,9,2] [] Required := by
  refine splitGap ?_ step286562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286563⟩, True.intro⟩, step286564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123487 : Forces 13 101 11 [1,3,0,5,0,7,8,10,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step197152
  decide +kernel

theorem step286566 : Forces 13 101 13 [1,3,0,5,0,7,8,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286567 : Forces 13 101 13 [1,3,12,5,0,7,8,0,6,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286568 : Forces 13 101 13 [1,3,0,5,12,7,8,0,6,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step286569 : Forces 13 101 13 [1,3,0,5,0,7,8,12,6,10,9,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step197153 : Forces 13 101 12 [1,3,0,5,0,7,8,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step286566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286567⟩, True.intro⟩, step286568⟩, True.intro⟩, True.intro⟩, step286569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123488 : Forces 13 101 11 [1,3,0,5,0,7,8,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step197153
  decide +kernel

theorem step67524 : Forces 13 101 10 [1,3,0,5,0,7,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step123484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123485⟩, True.intro⟩, step123486⟩, True.intro⟩, True.intro⟩, step123487⟩, True.intro⟩, step123488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31831 : Forces 13 101 9 [1,3,0,5,0,7,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step67519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67520⟩, True.intro⟩, step67521⟩, True.intro⟩, True.intro⟩, step67522⟩, True.intro⟩, step67523⟩, step67524⟩, True.intro⟩
  decide +kernel

theorem step67525 : Forces 13 101 10 [1,3,0,5,0,7,0,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67526 : Forces 13 101 10 [1,3,9,5,0,7,0,8,6,0,0,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step67527 : Forces 13 101 10 [1,3,0,5,9,7,0,8,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step123489 : Forces 13 101 11 [1,3,0,5,0,7,9,8,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step123490 : Forces 13 101 11 [1,3,10,5,0,7,9,8,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step123491 : Forces 13 101 11 [1,3,0,5,10,7,9,8,6,0,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step123492 : Forces 13 101 11 [1,3,0,5,0,7,9,8,6,10,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step197154 : Forces 13 101 12 [1,3,0,5,0,7,9,8,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step197155 : Forces 13 101 12 [1,3,11,5,0,7,9,8,6,0,10,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step197156 : Forces 13 101 12 [1,3,0,5,11,7,9,8,6,0,10,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step197157 : Forces 13 101 12 [1,3,0,5,0,7,9,8,6,11,10,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step123493 : Forces 13 101 11 [1,3,0,5,0,7,9,8,6,0,10,2] [] Required := by
  refine splitGap ?_ step197154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197155⟩, True.intro⟩, step197156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67528 : Forces 13 101 10 [1,3,0,5,0,7,9,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step123489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123490⟩, True.intro⟩, step123491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123492⟩, step123493⟩, True.intro⟩
  decide +kernel

theorem step67529 : Forces 13 101 10 [1,3,0,5,0,7,0,8,6,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e61e39482c518828c2)] ?_
  decide +kernel

theorem step123494 : Forces 13 101 11 [1,3,0,5,0,7,0,8,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123495 : Forces 13 101 11 [1,3,10,5,0,7,0,8,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step286570 : Forces 13 101 13 [1,3,0,5,10,7,0,8,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286571 : Forces 13 101 13 [1,3,12,5,10,7,0,8,6,0,9,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step286572 : Forces 13 101 13 [1,3,0,5,10,7,12,8,6,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step367066 : Forces 13 101 14 [1,3,0,5,10,7,0,8,6,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step367067 : Forces 13 101 14 [1,3,13,5,10,7,0,8,6,12,9,2] [] Required := by
  refine collision 1 4 9 11 21 ?_
  decide +kernel

theorem step367068 : Forces 13 101 14 [1,3,0,5,10,7,13,8,6,12,9,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step286573 : Forces 13 101 13 [1,3,0,5,10,7,0,8,6,12,9,2] [] Required := by
  refine splitGap ?_ step367066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197158 : Forces 13 101 12 [1,3,0,5,10,7,0,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step286570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286572⟩, True.intro⟩, True.intro⟩, step286573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123496 : Forces 13 101 11 [1,3,0,5,10,7,0,8,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step197158
  decide +kernel

theorem step286574 : Forces 13 101 13 [1,3,0,5,0,7,10,8,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286575 : Forces 13 101 13 [1,3,12,5,0,7,10,8,6,0,9,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step286576 : Forces 13 101 13 [1,3,0,5,12,7,10,8,6,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step286577 : Forces 13 101 13 [1,3,0,5,0,7,10,8,6,12,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step197159 : Forces 13 101 12 [1,3,0,5,0,7,10,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step286574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286575⟩, True.intro⟩, step286576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123497 : Forces 13 101 11 [1,3,0,5,0,7,10,8,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step197159
  decide +kernel

theorem step286578 : Forces 13 101 13 [1,3,0,5,0,7,0,8,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286579 : Forces 13 101 13 [1,3,12,5,0,7,0,8,6,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286580 : Forces 13 101 13 [1,3,0,5,12,7,0,8,6,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step286581 : Forces 13 101 13 [1,3,0,5,0,7,12,8,6,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step197160 : Forces 13 101 12 [1,3,0,5,0,7,0,8,6,10,9,2] [] Required := by
  refine splitGap ?_ step286578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286579⟩, True.intro⟩, step286580⟩, True.intro⟩, step286581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123498 : Forces 13 101 11 [1,3,0,5,0,7,0,8,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step197160
  decide +kernel

theorem step67530 : Forces 13 101 10 [1,3,0,5,0,7,0,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step123494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123495⟩, True.intro⟩, step123496⟩, True.intro⟩, step123497⟩, True.intro⟩, True.intro⟩, step123498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31832 : Forces 13 101 9 [1,3,0,5,0,7,0,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step67525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67526⟩, True.intro⟩, step67527⟩, True.intro⟩, step67528⟩, True.intro⟩, True.intro⟩, step67529⟩, step67530⟩, True.intro⟩
  decide +kernel

theorem step67531 : Forces 13 101 10 [1,3,0,5,0,7,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67532 : Forces 13 101 10 [1,3,9,5,0,7,0,0,6,8,0,2] [] Required := by
  refine collision 2 4 8 10 14 ?_
  decide +kernel

theorem step67533 : Forces 13 101 10 [1,3,0,5,9,7,0,0,6,8,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step67534 : Forces 13 101 10 [1,3,0,5,0,7,9,0,6,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step67535 : Forces 13 101 10 [1,3,0,5,0,7,0,9,6,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e61e39482c518828c2)] ?_
  decide +kernel

theorem step123499 : Forces 13 101 11 [1,3,0,5,0,7,0,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123500 : Forces 13 101 11 [1,3,10,5,0,7,0,0,6,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step123501 : Forces 13 101 11 [1,3,0,5,10,7,0,0,6,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step123502 : Forces 13 101 11 [1,3,0,5,0,7,10,0,6,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step123503 : Forces 13 101 11 [1,3,0,5,0,7,0,10,6,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step67536 : Forces 13 101 10 [1,3,0,5,0,7,0,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step123499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123500⟩, True.intro⟩, step123501⟩, True.intro⟩, step123502⟩, step123503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31833 : Forces 13 101 9 [1,3,0,5,0,7,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step67531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67532⟩, True.intro⟩, step67533⟩, True.intro⟩, step67534⟩, step67535⟩, True.intro⟩, True.intro⟩, step67536⟩, True.intro⟩
  decide +kernel

theorem step67537 : Forces 13 101 10 [1,3,0,5,0,7,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67538 : Forces 13 101 10 [1,3,9,5,0,7,0,0,6,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step197161 : Forces 13 101 12 [1,3,0,5,9,7,0,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step197162 : Forces 13 101 12 [1,3,11,5,9,7,0,0,6,0,8,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step286582 : Forces 13 101 13 [1,3,0,5,9,7,11,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286583 : Forces 13 101 13 [1,3,12,5,9,7,11,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step286584 : Forces 13 101 13 [1,3,0,5,9,7,11,12,6,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step286585 : Forces 13 101 13 [1,3,0,5,9,7,11,0,6,12,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step197163 : Forces 13 101 12 [1,3,0,5,9,7,11,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step286582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286584⟩, True.intro⟩, step286585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286586 : Forces 13 101 13 [1,3,0,5,9,7,0,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286587 : Forces 13 101 13 [1,3,12,5,9,7,0,11,6,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step367069 : Forces 13 101 14 [1,3,0,5,9,7,12,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367070 : Forces 13 101 14 [1,3,13,5,9,7,12,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step367071 : Forces 13 101 14 [1,3,0,5,9,7,12,11,6,13,8,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step286588 : Forces 13 101 13 [1,3,0,5,9,7,12,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step367069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367072 : Forces 13 101 14 [1,3,0,5,9,7,0,11,6,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step367073 : Forces 13 101 14 [1,3,13,5,9,7,0,11,6,12,8,2] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step367074 : Forces 13 101 14 [1,3,0,5,9,7,13,11,6,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step286589 : Forces 13 101 13 [1,3,0,5,9,7,0,11,6,12,8,2] [] Required := by
  refine splitGap ?_ step367072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197164 : Forces 13 101 12 [1,3,0,5,9,7,0,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step286586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286588⟩, True.intro⟩, True.intro⟩, step286589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197165 : Forces 13 101 12 [1,3,0,5,9,7,0,0,6,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step123504 : Forces 13 101 11 [1,3,0,5,9,7,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step197161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197163⟩, step197164⟩, True.intro⟩, step197165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67539 : Forces 13 101 10 [1,3,0,5,9,7,0,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123504
  decide +kernel

theorem step197166 : Forces 13 101 12 [1,3,0,5,0,7,9,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step197167 : Forces 13 101 12 [1,3,11,5,0,7,9,0,6,0,8,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step197168 : Forces 13 101 12 [1,3,0,5,11,7,9,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step286590 : Forces 13 101 13 [1,3,0,5,0,7,9,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286591 : Forces 13 101 13 [1,3,12,5,0,7,9,11,6,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286592 : Forces 13 101 13 [1,3,0,5,12,7,9,11,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step286593 : Forces 13 101 13 [1,3,0,5,0,7,9,11,6,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step197169 : Forces 13 101 12 [1,3,0,5,0,7,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step286590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286591⟩, True.intro⟩, step286592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286594 : Forces 13 101 13 [1,3,0,5,0,7,9,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286595 : Forces 13 101 13 [1,3,12,5,0,7,9,0,6,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286596 : Forces 13 101 13 [1,3,0,5,12,7,9,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step286597 : Forces 13 101 13 [1,3,0,5,0,7,9,12,6,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step197170 : Forces 13 101 12 [1,3,0,5,0,7,9,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step286594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286595⟩, True.intro⟩, step286596⟩, True.intro⟩, True.intro⟩, step286597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123505 : Forces 13 101 11 [1,3,0,5,0,7,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step197166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197167⟩, True.intro⟩, step197168⟩, True.intro⟩, True.intro⟩, step197169⟩, True.intro⟩, step197170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67540 : Forces 13 101 10 [1,3,0,5,0,7,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123505
  decide +kernel

theorem step197171 : Forces 13 101 12 [1,3,0,5,0,7,0,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197172 : Forces 13 101 12 [1,3,11,5,0,7,0,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step286598 : Forces 13 101 13 [1,3,0,5,11,7,0,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286599 : Forces 13 101 13 [1,3,12,5,11,7,0,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step367075 : Forces 13 101 14 [1,3,0,5,11,7,12,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367076 : Forces 13 101 14 [1,3,13,5,11,7,12,9,6,0,8,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step367077 : Forces 13 101 14 [1,3,0,5,11,7,12,9,6,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step286600 : Forces 13 101 13 [1,3,0,5,11,7,12,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step367075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286601 : Forces 13 101 13 [1,3,0,5,11,7,0,9,6,12,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step197173 : Forces 13 101 12 [1,3,0,5,11,7,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step286598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286600⟩, True.intro⟩, True.intro⟩, step286601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286602 : Forces 13 101 13 [1,3,0,5,0,7,11,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286603 : Forces 13 101 13 [1,3,12,5,0,7,11,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step367078 : Forces 13 101 14 [1,3,0,5,12,7,11,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367079 : Forces 13 101 14 [1,3,13,5,12,7,11,9,6,0,8,2] [] Required := by
  refine collision 1 5 5 9 33 ?_
  decide +kernel

theorem step367080 : Forces 13 101 14 [1,3,0,5,12,7,11,9,6,13,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step286604 : Forces 13 101 13 [1,3,0,5,12,7,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step367078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286605 : Forces 13 101 13 [1,3,0,5,0,7,11,9,6,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step197174 : Forces 13 101 12 [1,3,0,5,0,7,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step286602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286603⟩, True.intro⟩, step286604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286606 : Forces 13 101 13 [1,3,0,5,0,7,0,9,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286607 : Forces 13 101 13 [1,3,12,5,0,7,0,9,6,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286608 : Forces 13 101 13 [1,3,0,5,12,7,0,9,6,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step286609 : Forces 13 101 13 [1,3,0,5,0,7,12,9,6,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step197175 : Forces 13 101 12 [1,3,0,5,0,7,0,9,6,11,8,2] [] Required := by
  refine splitGap ?_ step286606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286607⟩, True.intro⟩, step286608⟩, True.intro⟩, step286609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123506 : Forces 13 101 11 [1,3,0,5,0,7,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step197171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197172⟩, True.intro⟩, step197173⟩, True.intro⟩, step197174⟩, True.intro⟩, True.intro⟩, step197175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67541 : Forces 13 101 10 [1,3,0,5,0,7,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123506
  decide +kernel

theorem step197176 : Forces 13 101 12 [1,3,0,5,0,7,0,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197177 : Forces 13 101 12 [1,3,11,5,0,7,0,0,6,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step197178 : Forces 13 101 12 [1,3,0,5,11,7,0,0,6,9,8,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step286610 : Forces 13 101 13 [1,3,0,5,0,7,11,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286611 : Forces 13 101 13 [1,3,12,5,0,7,11,0,6,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286612 : Forces 13 101 13 [1,3,0,5,12,7,11,0,6,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step286613 : Forces 13 101 13 [1,3,0,5,0,7,11,12,6,9,8,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step197179 : Forces 13 101 12 [1,3,0,5,0,7,11,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step286610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286611⟩, True.intro⟩, step286612⟩, True.intro⟩, True.intro⟩, step286613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197180 : Forces 13 101 12 [1,3,0,5,0,7,0,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123507 : Forces 13 101 11 [1,3,0,5,0,7,0,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step197176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197177⟩, True.intro⟩, step197178⟩, True.intro⟩, step197179⟩, step197180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67542 : Forces 13 101 10 [1,3,0,5,0,7,0,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step123507
  decide +kernel

theorem step31834 : Forces 13 101 9 [1,3,0,5,0,7,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step67537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67538⟩, True.intro⟩, step67539⟩, True.intro⟩, step67540⟩, step67541⟩, True.intro⟩, step67542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14366 : Forces 13 101 8 [1,3,0,5,0,7,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step31828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31829⟩, True.intro⟩, step31830⟩, True.intro⟩, step31831⟩, step31832⟩, True.intro⟩, step31833⟩, step31834⟩, True.intro⟩
  decide +kernel

end Pure13L101
