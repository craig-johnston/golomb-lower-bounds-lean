import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36662 : Forces 13 101 9 [1,4,0,6,0,3,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step36663 : Forces 13 101 9 [1,4,8,6,0,3,0,0,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step36664 : Forces 13 101 9 [1,4,0,6,8,3,0,0,0,0,7,2] [] Required := by
  refine priced 9998 [(833,p 0x32cb2992730839441c834618830c2),(834,p 0xba689e39cc),(833,p 0x2a4a52)] ?_
  decide +kernel

theorem step137677 : Forces 13 101 11 [1,4,0,6,0,3,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step137678 : Forces 13 101 11 [1,4,10,6,0,3,8,0,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x6594c941c420c3c72902946),(1,p 0x32ca64a0e21061e3148),(2,p 0x32aa6420e21061a3148),(2,p 0x264210)] ?_
  decide +kernel

theorem step137679 : Forces 13 101 11 [1,4,0,6,10,3,8,0,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19659250712830841442083c618830c2),(1,p 0x6594c841c420c2c418820c2),(5,p 0xaa64210)] ?_
  decide +kernel

theorem step306996 : Forces 13 101 13 [1,4,0,6,0,3,8,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step306997 : Forces 13 101 13 [1,4,12,6,0,3,8,10,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step306998 : Forces 13 101 13 [1,4,0,6,12,3,8,10,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step379527 : Forces 13 101 14 [1,4,0,6,0,3,8,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step379528 : Forces 13 101 14 [1,4,13,6,0,3,8,10,12,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step379529 : Forces 13 101 14 [1,4,0,6,13,3,8,10,12,0,7,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step379530 : Forces 13 101 14 [1,4,0,6,0,3,8,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step306999 : Forces 13 101 13 [1,4,0,6,0,3,8,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step379527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379528⟩, True.intro⟩, step379529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307000 : Forces 13 101 13 [1,4,0,6,0,3,8,10,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step214436 : Forces 13 101 12 [1,4,0,6,0,3,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step306996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306997⟩, True.intro⟩, step306998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306999⟩, step307000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137680 : Forces 13 101 11 [1,4,0,6,0,3,8,10,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step214436
  decide +kernel

theorem step307001 : Forces 13 101 13 [1,4,0,6,0,3,8,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step379531 : Forces 13 101 14 [1,4,12,6,0,3,8,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step379532 : Forces 13 101 14 [1,4,12,6,13,3,8,0,10,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step379533 : Forces 13 101 14 [1,4,12,6,0,3,8,13,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step379534 : Forces 13 101 14 [1,4,12,6,0,3,8,0,10,13,7,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step307002 : Forces 13 101 13 [1,4,12,6,0,3,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step379531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379532⟩, True.intro⟩, True.intro⟩, step379533⟩, True.intro⟩, step379534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379535 : Forces 13 101 14 [1,4,0,6,12,3,8,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379536 : Forces 13 101 14 [1,4,13,6,12,3,8,0,10,0,7,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step379537 : Forces 13 101 14 [1,4,0,6,12,3,8,13,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step379538 : Forces 13 101 14 [1,4,0,6,12,3,8,0,10,13,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step307003 : Forces 13 101 13 [1,4,0,6,12,3,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step379535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379537⟩, True.intro⟩, step379538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379539 : Forces 13 101 14 [1,4,0,6,0,3,8,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step379540 : Forces 13 101 14 [1,4,13,6,0,3,8,12,10,0,7,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step379541 : Forces 13 101 14 [1,4,0,6,13,3,8,12,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step379542 : Forces 13 101 14 [1,4,0,6,0,3,8,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step307004 : Forces 13 101 13 [1,4,0,6,0,3,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step379539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379540⟩, True.intro⟩, step379541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379543 : Forces 13 101 14 [1,4,0,6,0,3,8,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379544 : Forces 13 101 14 [1,4,13,6,0,3,8,0,10,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step379545 : Forces 13 101 14 [1,4,0,6,13,3,8,0,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step379546 : Forces 13 101 14 [1,4,0,6,0,3,8,13,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step307005 : Forces 13 101 13 [1,4,0,6,0,3,8,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step379543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379544⟩, True.intro⟩, step379545⟩, True.intro⟩, True.intro⟩, step379546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214437 : Forces 13 101 12 [1,4,0,6,0,3,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step307001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307002⟩, True.intro⟩, step307003⟩, True.intro⟩, True.intro⟩, step307004⟩, True.intro⟩, step307005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137681 : Forces 13 101 11 [1,4,0,6,0,3,8,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step214437
  decide +kernel

theorem step307006 : Forces 13 101 13 [1,4,0,6,0,3,8,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step307007 : Forces 13 101 13 [1,4,12,6,0,3,8,0,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step379547 : Forces 13 101 14 [1,4,0,6,12,3,8,0,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step379548 : Forces 13 101 14 [1,4,13,6,12,3,8,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step379549 : Forces 13 101 14 [1,4,0,6,12,3,8,13,0,10,7,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step379550 : Forces 13 101 14 [1,4,0,6,12,3,8,0,13,10,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step307008 : Forces 13 101 13 [1,4,0,6,12,3,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step379547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379549⟩, step379550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379551 : Forces 13 101 14 [1,4,0,6,0,3,8,12,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step379552 : Forces 13 101 14 [1,4,13,6,0,3,8,12,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step379553 : Forces 13 101 14 [1,4,0,6,13,3,8,12,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step379554 : Forces 13 101 14 [1,4,0,6,0,3,8,12,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step307009 : Forces 13 101 13 [1,4,0,6,0,3,8,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step379551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379552⟩, True.intro⟩, step379553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379555 : Forces 13 101 14 [1,4,0,6,0,3,8,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379556 : Forces 13 101 14 [1,4,13,6,0,3,8,0,12,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step379557 : Forces 13 101 14 [1,4,0,6,13,3,8,0,12,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step419709 : Forces 13 101 15 [1,4,0,6,0,3,8,13,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step419710 : Forces 13 101 15 [1,4,14,6,0,3,8,13,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419711 : Forces 13 101 15 [1,4,0,6,14,3,8,13,12,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step379558 : Forces 13 101 14 [1,4,0,6,0,3,8,13,12,10,7,2] [] Required := by
  refine splitGap ?_ step419709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419710⟩, True.intro⟩, step419711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307010 : Forces 13 101 13 [1,4,0,6,0,3,8,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step379555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379556⟩, True.intro⟩, step379557⟩, True.intro⟩, True.intro⟩, step379558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214438 : Forces 13 101 12 [1,4,0,6,0,3,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step307006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307007⟩, True.intro⟩, step307008⟩, True.intro⟩, True.intro⟩, step307009⟩, step307010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137682 : Forces 13 101 11 [1,4,0,6,0,3,8,0,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step214438
  decide +kernel

theorem step77465 : Forces 13 101 10 [1,4,0,6,0,3,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step137677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137678⟩, True.intro⟩, step137679⟩, True.intro⟩, True.intro⟩, step137680⟩, step137681⟩, step137682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36665 : Forces 13 101 9 [1,4,0,6,0,3,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77465
  decide +kernel

theorem step137683 : Forces 13 101 11 [1,4,0,6,0,3,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137684 : Forces 13 101 11 [1,4,10,6,0,3,0,8,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step214439 : Forces 13 101 12 [1,4,0,6,10,3,0,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step214440 : Forces 13 101 12 [1,4,11,6,10,3,0,8,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step214441 : Forces 13 101 12 [1,4,0,6,10,3,11,8,0,0,7,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step214442 : Forces 13 101 12 [1,4,0,6,10,3,0,8,11,0,7,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step307011 : Forces 13 101 13 [1,4,0,6,10,3,0,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307012 : Forces 13 101 13 [1,4,12,6,10,3,0,8,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step307013 : Forces 13 101 13 [1,4,0,6,10,3,12,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step307014 : Forces 13 101 13 [1,4,0,6,10,3,0,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step214443 : Forces 13 101 12 [1,4,0,6,10,3,0,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step307011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307013⟩, True.intro⟩, step307014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137685 : Forces 13 101 11 [1,4,0,6,10,3,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step214439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214441⟩, True.intro⟩, step214442⟩, step214443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214444 : Forces 13 101 12 [1,4,0,6,0,3,10,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step214445 : Forces 13 101 12 [1,4,11,6,0,3,10,8,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step307015 : Forces 13 101 13 [1,4,0,6,11,3,10,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step307016 : Forces 13 101 13 [1,4,12,6,11,3,10,8,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step307017 : Forces 13 101 13 [1,4,0,6,11,3,10,8,12,0,7,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step307018 : Forces 13 101 13 [1,4,0,6,11,3,10,8,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step214446 : Forces 13 101 12 [1,4,0,6,11,3,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step307015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307017⟩, step307018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307019 : Forces 13 101 13 [1,4,0,6,0,3,10,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307020 : Forces 13 101 13 [1,4,12,6,0,3,10,8,11,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step307021 : Forces 13 101 13 [1,4,0,6,12,3,10,8,11,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step307022 : Forces 13 101 13 [1,4,0,6,0,3,10,8,11,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step214447 : Forces 13 101 12 [1,4,0,6,0,3,10,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step307019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307020⟩, True.intro⟩, step307021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214448 : Forces 13 101 12 [1,4,0,6,0,3,10,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step137686 : Forces 13 101 11 [1,4,0,6,0,3,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step214444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214445⟩, True.intro⟩, step214446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214447⟩, step214448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214449 : Forces 13 101 12 [1,4,0,6,0,3,0,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214450 : Forces 13 101 12 [1,4,11,6,0,3,0,8,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step307023 : Forces 13 101 13 [1,4,0,6,11,3,0,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307024 : Forces 13 101 13 [1,4,12,6,11,3,0,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step307025 : Forces 13 101 13 [1,4,0,6,11,3,12,8,10,0,7,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step379559 : Forces 13 101 14 [1,4,0,6,11,3,0,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step379560 : Forces 13 101 14 [1,4,13,6,11,3,0,8,10,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step379561 : Forces 13 101 14 [1,4,0,6,11,3,13,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step307026 : Forces 13 101 13 [1,4,0,6,11,3,0,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step379559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214451 : Forces 13 101 12 [1,4,0,6,11,3,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step307023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307025⟩, True.intro⟩, True.intro⟩, step307026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307027 : Forces 13 101 13 [1,4,0,6,0,3,11,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307028 : Forces 13 101 13 [1,4,12,6,0,3,11,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step307029 : Forces 13 101 13 [1,4,0,6,12,3,11,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step307030 : Forces 13 101 13 [1,4,0,6,0,3,11,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step214452 : Forces 13 101 12 [1,4,0,6,0,3,11,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step307027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307028⟩, True.intro⟩, step307029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214453 : Forces 13 101 12 [1,4,0,6,0,3,0,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step137687 : Forces 13 101 11 [1,4,0,6,0,3,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step214449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214450⟩, True.intro⟩, step214451⟩, True.intro⟩, step214452⟩, True.intro⟩, True.intro⟩, step214453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214454 : Forces 13 101 12 [1,4,0,6,0,3,0,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214455 : Forces 13 101 12 [1,4,11,6,0,3,0,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step214456 : Forces 13 101 12 [1,4,0,6,11,3,0,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step214457 : Forces 13 101 12 [1,4,0,6,0,3,11,8,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step214458 : Forces 13 101 12 [1,4,0,6,0,3,0,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step137688 : Forces 13 101 11 [1,4,0,6,0,3,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step214454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214455⟩, True.intro⟩, step214456⟩, True.intro⟩, step214457⟩, True.intro⟩, step214458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77466 : Forces 13 101 10 [1,4,0,6,0,3,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step137683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137684⟩, True.intro⟩, step137685⟩, True.intro⟩, step137686⟩, True.intro⟩, step137687⟩, step137688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36666 : Forces 13 101 9 [1,4,0,6,0,3,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77466
  decide +kernel

theorem step137689 : Forces 13 101 11 [1,4,0,6,0,3,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137690 : Forces 13 101 11 [1,4,10,6,0,3,0,0,8,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step214459 : Forces 13 101 12 [1,4,0,6,10,3,0,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step214460 : Forces 13 101 12 [1,4,11,6,10,3,0,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step307031 : Forces 13 101 13 [1,4,0,6,10,3,11,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step307032 : Forces 13 101 13 [1,4,12,6,10,3,11,0,8,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step307033 : Forces 13 101 13 [1,4,0,6,10,3,11,12,8,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c528c34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step307034 : Forces 13 101 13 [1,4,0,6,10,3,11,0,8,12,7,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step214461 : Forces 13 101 12 [1,4,0,6,10,3,11,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step307031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307033⟩, True.intro⟩, step307034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214462 : Forces 13 101 12 [1,4,0,6,10,3,0,11,8,0,7,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step214463 : Forces 13 101 12 [1,4,0,6,10,3,0,0,8,11,7,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step137691 : Forces 13 101 11 [1,4,0,6,10,3,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step214459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214461⟩, step214462⟩, True.intro⟩, step214463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214464 : Forces 13 101 12 [1,4,0,6,0,3,10,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step307035 : Forces 13 101 13 [1,4,11,6,0,3,10,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step307036 : Forces 13 101 13 [1,4,11,6,12,3,10,0,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step307037 : Forces 13 101 13 [1,4,11,6,0,3,10,12,8,0,7,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step307038 : Forces 13 101 13 [1,4,11,6,0,3,10,0,8,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step214465 : Forces 13 101 12 [1,4,11,6,0,3,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step307035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307036⟩, True.intro⟩, True.intro⟩, step307037⟩, True.intro⟩, step307038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307039 : Forces 13 101 13 [1,4,0,6,11,3,10,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step307040 : Forces 13 101 13 [1,4,12,6,11,3,10,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step307041 : Forces 13 101 13 [1,4,0,6,11,3,10,12,8,0,7,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step307042 : Forces 13 101 13 [1,4,0,6,11,3,10,0,8,12,7,2] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step214466 : Forces 13 101 12 [1,4,0,6,11,3,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step307039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307041⟩, True.intro⟩, step307042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307043 : Forces 13 101 13 [1,4,0,6,0,3,10,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step419712 : Forces 13 101 15 [1,4,12,6,0,3,10,11,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step419713 : Forces 13 101 15 [1,4,12,6,14,3,10,11,8,0,7,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step419714 : Forces 13 101 15 [1,4,12,6,0,3,10,11,8,14,7,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step379562 : Forces 13 101 14 [1,4,12,6,0,3,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step419712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307044 : Forces 13 101 13 [1,4,12,6,0,3,10,11,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step379562
  decide +kernel

theorem step307045 : Forces 13 101 13 [1,4,0,6,12,3,10,11,8,0,7,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step307046 : Forces 13 101 13 [1,4,0,6,0,3,10,11,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step214467 : Forces 13 101 12 [1,4,0,6,0,3,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step307043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307044⟩, True.intro⟩, step307045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307047 : Forces 13 101 13 [1,4,0,6,0,3,10,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step307048 : Forces 13 101 13 [1,4,12,6,0,3,10,0,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step307049 : Forces 13 101 13 [1,4,0,6,12,3,10,0,8,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step307050 : Forces 13 101 13 [1,4,0,6,0,3,10,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step214468 : Forces 13 101 12 [1,4,0,6,0,3,10,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step307047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307048⟩, True.intro⟩, step307049⟩, True.intro⟩, True.intro⟩, step307050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137692 : Forces 13 101 11 [1,4,0,6,0,3,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step214464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214465⟩, True.intro⟩, step214466⟩, True.intro⟩, True.intro⟩, step214467⟩, True.intro⟩, step214468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214469 : Forces 13 101 12 [1,4,0,6,0,3,0,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307051 : Forces 13 101 13 [1,4,11,6,0,3,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307052 : Forces 13 101 13 [1,4,11,6,12,3,0,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step307053 : Forces 13 101 13 [1,4,11,6,0,3,12,10,8,0,7,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step307054 : Forces 13 101 13 [1,4,11,6,0,3,0,10,8,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step214470 : Forces 13 101 12 [1,4,11,6,0,3,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step307051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307052⟩, True.intro⟩, step307053⟩, True.intro⟩, True.intro⟩, step307054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307055 : Forces 13 101 13 [1,4,0,6,11,3,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307056 : Forces 13 101 13 [1,4,12,6,11,3,0,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step307057 : Forces 13 101 13 [1,4,0,6,11,3,12,10,8,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step307058 : Forces 13 101 13 [1,4,0,6,11,3,0,10,8,12,7,2] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step214471 : Forces 13 101 12 [1,4,0,6,11,3,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step307055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307057⟩, True.intro⟩, True.intro⟩, step307058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307059 : Forces 13 101 13 [1,4,0,6,0,3,11,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307060 : Forces 13 101 13 [1,4,12,6,0,3,11,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step307061 : Forces 13 101 13 [1,4,0,6,12,3,11,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step307062 : Forces 13 101 13 [1,4,0,6,0,3,11,10,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step214472 : Forces 13 101 12 [1,4,0,6,0,3,11,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step307059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307060⟩, True.intro⟩, step307061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214473 : Forces 13 101 12 [1,4,0,6,0,3,0,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step137693 : Forces 13 101 11 [1,4,0,6,0,3,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step214469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214470⟩, True.intro⟩, step214471⟩, True.intro⟩, step214472⟩, True.intro⟩, True.intro⟩, step214473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214474 : Forces 13 101 12 [1,4,0,6,0,3,0,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214475 : Forces 13 101 12 [1,4,11,6,0,3,0,0,8,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step214476 : Forces 13 101 12 [1,4,0,6,11,3,0,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step307063 : Forces 13 101 13 [1,4,0,6,0,3,11,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step307064 : Forces 13 101 13 [1,4,12,6,0,3,11,0,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step307065 : Forces 13 101 13 [1,4,0,6,12,3,11,0,8,10,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step379563 : Forces 13 101 14 [1,4,0,6,0,3,11,12,8,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step379564 : Forces 13 101 14 [1,4,13,6,0,3,11,12,8,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step379565 : Forces 13 101 14 [1,4,0,6,13,3,11,12,8,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step307066 : Forces 13 101 13 [1,4,0,6,0,3,11,12,8,10,7,2] [] Required := by
  refine splitGap ?_ step379563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379564⟩, True.intro⟩, step379565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214477 : Forces 13 101 12 [1,4,0,6,0,3,11,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step307063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307064⟩, True.intro⟩, step307065⟩, True.intro⟩, True.intro⟩, step307066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214478 : Forces 13 101 12 [1,4,0,6,0,3,0,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step137694 : Forces 13 101 11 [1,4,0,6,0,3,0,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step214474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214475⟩, True.intro⟩, step214476⟩, True.intro⟩, step214477⟩, step214478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77467 : Forces 13 101 10 [1,4,0,6,0,3,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step137689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137690⟩, True.intro⟩, step137691⟩, True.intro⟩, step137692⟩, step137693⟩, True.intro⟩, step137694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36667 : Forces 13 101 9 [1,4,0,6,0,3,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77467
  decide +kernel

theorem step137695 : Forces 13 101 11 [1,4,0,6,0,3,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137696 : Forces 13 101 11 [1,4,10,6,0,3,0,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step214479 : Forces 13 101 12 [1,4,0,6,10,3,0,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step214480 : Forces 13 101 12 [1,4,11,6,10,3,0,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step214481 : Forces 13 101 12 [1,4,0,6,10,3,11,0,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step307067 : Forces 13 101 13 [1,4,0,6,10,3,0,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307068 : Forces 13 101 13 [1,4,12,6,10,3,0,11,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307069 : Forces 13 101 13 [1,4,0,6,10,3,12,11,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step419715 : Forces 13 101 15 [1,4,0,6,10,3,0,11,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419716 : Forces 13 101 15 [1,4,14,6,10,3,0,11,12,8,7,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step419717 : Forces 13 101 15 [1,4,0,6,10,3,14,11,12,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step379566 : Forces 13 101 14 [1,4,0,6,10,3,0,11,12,8,7,2] [] Required := by
  refine splitGap ?_ step419715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307070 : Forces 13 101 13 [1,4,0,6,10,3,0,11,12,8,7,2] [] Required := by
  refine advance 4 6 ?_ step379566
  decide +kernel

theorem step214482 : Forces 13 101 12 [1,4,0,6,10,3,0,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step307067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307069⟩, True.intro⟩, step307070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214483 : Forces 13 101 12 [1,4,0,6,10,3,0,0,11,8,7,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step137697 : Forces 13 101 11 [1,4,0,6,10,3,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step214479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214481⟩, step214482⟩, step214483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214484 : Forces 13 101 12 [1,4,0,6,0,3,10,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step214485 : Forces 13 101 12 [1,4,11,6,0,3,10,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step214486 : Forces 13 101 12 [1,4,0,6,11,3,10,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step307071 : Forces 13 101 13 [1,4,0,6,0,3,10,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307072 : Forces 13 101 13 [1,4,12,6,0,3,10,11,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307073 : Forces 13 101 13 [1,4,0,6,12,3,10,11,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step419718 : Forces 13 101 15 [1,4,0,6,0,3,10,11,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step419719 : Forces 13 101 15 [1,4,14,6,0,3,10,11,12,8,7,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step419720 : Forces 13 101 15 [1,4,0,6,14,3,10,11,12,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step379567 : Forces 13 101 14 [1,4,0,6,0,3,10,11,12,8,7,2] [] Required := by
  refine splitGap ?_ step419718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419719⟩, True.intro⟩, step419720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307074 : Forces 13 101 13 [1,4,0,6,0,3,10,11,12,8,7,2] [] Required := by
  refine advance 5 7 ?_ step379567
  decide +kernel

theorem step214487 : Forces 13 101 12 [1,4,0,6,0,3,10,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step307071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307072⟩, True.intro⟩, step307073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307075 : Forces 13 101 13 [1,4,0,6,0,3,10,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step307076 : Forces 13 101 13 [1,4,12,6,0,3,10,0,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307077 : Forces 13 101 13 [1,4,0,6,12,3,10,0,11,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step419721 : Forces 13 101 15 [1,4,0,6,0,3,10,12,11,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step419722 : Forces 13 101 15 [1,4,14,6,0,3,10,12,11,8,7,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step419723 : Forces 13 101 15 [1,4,0,6,14,3,10,12,11,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step379568 : Forces 13 101 14 [1,4,0,6,0,3,10,12,11,8,7,2] [] Required := by
  refine splitGap ?_ step419721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419722⟩, True.intro⟩, step419723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307078 : Forces 13 101 13 [1,4,0,6,0,3,10,12,11,8,7,2] [] Required := by
  refine advance 5 7 ?_ step379568
  decide +kernel

theorem step214488 : Forces 13 101 12 [1,4,0,6,0,3,10,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step307075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307076⟩, True.intro⟩, step307077⟩, True.intro⟩, True.intro⟩, step307078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137698 : Forces 13 101 11 [1,4,0,6,0,3,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step214484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214485⟩, True.intro⟩, step214486⟩, True.intro⟩, True.intro⟩, step214487⟩, step214488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214489 : Forces 13 101 12 [1,4,0,6,0,3,0,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214490 : Forces 13 101 12 [1,4,11,6,0,3,0,10,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step214491 : Forces 13 101 12 [1,4,0,6,11,3,0,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step307079 : Forces 13 101 13 [1,4,0,6,0,3,11,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307080 : Forces 13 101 13 [1,4,12,6,0,3,11,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307081 : Forces 13 101 13 [1,4,0,6,12,3,11,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step379569 : Forces 13 101 14 [1,4,0,6,0,3,11,10,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step379570 : Forces 13 101 14 [1,4,13,6,0,3,11,10,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step379571 : Forces 13 101 14 [1,4,0,6,13,3,11,10,12,8,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step307082 : Forces 13 101 13 [1,4,0,6,0,3,11,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step379569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379570⟩, True.intro⟩, step379571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214492 : Forces 13 101 12 [1,4,0,6,0,3,11,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step307079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307080⟩, True.intro⟩, step307081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307083 : Forces 13 101 13 [1,4,0,6,0,3,0,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307084 : Forces 13 101 13 [1,4,12,6,0,3,0,10,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307085 : Forces 13 101 13 [1,4,0,6,12,3,0,10,11,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307086 : Forces 13 101 13 [1,4,0,6,0,3,12,10,11,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step214493 : Forces 13 101 12 [1,4,0,6,0,3,0,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step307083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307084⟩, True.intro⟩, step307085⟩, True.intro⟩, step307086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137699 : Forces 13 101 11 [1,4,0,6,0,3,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step214489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214490⟩, True.intro⟩, step214491⟩, True.intro⟩, step214492⟩, True.intro⟩, step214493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214494 : Forces 13 101 12 [1,4,0,6,0,3,0,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214495 : Forces 13 101 12 [1,4,11,6,0,3,0,0,10,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step214496 : Forces 13 101 12 [1,4,0,6,11,3,0,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step307087 : Forces 13 101 13 [1,4,0,6,0,3,11,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step307088 : Forces 13 101 13 [1,4,12,6,0,3,11,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307089 : Forces 13 101 13 [1,4,0,6,12,3,11,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step379572 : Forces 13 101 14 [1,4,0,6,0,3,11,12,10,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step379573 : Forces 13 101 14 [1,4,13,6,0,3,11,12,10,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step379574 : Forces 13 101 14 [1,4,0,6,13,3,11,12,10,8,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step307090 : Forces 13 101 13 [1,4,0,6,0,3,11,12,10,8,7,2] [] Required := by
  refine splitGap ?_ step379572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379573⟩, True.intro⟩, step379574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214497 : Forces 13 101 12 [1,4,0,6,0,3,11,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step307087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307088⟩, True.intro⟩, step307089⟩, True.intro⟩, True.intro⟩, step307090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307091 : Forces 13 101 13 [1,4,0,6,0,3,0,11,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307092 : Forces 13 101 13 [1,4,12,6,0,3,0,11,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307093 : Forces 13 101 13 [1,4,0,6,12,3,0,11,10,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307094 : Forces 13 101 13 [1,4,0,6,0,3,12,11,10,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step214498 : Forces 13 101 12 [1,4,0,6,0,3,0,11,10,8,7,2] [] Required := by
  refine splitGap ?_ step307091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307092⟩, True.intro⟩, step307093⟩, True.intro⟩, step307094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137700 : Forces 13 101 11 [1,4,0,6,0,3,0,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step214494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214495⟩, True.intro⟩, step214496⟩, True.intro⟩, step214497⟩, step214498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77468 : Forces 13 101 10 [1,4,0,6,0,3,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step137695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137696⟩, True.intro⟩, step137697⟩, True.intro⟩, step137698⟩, step137699⟩, step137700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36668 : Forces 13 101 9 [1,4,0,6,0,3,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step77468
  decide +kernel

theorem step16427 : Forces 13 101 8 [1,4,0,6,0,3,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step36662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36663⟩, True.intro⟩, step36664⟩, True.intro⟩, step36665⟩, step36666⟩, step36667⟩, step36668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16428 : Forces 13 101 8 [1,4,0,0,6,3,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step16429 : Forces 13 101 8 [1,4,7,0,6,3,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(294,p 0xcb2cb2a92730939478e41862083102),(147,p 0xcb2caa992730939478e41862083102),(294,p 0xcb2caa992730939478c41862083102),(638,p 0x6554d13c739839ca),(1862,p 0x32aa64210)] ?_
  decide +kernel

theorem step16430 : Forces 13 101 8 [1,4,0,7,6,3,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2cb2a92730839441c834618830c2),(454,p 0xcb2caa990730739439c834518828c2),(1818,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step16431 : Forces 13 101 8 [1,4,0,0,6,3,7,0,0,0,0,2] [] Required := by
  refine priced 10005 [(128,p 0xcb2cb2620e31061482913c718838c2),(257,p 0xcb2cb25a0e29061482913c718838c2),(769,p 0x659553210710830d24318818c2),(384,p 0xcaa99084091c318818c2),(1154,p 0xcaa4a52)] ?_
  decide +kernel

end Pure13L101
