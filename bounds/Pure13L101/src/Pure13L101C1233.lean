import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37127 : Forces 13 101 9 [1,5,0,0,0,3,0,4,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step78330 : Forces 13 101 10 [1,5,8,0,0,3,0,4,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step78331 : Forces 13 101 10 [1,5,8,9,0,3,0,4,0,7,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step138644 : Forces 13 101 11 [1,5,8,0,9,3,0,4,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step138645 : Forces 13 101 11 [1,5,8,10,9,3,0,4,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step138646 : Forces 13 101 11 [1,5,8,0,9,3,10,4,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step138647 : Forces 13 101 11 [1,5,8,0,9,3,0,4,10,7,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step138648 : Forces 13 101 11 [1,5,8,0,9,3,0,4,0,7,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step78332 : Forces 13 101 10 [1,5,8,0,9,3,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step138644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138645⟩, True.intro⟩, True.intro⟩, step138646⟩, True.intro⟩, step138647⟩, True.intro⟩, step138648⟩, True.intro⟩
  decide +kernel

theorem step78333 : Forces 13 101 10 [1,5,8,0,0,3,9,4,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step78334 : Forces 13 101 10 [1,5,8,0,0,3,0,4,9,7,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step138649 : Forces 13 101 11 [1,5,8,0,0,3,0,4,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step138650 : Forces 13 101 11 [1,5,8,10,0,3,0,4,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step138651 : Forces 13 101 11 [1,5,8,0,10,3,0,4,0,7,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step138652 : Forces 13 101 11 [1,5,8,0,0,3,10,4,0,7,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step138653 : Forces 13 101 11 [1,5,8,0,0,3,0,4,10,7,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step78335 : Forces 13 101 10 [1,5,8,0,0,3,0,4,0,7,9,2] [] Required := by
  refine splitGap ?_ step138649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138650⟩, step138651⟩, True.intro⟩, step138652⟩, True.intro⟩, step138653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37128 : Forces 13 101 9 [1,5,8,0,0,3,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step78330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78331⟩, step78332⟩, True.intro⟩, step78333⟩, True.intro⟩, step78334⟩, True.intro⟩, step78335⟩, True.intro⟩
  decide +kernel

theorem step78336 : Forces 13 101 10 [1,5,0,8,0,3,0,4,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78337 : Forces 13 101 10 [1,5,9,8,0,3,0,4,0,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78338 : Forces 13 101 10 [1,5,0,8,9,3,0,4,0,7,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step138654 : Forces 13 101 11 [1,5,0,8,0,3,9,4,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138655 : Forces 13 101 11 [1,5,10,8,0,3,9,4,0,7,0,2] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step138656 : Forces 13 101 11 [1,5,0,8,10,3,9,4,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step138657 : Forces 13 101 11 [1,5,0,8,0,3,9,4,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step138658 : Forces 13 101 11 [1,5,0,8,0,3,9,4,0,7,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step78339 : Forces 13 101 10 [1,5,0,8,0,3,9,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step138654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138655⟩, True.intro⟩, step138656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138657⟩, True.intro⟩, step138658⟩, True.intro⟩
  decide +kernel

theorem step78340 : Forces 13 101 10 [1,5,0,8,0,3,0,4,9,7,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138659 : Forces 13 101 11 [1,5,0,8,0,3,0,4,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138660 : Forces 13 101 11 [1,5,10,8,0,3,0,4,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step138661 : Forces 13 101 11 [1,5,0,8,10,3,0,4,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step308610 : Forces 13 101 13 [1,5,0,8,0,3,10,4,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308611 : Forces 13 101 13 [1,5,12,8,0,3,10,4,0,7,9,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step308612 : Forces 13 101 13 [1,5,0,8,12,3,10,4,0,7,9,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step308613 : Forces 13 101 13 [1,5,0,8,0,3,10,4,12,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step215762 : Forces 13 101 12 [1,5,0,8,0,3,10,4,0,7,9,2] [] Required := by
  refine splitGap ?_ step308610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308611⟩, True.intro⟩, step308612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138662 : Forces 13 101 11 [1,5,0,8,0,3,10,4,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step215762
  decide +kernel

theorem step138663 : Forces 13 101 11 [1,5,0,8,0,3,0,4,10,7,9,2] [] Required := by
  refine priced 10004 [(385,p 0x1528e622414834618830c2),(769,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step78341 : Forces 13 101 10 [1,5,0,8,0,3,0,4,0,7,9,2] [] Required := by
  refine splitGap ?_ step138659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138660⟩, True.intro⟩, step138661⟩, True.intro⟩, step138662⟩, True.intro⟩, step138663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37129 : Forces 13 101 9 [1,5,0,8,0,3,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step78336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78337⟩, True.intro⟩, step78338⟩, True.intro⟩, step78339⟩, True.intro⟩, step78340⟩, True.intro⟩, step78341⟩, True.intro⟩
  decide +kernel

theorem step78342 : Forces 13 101 10 [1,5,0,0,8,3,0,4,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step138664 : Forces 13 101 11 [1,5,9,0,8,3,0,4,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step138665 : Forces 13 101 11 [1,5,9,10,8,3,0,4,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step138666 : Forces 13 101 11 [1,5,9,0,8,3,10,4,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step138667 : Forces 13 101 11 [1,5,9,0,8,3,0,4,10,7,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step380723 : Forces 13 101 14 [1,5,9,0,8,3,0,4,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step380724 : Forces 13 101 14 [1,5,9,13,8,3,0,4,0,7,10,2] [] Required := by
  refine priced 10000 [(411,p 0x32625054939841ca),(222,p 0x3262504c939841ca),(126,p 0x325a504c839841ca),(159,p 0x2e52504c839841ca),(601,p 0x1325282241cc),(32,p 0x4c94a041ce),(31,p 0x94a441ce)] ?_
  decide +kernel

theorem step380725 : Forces 13 101 14 [1,5,9,0,8,3,13,4,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step380726 : Forces 13 101 14 [1,5,9,0,8,3,0,4,13,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step308614 : Forces 13 101 13 [1,5,9,0,8,3,0,4,0,7,10,2] [] Required := by
  refine splitGap ?_ step380723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380724⟩, True.intro⟩, True.intro⟩, step380725⟩, True.intro⟩, step380726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215763 : Forces 13 101 12 [1,5,9,0,8,3,0,4,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step308614
  decide +kernel

theorem step138668 : Forces 13 101 11 [1,5,9,0,8,3,0,4,0,7,10,2] [] Required := by
  refine advance 4 6 ?_ step215763
  decide +kernel

theorem step78343 : Forces 13 101 10 [1,5,9,0,8,3,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step138664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138665⟩, True.intro⟩, True.intro⟩, step138666⟩, True.intro⟩, step138667⟩, True.intro⟩, step138668⟩, True.intro⟩
  decide +kernel

theorem step78344 : Forces 13 101 10 [1,5,0,9,8,3,0,4,0,7,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78345 : Forces 13 101 10 [1,5,0,0,8,3,9,4,0,7,0,2] [] Required := by
  refine priced 10003 [(321,p 0x3262d464c4a0624e312614929344718838c2),(214,p 0x19316a325250292714930f24418820c2),(588,p 0x64c5a8a92940924318818c2),(1230,p 0x316b1218c6)] ?_
  decide +kernel

theorem step78346 : Forces 13 101 10 [1,5,0,0,8,3,0,4,9,7,0,2] [] Required := by
  refine priced 10002 [(667,p 0x3262d4316918b41528e612728d34618830c2),(333,p 0x3262d4316918b41324e610728d24418820c2)] ?_
  decide +kernel

theorem step78347 : Forces 13 101 10 [1,5,0,0,8,3,0,4,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step37130 : Forces 13 101 9 [1,5,0,0,8,3,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step78342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78343⟩, step78344⟩, True.intro⟩, True.intro⟩, step78345⟩, True.intro⟩, step78346⟩, True.intro⟩, step78347⟩, True.intro⟩
  decide +kernel

theorem step78348 : Forces 13 101 10 [1,5,0,0,0,3,8,4,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step78349 : Forces 13 101 10 [1,5,9,0,0,3,8,4,0,7,0,2] [] Required := by
  refine collision 0 3 5 8 15 ?_
  decide +kernel

theorem step78350 : Forces 13 101 10 [1,5,0,9,0,3,8,4,0,7,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262d454a4a04a4e252622314824418820c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step78351 : Forces 13 101 10 [1,5,0,0,9,3,8,4,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step78352 : Forces 13 101 10 [1,5,0,0,0,3,8,4,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step78353 : Forces 13 101 10 [1,5,0,0,0,3,8,4,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37131 : Forces 13 101 9 [1,5,0,0,0,3,8,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step78348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78349⟩, step78350⟩, step78351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78352⟩, True.intro⟩, step78353⟩, True.intro⟩
  decide +kernel

theorem step37132 : Forces 13 101 9 [1,5,0,0,0,3,0,4,8,7,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(69,p 0x64c5a862d231682a49cc44d24418820c2),(660,p 0x64c5a862d231682641cc3cd24418820c2),(208,p 0x19316a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step78354 : Forces 13 101 10 [1,5,0,0,0,3,0,4,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step78355 : Forces 13 101 10 [1,5,9,0,0,3,0,4,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step215764 : Forces 13 101 12 [1,5,0,9,0,3,0,4,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215765 : Forces 13 101 12 [1,5,11,9,0,3,0,4,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step308615 : Forces 13 101 13 [1,5,0,9,11,3,0,4,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step308616 : Forces 13 101 13 [1,5,12,9,11,3,0,4,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308617 : Forces 13 101 13 [1,5,0,9,11,3,12,4,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step308618 : Forces 13 101 13 [1,5,0,9,11,3,0,4,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step215766 : Forces 13 101 12 [1,5,0,9,11,3,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step308615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308617⟩, True.intro⟩, step308618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215767 : Forces 13 101 12 [1,5,0,9,0,3,11,4,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step215768 : Forces 13 101 12 [1,5,0,9,0,3,0,4,11,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step138669 : Forces 13 101 11 [1,5,0,9,0,3,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step215764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215765⟩, True.intro⟩, step215766⟩, True.intro⟩, step215767⟩, True.intro⟩, step215768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78356 : Forces 13 101 10 [1,5,0,9,0,3,0,4,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step138669
  decide +kernel

theorem step215769 : Forces 13 101 12 [1,5,0,0,9,3,0,4,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step215770 : Forces 13 101 12 [1,5,11,0,9,3,0,4,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step380727 : Forces 13 101 14 [1,5,0,11,9,3,0,4,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420260 : Forces 13 101 15 [1,5,13,11,9,3,0,4,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step420261 : Forces 13 101 15 [1,5,13,11,9,3,14,4,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step420262 : Forces 13 101 15 [1,5,13,11,9,3,0,4,14,7,8,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step380728 : Forces 13 101 14 [1,5,13,11,9,3,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step420260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420261⟩, True.intro⟩, step420262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380729 : Forces 13 101 14 [1,5,0,11,9,3,13,4,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step380730 : Forces 13 101 14 [1,5,0,11,9,3,0,4,13,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step308619 : Forces 13 101 13 [1,5,0,11,9,3,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step380727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380729⟩, True.intro⟩, step380730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215771 : Forces 13 101 12 [1,5,0,11,9,3,0,4,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step308619
  decide +kernel

theorem step215772 : Forces 13 101 12 [1,5,0,0,9,3,11,4,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step215773 : Forces 13 101 12 [1,5,0,0,9,3,0,4,11,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step138670 : Forces 13 101 11 [1,5,0,0,9,3,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step215769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215770⟩, step215771⟩, True.intro⟩, True.intro⟩, step215772⟩, True.intro⟩, step215773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78357 : Forces 13 101 10 [1,5,0,0,9,3,0,4,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step138670
  decide +kernel

theorem step78358 : Forces 13 101 10 [1,5,0,0,0,3,9,4,0,7,8,2] [] Required := by
  refine priced 10000 [(769,p 0xc96940a49c4a4c44f24418820c2),(1539,p 0x4a523491c318818c2),(769,p 0x94a469218c6),(2308,p 0x2108)] ?_
  decide +kernel

theorem step78359 : Forces 13 101 10 [1,5,0,0,0,3,0,4,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step37133 : Forces 13 101 9 [1,5,0,0,0,3,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step78354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78355⟩, step78356⟩, step78357⟩, True.intro⟩, step78358⟩, True.intro⟩, step78359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16636 : Forces 13 101 8 [1,5,0,0,0,3,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step37127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37128⟩, step37129⟩, step37130⟩, True.intro⟩, step37131⟩, True.intro⟩, step37132⟩, True.intro⟩, step37133⟩, True.intro⟩
  decide +kernel

end Pure13L101
