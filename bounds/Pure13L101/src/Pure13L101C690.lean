import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step120298 : Forces 13 101 11 [1,6,0,0,0,4,0,8,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step120299 : Forces 13 101 11 [1,6,10,0,0,4,0,8,0,9,2,3] [] Required := by
  refine priced 10000 [(909,p 0xc98941120e61e68841842082102),(2727,p 0x12948f1ce61a2108),(1819,p 0x2108)] ?_
  decide +kernel

theorem step279541 : Forces 13 101 13 [1,6,0,10,0,4,0,8,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step363439 : Forces 13 101 14 [1,6,12,10,0,4,0,8,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step435483 : Forces 13 101 16 [1,6,12,10,13,4,0,8,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435484 : Forces 13 101 16 [1,6,12,10,13,4,15,8,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step435485 : Forces 13 101 16 [1,6,12,10,13,4,0,8,15,9,2,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step411333 : Forces 13 101 15 [1,6,12,10,13,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step435483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435484⟩, True.intro⟩, step435485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363440 : Forces 13 101 14 [1,6,12,10,13,4,0,8,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411333
  decide +kernel

theorem step435486 : Forces 13 101 16 [1,6,12,10,0,4,13,8,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step435487 : Forces 13 101 16 [1,6,12,10,15,4,13,8,0,9,2,3] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step435488 : Forces 13 101 16 [1,6,12,10,0,4,13,8,15,9,2,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step411334 : Forces 13 101 15 [1,6,12,10,0,4,13,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step435486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363441 : Forces 13 101 14 [1,6,12,10,0,4,13,8,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411334
  decide +kernel

theorem step363442 : Forces 13 101 14 [1,6,12,10,0,4,0,8,13,9,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step279542 : Forces 13 101 13 [1,6,12,10,0,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step363439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363440⟩, True.intro⟩, step363441⟩, True.intro⟩, step363442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363443 : Forces 13 101 14 [1,6,0,10,12,4,0,8,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step435489 : Forces 13 101 16 [1,6,13,10,12,4,0,8,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435490 : Forces 13 101 16 [1,6,13,10,12,4,15,8,0,9,2,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step435491 : Forces 13 101 16 [1,6,13,10,12,4,0,8,15,9,2,3] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step411335 : Forces 13 101 15 [1,6,13,10,12,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step435489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435490⟩, True.intro⟩, step435491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363444 : Forces 13 101 14 [1,6,13,10,12,4,0,8,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411335
  decide +kernel

theorem step363445 : Forces 13 101 14 [1,6,0,10,12,4,13,8,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step363446 : Forces 13 101 14 [1,6,0,10,12,4,0,8,13,9,2,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step279543 : Forces 13 101 13 [1,6,0,10,12,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step363443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363445⟩, True.intro⟩, step363446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363447 : Forces 13 101 14 [1,6,0,10,0,4,12,8,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step363448 : Forces 13 101 14 [1,6,13,10,0,4,12,8,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step363449 : Forces 13 101 14 [1,6,0,10,13,4,12,8,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step363450 : Forces 13 101 14 [1,6,0,10,0,4,12,8,13,9,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step279544 : Forces 13 101 13 [1,6,0,10,0,4,12,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step363447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363448⟩, True.intro⟩, step363449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279545 : Forces 13 101 13 [1,6,0,10,0,4,0,8,12,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step191613 : Forces 13 101 12 [1,6,0,10,0,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step279541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279542⟩, True.intro⟩, step279543⟩, True.intro⟩, step279544⟩, True.intro⟩, step279545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120300 : Forces 13 101 11 [1,6,0,10,0,4,0,8,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step191613
  decide +kernel

theorem step120301 : Forces 13 101 11 [1,6,0,0,10,4,0,8,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step120302 : Forces 13 101 11 [1,6,0,0,0,4,10,8,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step120303 : Forces 13 101 11 [1,6,0,0,0,4,0,8,10,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step65369 : Forces 13 101 10 [1,6,0,0,0,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step120298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120299⟩, step120300⟩, step120301⟩, True.intro⟩, step120302⟩, True.intro⟩, step120303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65370 : Forces 13 101 10 [1,6,0,0,0,4,0,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step120304 : Forces 13 101 11 [1,6,9,0,0,4,0,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step191614 : Forces 13 101 12 [1,6,9,10,0,4,0,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step191615 : Forces 13 101 12 [1,6,9,10,11,4,0,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step191616 : Forces 13 101 12 [1,6,9,10,0,4,11,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step191617 : Forces 13 101 12 [1,6,9,10,0,4,0,11,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step191618 : Forces 13 101 12 [1,6,9,10,0,4,0,0,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120305 : Forces 13 101 11 [1,6,9,10,0,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step191614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191615⟩, True.intro⟩, step191616⟩, step191617⟩, True.intro⟩, step191618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191619 : Forces 13 101 12 [1,6,9,0,10,4,0,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step191620 : Forces 13 101 12 [1,6,9,11,10,4,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step191621 : Forces 13 101 12 [1,6,9,0,10,4,11,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step279546 : Forces 13 101 13 [1,6,9,0,10,4,0,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363451 : Forces 13 101 14 [1,6,9,12,10,4,0,11,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step363452 : Forces 13 101 14 [1,6,9,12,10,4,13,11,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step363453 : Forces 13 101 14 [1,6,9,12,10,4,0,11,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step279547 : Forces 13 101 13 [1,6,9,12,10,4,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step363451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363452⟩, True.intro⟩, True.intro⟩, step363453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279548 : Forces 13 101 13 [1,6,9,0,10,4,12,11,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step279549 : Forces 13 101 13 [1,6,9,0,10,4,0,11,8,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191622 : Forces 13 101 12 [1,6,9,0,10,4,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step279546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279547⟩, True.intro⟩, True.intro⟩, step279548⟩, True.intro⟩, True.intro⟩, step279549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191623 : Forces 13 101 12 [1,6,9,0,10,4,0,0,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120306 : Forces 13 101 11 [1,6,9,0,10,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step191619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191620⟩, True.intro⟩, True.intro⟩, step191621⟩, step191622⟩, True.intro⟩, step191623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191624 : Forces 13 101 12 [1,6,9,0,0,4,10,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step279550 : Forces 13 101 13 [1,6,9,11,0,4,10,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279551 : Forces 13 101 13 [1,6,9,11,12,4,10,0,8,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step279552 : Forces 13 101 13 [1,6,9,11,0,4,10,12,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step279553 : Forces 13 101 13 [1,6,9,11,0,4,10,0,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191625 : Forces 13 101 12 [1,6,9,11,0,4,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279551⟩, True.intro⟩, True.intro⟩, step279552⟩, True.intro⟩, step279553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191626 : Forces 13 101 12 [1,6,9,0,11,4,10,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step279554 : Forces 13 101 13 [1,6,9,0,0,4,10,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step279555 : Forces 13 101 13 [1,6,9,12,0,4,10,11,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step279556 : Forces 13 101 13 [1,6,9,0,12,4,10,11,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step279557 : Forces 13 101 13 [1,6,9,0,0,4,10,11,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191627 : Forces 13 101 12 [1,6,9,0,0,4,10,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step279554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279555⟩, step279556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191628 : Forces 13 101 12 [1,6,9,0,0,4,10,0,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120307 : Forces 13 101 11 [1,6,9,0,0,4,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step191624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191625⟩, step191626⟩, True.intro⟩, True.intro⟩, step191627⟩, True.intro⟩, step191628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191629 : Forces 13 101 12 [1,6,9,0,0,4,0,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step279558 : Forces 13 101 13 [1,6,9,11,0,4,0,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279559 : Forces 13 101 13 [1,6,9,11,12,4,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step279560 : Forces 13 101 13 [1,6,9,11,0,4,12,10,8,0,2,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step279561 : Forces 13 101 13 [1,6,9,11,0,4,0,10,8,12,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step191630 : Forces 13 101 12 [1,6,9,11,0,4,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step279558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279559⟩, True.intro⟩, step279560⟩, True.intro⟩, True.intro⟩, step279561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191631 : Forces 13 101 12 [1,6,9,0,11,4,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step191632 : Forces 13 101 12 [1,6,9,0,0,4,11,10,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step191633 : Forces 13 101 12 [1,6,9,0,0,4,0,10,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120308 : Forces 13 101 11 [1,6,9,0,0,4,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step191629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191630⟩, step191631⟩, True.intro⟩, step191632⟩, True.intro⟩, True.intro⟩, step191633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120309 : Forces 13 101 11 [1,6,9,0,0,4,0,0,8,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65371 : Forces 13 101 10 [1,6,9,0,0,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step120304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120305⟩, step120306⟩, True.intro⟩, step120307⟩, step120308⟩, True.intro⟩, step120309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120310 : Forces 13 101 11 [1,6,0,9,0,4,0,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191634 : Forces 13 101 12 [1,6,10,9,0,4,0,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step191635 : Forces 13 101 12 [1,6,10,9,11,4,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step279562 : Forces 13 101 13 [1,6,10,9,0,4,11,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279563 : Forces 13 101 13 [1,6,10,9,12,4,11,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step363454 : Forces 13 101 14 [1,6,10,9,0,4,11,12,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step363455 : Forces 13 101 14 [1,6,10,9,13,4,11,12,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step363456 : Forces 13 101 14 [1,6,10,9,0,4,11,12,8,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279564 : Forces 13 101 13 [1,6,10,9,0,4,11,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step363454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279565 : Forces 13 101 13 [1,6,10,9,0,4,11,0,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191636 : Forces 13 101 12 [1,6,10,9,0,4,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279563⟩, True.intro⟩, True.intro⟩, step279564⟩, True.intro⟩, step279565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191637 : Forces 13 101 12 [1,6,10,9,0,4,0,11,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step191638 : Forces 13 101 12 [1,6,10,9,0,4,0,0,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120311 : Forces 13 101 11 [1,6,10,9,0,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step191634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191635⟩, True.intro⟩, step191636⟩, step191637⟩, True.intro⟩, step191638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191639 : Forces 13 101 12 [1,6,0,9,10,4,0,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step191640 : Forces 13 101 12 [1,6,11,9,10,4,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step279566 : Forces 13 101 13 [1,6,0,9,10,4,11,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279567 : Forces 13 101 13 [1,6,12,9,10,4,11,0,8,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step279568 : Forces 13 101 13 [1,6,0,9,10,4,11,12,8,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step279569 : Forces 13 101 13 [1,6,0,9,10,4,11,0,8,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191641 : Forces 13 101 12 [1,6,0,9,10,4,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279568⟩, True.intro⟩, step279569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191642 : Forces 13 101 12 [1,6,0,9,10,4,0,11,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step191643 : Forces 13 101 12 [1,6,0,9,10,4,0,0,8,11,2,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step120312 : Forces 13 101 11 [1,6,0,9,10,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step191639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191641⟩, step191642⟩, True.intro⟩, step191643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191644 : Forces 13 101 12 [1,6,0,9,0,4,10,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step279570 : Forces 13 101 13 [1,6,11,9,0,4,10,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279571 : Forces 13 101 13 [1,6,11,9,12,4,10,0,8,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step279572 : Forces 13 101 13 [1,6,11,9,0,4,10,12,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step279573 : Forces 13 101 13 [1,6,11,9,0,4,10,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191645 : Forces 13 101 12 [1,6,11,9,0,4,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279571⟩, True.intro⟩, True.intro⟩, step279572⟩, True.intro⟩, step279573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279574 : Forces 13 101 13 [1,6,0,9,11,4,10,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363457 : Forces 13 101 14 [1,6,12,9,11,4,10,0,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step363458 : Forces 13 101 14 [1,6,12,9,11,4,10,13,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step363459 : Forces 13 101 14 [1,6,12,9,11,4,10,0,8,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step279575 : Forces 13 101 13 [1,6,12,9,11,4,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step363457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363458⟩, True.intro⟩, step363459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279576 : Forces 13 101 13 [1,6,0,9,11,4,10,12,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step279577 : Forces 13 101 13 [1,6,0,9,11,4,10,0,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191646 : Forces 13 101 12 [1,6,0,9,11,4,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279576⟩, True.intro⟩, step279577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279578 : Forces 13 101 13 [1,6,0,9,0,4,10,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279579 : Forces 13 101 13 [1,6,12,9,0,4,10,11,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step279580 : Forces 13 101 13 [1,6,0,9,12,4,10,11,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step279581 : Forces 13 101 13 [1,6,0,9,0,4,10,11,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191647 : Forces 13 101 12 [1,6,0,9,0,4,10,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step279578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279579⟩, True.intro⟩, step279580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279582 : Forces 13 101 13 [1,6,0,9,0,4,10,0,8,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step279583 : Forces 13 101 13 [1,6,12,9,0,4,10,0,8,11,2,3] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step279584 : Forces 13 101 13 [1,6,0,9,12,4,10,0,8,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279585 : Forces 13 101 13 [1,6,0,9,0,4,10,12,8,11,2,3] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step191648 : Forces 13 101 12 [1,6,0,9,0,4,10,0,8,11,2,3] [] Required := by
  refine splitGap ?_ step279582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279583⟩, True.intro⟩, step279584⟩, True.intro⟩, True.intro⟩, step279585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120313 : Forces 13 101 11 [1,6,0,9,0,4,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step191644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191645⟩, True.intro⟩, step191646⟩, True.intro⟩, True.intro⟩, step191647⟩, True.intro⟩, step191648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191649 : Forces 13 101 12 [1,6,0,9,0,4,0,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191650 : Forces 13 101 12 [1,6,11,9,0,4,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step279586 : Forces 13 101 13 [1,6,0,9,11,4,0,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step279587 : Forces 13 101 13 [1,6,12,9,11,4,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step363460 : Forces 13 101 14 [1,6,0,9,11,4,12,10,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363461 : Forces 13 101 14 [1,6,13,9,11,4,12,10,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step363462 : Forces 13 101 14 [1,6,0,9,11,4,12,10,8,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step279588 : Forces 13 101 13 [1,6,0,9,11,4,12,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step363460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279589 : Forces 13 101 13 [1,6,0,9,11,4,0,10,8,12,2,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step191651 : Forces 13 101 12 [1,6,0,9,11,4,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step279586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279588⟩, True.intro⟩, True.intro⟩, step279589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279590 : Forces 13 101 13 [1,6,0,9,0,4,11,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279591 : Forces 13 101 13 [1,6,12,9,0,4,11,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step279592 : Forces 13 101 13 [1,6,0,9,12,4,11,10,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step279593 : Forces 13 101 13 [1,6,0,9,0,4,11,10,8,12,2,3] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step191652 : Forces 13 101 12 [1,6,0,9,0,4,11,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step279590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279591⟩, True.intro⟩, step279592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191653 : Forces 13 101 12 [1,6,0,9,0,4,0,10,8,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step120314 : Forces 13 101 11 [1,6,0,9,0,4,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step191649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191650⟩, True.intro⟩, step191651⟩, True.intro⟩, step191652⟩, True.intro⟩, True.intro⟩, step191653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120315 : Forces 13 101 11 [1,6,0,9,0,4,0,0,8,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x5d320e61e314824418820c2),(715,p 0x4d120e61e314824318818c2),(714,p 0x4d11ce61a314824318818c2)] ?_
  decide +kernel

theorem step65372 : Forces 13 101 10 [1,6,0,9,0,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step120310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120311⟩, True.intro⟩, step120312⟩, True.intro⟩, step120313⟩, step120314⟩, True.intro⟩, step120315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120316 : Forces 13 101 11 [1,6,0,0,9,4,0,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step191654 : Forces 13 101 12 [1,6,10,0,9,4,0,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step191655 : Forces 13 101 12 [1,6,10,11,9,4,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step279594 : Forces 13 101 13 [1,6,10,0,9,4,11,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411336 : Forces 13 101 15 [1,6,10,12,9,4,11,0,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411337 : Forces 13 101 15 [1,6,10,12,9,4,11,14,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step411338 : Forces 13 101 15 [1,6,10,12,9,4,11,0,8,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363463 : Forces 13 101 14 [1,6,10,12,9,4,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step411336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411337⟩, True.intro⟩, step411338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279595 : Forces 13 101 13 [1,6,10,12,9,4,11,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363463
  decide +kernel

theorem step411339 : Forces 13 101 15 [1,6,10,0,9,4,11,12,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411340 : Forces 13 101 15 [1,6,10,14,9,4,11,12,8,0,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step411341 : Forces 13 101 15 [1,6,10,0,9,4,11,12,8,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363464 : Forces 13 101 14 [1,6,10,0,9,4,11,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step411339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279596 : Forces 13 101 13 [1,6,10,0,9,4,11,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363464
  decide +kernel

theorem step279597 : Forces 13 101 13 [1,6,10,0,9,4,11,0,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191656 : Forces 13 101 12 [1,6,10,0,9,4,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279596⟩, True.intro⟩, step279597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279598 : Forces 13 101 13 [1,6,10,0,9,4,0,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279599 : Forces 13 101 13 [1,6,10,12,9,4,0,11,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step279600 : Forces 13 101 13 [1,6,10,0,9,4,12,11,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step279601 : Forces 13 101 13 [1,6,10,0,9,4,0,11,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191657 : Forces 13 101 12 [1,6,10,0,9,4,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step279598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279599⟩, True.intro⟩, True.intro⟩, step279600⟩, True.intro⟩, True.intro⟩, step279601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191658 : Forces 13 101 12 [1,6,10,0,9,4,0,0,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120317 : Forces 13 101 11 [1,6,10,0,9,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step191654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191655⟩, True.intro⟩, True.intro⟩, step191656⟩, step191657⟩, True.intro⟩, step191658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191659 : Forces 13 101 12 [1,6,0,10,9,4,0,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step191660 : Forces 13 101 12 [1,6,11,10,9,4,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step279602 : Forces 13 101 13 [1,6,0,10,9,4,11,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279603 : Forces 13 101 13 [1,6,12,10,9,4,11,0,8,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step279604 : Forces 13 101 13 [1,6,0,10,9,4,11,12,8,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step279605 : Forces 13 101 13 [1,6,0,10,9,4,11,0,8,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x26420e24318818c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step191661 : Forces 13 101 12 [1,6,0,10,9,4,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279604⟩, True.intro⟩, step279605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191662 : Forces 13 101 12 [1,6,0,10,9,4,0,11,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step191663 : Forces 13 101 12 [1,6,0,10,9,4,0,0,8,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120318 : Forces 13 101 11 [1,6,0,10,9,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step191659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191661⟩, step191662⟩, True.intro⟩, step191663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191664 : Forces 13 101 12 [1,6,0,0,9,4,10,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step279606 : Forces 13 101 13 [1,6,11,0,9,4,10,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step279607 : Forces 13 101 13 [1,6,11,12,9,4,10,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step435492 : Forces 13 101 16 [1,6,11,0,9,4,10,12,8,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435493 : Forces 13 101 16 [1,6,11,15,9,4,10,12,8,0,2,3] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step435494 : Forces 13 101 16 [1,6,11,0,9,4,10,12,8,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step411342 : Forces 13 101 15 [1,6,11,0,9,4,10,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step435492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363465 : Forces 13 101 14 [1,6,11,0,9,4,10,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411342
  decide +kernel

theorem step279608 : Forces 13 101 13 [1,6,11,0,9,4,10,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363465
  decide +kernel

theorem step279609 : Forces 13 101 13 [1,6,11,0,9,4,10,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191665 : Forces 13 101 12 [1,6,11,0,9,4,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279608⟩, True.intro⟩, step279609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279610 : Forces 13 101 13 [1,6,0,11,9,4,10,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279611 : Forces 13 101 13 [1,6,12,11,9,4,10,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step279612 : Forces 13 101 13 [1,6,0,11,9,4,10,12,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step279613 : Forces 13 101 13 [1,6,0,11,9,4,10,0,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191666 : Forces 13 101 12 [1,6,0,11,9,4,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279612⟩, True.intro⟩, step279613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279614 : Forces 13 101 13 [1,6,0,0,9,4,10,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279615 : Forces 13 101 13 [1,6,12,0,9,4,10,11,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step279616 : Forces 13 101 13 [1,6,0,12,9,4,10,11,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step279617 : Forces 13 101 13 [1,6,0,0,9,4,10,11,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191667 : Forces 13 101 12 [1,6,0,0,9,4,10,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step279614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279615⟩, step279616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191668 : Forces 13 101 12 [1,6,0,0,9,4,10,0,8,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120319 : Forces 13 101 11 [1,6,0,0,9,4,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step191664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191665⟩, step191666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191667⟩, True.intro⟩, step191668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191669 : Forces 13 101 12 [1,6,0,0,9,4,0,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step191670 : Forces 13 101 12 [1,6,11,0,9,4,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step279618 : Forces 13 101 13 [1,6,0,11,9,4,0,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step279619 : Forces 13 101 13 [1,6,12,11,9,4,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step411343 : Forces 13 101 15 [1,6,0,11,9,4,12,10,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411344 : Forces 13 101 15 [1,6,14,11,9,4,12,10,8,0,2,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step411345 : Forces 13 101 15 [1,6,0,11,9,4,12,10,8,14,2,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step363466 : Forces 13 101 14 [1,6,0,11,9,4,12,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step411343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279620 : Forces 13 101 13 [1,6,0,11,9,4,12,10,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363466
  decide +kernel

theorem step279621 : Forces 13 101 13 [1,6,0,11,9,4,0,10,8,12,2,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step191671 : Forces 13 101 12 [1,6,0,11,9,4,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step279618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279620⟩, True.intro⟩, True.intro⟩, step279621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279622 : Forces 13 101 13 [1,6,0,0,9,4,11,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279623 : Forces 13 101 13 [1,6,12,0,9,4,11,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step279624 : Forces 13 101 13 [1,6,0,12,9,4,11,10,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step279625 : Forces 13 101 13 [1,6,0,0,9,4,11,10,8,12,2,3] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step191672 : Forces 13 101 12 [1,6,0,0,9,4,11,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step279622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279623⟩, step279624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191673 : Forces 13 101 12 [1,6,0,0,9,4,0,10,8,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120320 : Forces 13 101 11 [1,6,0,0,9,4,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step191669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191670⟩, step191671⟩, True.intro⟩, True.intro⟩, step191672⟩, True.intro⟩, True.intro⟩, step191673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120321 : Forces 13 101 11 [1,6,0,0,9,4,0,0,8,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step65373 : Forces 13 101 10 [1,6,0,0,9,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step120316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120317⟩, step120318⟩, True.intro⟩, True.intro⟩, step120319⟩, step120320⟩, True.intro⟩, step120321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120322 : Forces 13 101 11 [1,6,0,0,0,4,9,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step191674 : Forces 13 101 12 [1,6,10,0,0,4,9,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step279626 : Forces 13 101 13 [1,6,10,11,0,4,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279627 : Forces 13 101 13 [1,6,10,11,12,4,9,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step279628 : Forces 13 101 13 [1,6,10,11,0,4,9,12,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step279629 : Forces 13 101 13 [1,6,10,11,0,4,9,0,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191675 : Forces 13 101 12 [1,6,10,11,0,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279627⟩, True.intro⟩, True.intro⟩, step279628⟩, True.intro⟩, step279629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279630 : Forces 13 101 13 [1,6,10,0,11,4,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411346 : Forces 13 101 15 [1,6,10,12,11,4,9,0,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411347 : Forces 13 101 15 [1,6,10,12,11,4,9,14,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step411348 : Forces 13 101 15 [1,6,10,12,11,4,9,0,8,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363467 : Forces 13 101 14 [1,6,10,12,11,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step411346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411347⟩, True.intro⟩, step411348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279631 : Forces 13 101 13 [1,6,10,12,11,4,9,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363467
  decide +kernel

theorem step411349 : Forces 13 101 15 [1,6,10,0,11,4,9,12,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411350 : Forces 13 101 15 [1,6,10,14,11,4,9,12,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step411351 : Forces 13 101 15 [1,6,10,0,11,4,9,12,8,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363468 : Forces 13 101 14 [1,6,10,0,11,4,9,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step411349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279632 : Forces 13 101 13 [1,6,10,0,11,4,9,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363468
  decide +kernel

theorem step279633 : Forces 13 101 13 [1,6,10,0,11,4,9,0,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191676 : Forces 13 101 12 [1,6,10,0,11,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279632⟩, True.intro⟩, step279633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279634 : Forces 13 101 13 [1,6,10,0,0,4,9,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step279635 : Forces 13 101 13 [1,6,10,12,0,4,9,11,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step279636 : Forces 13 101 13 [1,6,10,0,12,4,9,11,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step279637 : Forces 13 101 13 [1,6,10,0,0,4,9,11,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191677 : Forces 13 101 12 [1,6,10,0,0,4,9,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step279634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279635⟩, step279636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191678 : Forces 13 101 12 [1,6,10,0,0,4,9,0,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120323 : Forces 13 101 11 [1,6,10,0,0,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step191674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191675⟩, step191676⟩, True.intro⟩, True.intro⟩, step191677⟩, True.intro⟩, step191678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191679 : Forces 13 101 12 [1,6,0,10,0,4,9,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step279638 : Forces 13 101 13 [1,6,11,10,0,4,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step411352 : Forces 13 101 15 [1,6,11,10,12,4,9,0,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411353 : Forces 13 101 15 [1,6,11,10,12,4,9,14,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step411354 : Forces 13 101 15 [1,6,11,10,12,4,9,0,8,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step363469 : Forces 13 101 14 [1,6,11,10,12,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step411352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411353⟩, True.intro⟩, step411354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279639 : Forces 13 101 13 [1,6,11,10,12,4,9,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363469
  decide +kernel

theorem step279640 : Forces 13 101 13 [1,6,11,10,0,4,9,12,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step279641 : Forces 13 101 13 [1,6,11,10,0,4,9,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191680 : Forces 13 101 12 [1,6,11,10,0,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279639⟩, True.intro⟩, True.intro⟩, step279640⟩, True.intro⟩, step279641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279642 : Forces 13 101 13 [1,6,0,10,11,4,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step411355 : Forces 13 101 15 [1,6,12,10,11,4,9,0,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411356 : Forces 13 101 15 [1,6,12,10,11,4,9,14,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step411357 : Forces 13 101 15 [1,6,12,10,11,4,9,0,8,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step363470 : Forces 13 101 14 [1,6,12,10,11,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step411355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411356⟩, True.intro⟩, step411357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279643 : Forces 13 101 13 [1,6,12,10,11,4,9,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363470
  decide +kernel

theorem step279644 : Forces 13 101 13 [1,6,0,10,11,4,9,12,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step279645 : Forces 13 101 13 [1,6,0,10,11,4,9,0,8,12,2,3] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step191681 : Forces 13 101 12 [1,6,0,10,11,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279644⟩, True.intro⟩, step279645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279646 : Forces 13 101 13 [1,6,0,10,0,4,9,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279647 : Forces 13 101 13 [1,6,12,10,0,4,9,11,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step411358 : Forces 13 101 15 [1,6,0,10,12,4,9,11,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411359 : Forces 13 101 15 [1,6,14,10,12,4,9,11,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step411360 : Forces 13 101 15 [1,6,0,10,12,4,9,11,8,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step363471 : Forces 13 101 14 [1,6,0,10,12,4,9,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step411358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279648 : Forces 13 101 13 [1,6,0,10,12,4,9,11,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363471
  decide +kernel

theorem step279649 : Forces 13 101 13 [1,6,0,10,0,4,9,11,8,12,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step191682 : Forces 13 101 12 [1,6,0,10,0,4,9,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step279646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279647⟩, True.intro⟩, step279648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191683 : Forces 13 101 12 [1,6,0,10,0,4,9,0,8,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120324 : Forces 13 101 11 [1,6,0,10,0,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step191679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191680⟩, True.intro⟩, step191681⟩, True.intro⟩, True.intro⟩, step191682⟩, True.intro⟩, step191683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191684 : Forces 13 101 12 [1,6,0,0,10,4,9,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step279650 : Forces 13 101 13 [1,6,11,0,10,4,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step279651 : Forces 13 101 13 [1,6,11,12,10,4,9,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step435495 : Forces 13 101 16 [1,6,11,0,10,4,9,12,8,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435496 : Forces 13 101 16 [1,6,11,15,10,4,9,12,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step435497 : Forces 13 101 16 [1,6,11,0,10,4,9,12,8,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step411361 : Forces 13 101 15 [1,6,11,0,10,4,9,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step435495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363472 : Forces 13 101 14 [1,6,11,0,10,4,9,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step411361
  decide +kernel

theorem step279652 : Forces 13 101 13 [1,6,11,0,10,4,9,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363472
  decide +kernel

theorem step279653 : Forces 13 101 13 [1,6,11,0,10,4,9,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191685 : Forces 13 101 12 [1,6,11,0,10,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279652⟩, True.intro⟩, step279653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279654 : Forces 13 101 13 [1,6,0,11,10,4,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279655 : Forces 13 101 13 [1,6,12,11,10,4,9,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step279656 : Forces 13 101 13 [1,6,0,11,10,4,9,12,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step279657 : Forces 13 101 13 [1,6,0,11,10,4,9,0,8,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191686 : Forces 13 101 12 [1,6,0,11,10,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279656⟩, True.intro⟩, step279657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279658 : Forces 13 101 13 [1,6,0,0,10,4,9,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279659 : Forces 13 101 13 [1,6,12,0,10,4,9,11,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step435498 : Forces 13 101 16 [1,6,0,12,10,4,9,11,8,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435499 : Forces 13 101 16 [1,6,15,12,10,4,9,11,8,0,2,3] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step435500 : Forces 13 101 16 [1,6,0,12,10,4,9,11,8,15,2,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step411362 : Forces 13 101 15 [1,6,0,12,10,4,9,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step435498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363473 : Forces 13 101 14 [1,6,0,12,10,4,9,11,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step411362
  decide +kernel

theorem step279660 : Forces 13 101 13 [1,6,0,12,10,4,9,11,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363473
  decide +kernel

theorem step279661 : Forces 13 101 13 [1,6,0,0,10,4,9,11,8,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191687 : Forces 13 101 12 [1,6,0,0,10,4,9,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step279658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279659⟩, step279660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191688 : Forces 13 101 12 [1,6,0,0,10,4,9,0,8,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120325 : Forces 13 101 11 [1,6,0,0,10,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step191684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191685⟩, step191686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191687⟩, True.intro⟩, step191688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191689 : Forces 13 101 12 [1,6,0,0,0,4,9,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step191690 : Forces 13 101 12 [1,6,11,0,0,4,9,10,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step279662 : Forces 13 101 13 [1,6,0,11,0,4,9,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279663 : Forces 13 101 13 [1,6,12,11,0,4,9,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step279664 : Forces 13 101 13 [1,6,0,11,12,4,9,10,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step279665 : Forces 13 101 13 [1,6,0,11,0,4,9,10,8,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step191691 : Forces 13 101 12 [1,6,0,11,0,4,9,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step279662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279663⟩, True.intro⟩, step279664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279666 : Forces 13 101 13 [1,6,0,0,11,4,9,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279667 : Forces 13 101 13 [1,6,12,0,11,4,9,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step279668 : Forces 13 101 13 [1,6,0,12,11,4,9,10,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step279669 : Forces 13 101 13 [1,6,0,0,11,4,9,10,8,12,2,3] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step191692 : Forces 13 101 12 [1,6,0,0,11,4,9,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step279666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279667⟩, step279668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191693 : Forces 13 101 12 [1,6,0,0,0,4,9,10,8,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120326 : Forces 13 101 11 [1,6,0,0,0,4,9,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step191689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191690⟩, step191691⟩, step191692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120327 : Forces 13 101 11 [1,6,0,0,0,4,9,0,8,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step65374 : Forces 13 101 10 [1,6,0,0,0,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step120322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120323⟩, step120324⟩, step120325⟩, True.intro⟩, True.intro⟩, step120326⟩, True.intro⟩, step120327⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
