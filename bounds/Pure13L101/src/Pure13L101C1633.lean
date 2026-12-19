import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42714 : Forces 13 101 9 [1,0,0,0,0,4,0,6,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904c939889e5962882),(1,p 0x3262924c839879a4922082),(1,p 0x629444739869638e1882)] ?_
  decide +kernel

theorem step150890 : Forces 13 101 11 [1,8,0,0,0,4,0,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step230451 : Forces 13 101 12 [1,8,10,0,0,4,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step324534 : Forces 13 101 13 [1,8,10,11,0,4,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step426695 : Forces 13 101 15 [1,8,10,11,12,4,0,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426696 : Forces 13 101 15 [1,8,10,11,12,4,14,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step426697 : Forces 13 101 15 [1,8,10,11,12,4,0,6,7,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391437 : Forces 13 101 14 [1,8,10,11,12,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step426695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426696⟩, True.intro⟩, True.intro⟩, step426697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324535 : Forces 13 101 13 [1,8,10,11,12,4,0,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391437
  decide +kernel

theorem step324536 : Forces 13 101 13 [1,8,10,11,0,4,12,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step324537 : Forces 13 101 13 [1,8,10,11,0,4,0,6,7,12,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step230452 : Forces 13 101 12 [1,8,10,11,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324535⟩, True.intro⟩, step324536⟩, True.intro⟩, True.intro⟩, step324537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324538 : Forces 13 101 13 [1,8,10,0,11,4,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426698 : Forces 13 101 15 [1,8,10,12,11,4,0,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426699 : Forces 13 101 15 [1,8,10,12,11,4,14,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step426700 : Forces 13 101 15 [1,8,10,12,11,4,0,6,7,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391438 : Forces 13 101 14 [1,8,10,12,11,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step426698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426699⟩, True.intro⟩, True.intro⟩, step426700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324539 : Forces 13 101 13 [1,8,10,12,11,4,0,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391438
  decide +kernel

theorem step324540 : Forces 13 101 13 [1,8,10,0,11,4,12,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step324541 : Forces 13 101 13 [1,8,10,0,11,4,0,6,7,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230453 : Forces 13 101 12 [1,8,10,0,11,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324539⟩, True.intro⟩, True.intro⟩, step324540⟩, True.intro⟩, True.intro⟩, step324541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324542 : Forces 13 101 13 [1,8,10,0,0,4,11,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step426701 : Forces 13 101 15 [1,8,10,12,0,4,11,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426702 : Forces 13 101 15 [1,8,10,12,14,4,11,6,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step426703 : Forces 13 101 15 [1,8,10,12,0,4,11,6,7,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391439 : Forces 13 101 14 [1,8,10,12,0,4,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step426701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324543 : Forces 13 101 13 [1,8,10,12,0,4,11,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391439
  decide +kernel

theorem step426704 : Forces 13 101 15 [1,8,10,0,12,4,11,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426705 : Forces 13 101 15 [1,8,10,14,12,4,11,6,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step426706 : Forces 13 101 15 [1,8,10,0,12,4,11,6,7,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391440 : Forces 13 101 14 [1,8,10,0,12,4,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step426704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324544 : Forces 13 101 13 [1,8,10,0,12,4,11,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391440
  decide +kernel

theorem step324545 : Forces 13 101 13 [1,8,10,0,0,4,11,6,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230454 : Forces 13 101 12 [1,8,10,0,0,4,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324543⟩, step324544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230455 : Forces 13 101 12 [1,8,10,0,0,4,0,6,7,11,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step150891 : Forces 13 101 11 [1,8,10,0,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step230451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230452⟩, step230453⟩, True.intro⟩, step230454⟩, True.intro⟩, True.intro⟩, step230455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230456 : Forces 13 101 12 [1,8,0,10,0,4,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324546 : Forces 13 101 13 [1,8,11,10,0,4,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step426707 : Forces 13 101 15 [1,8,11,10,12,4,0,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426708 : Forces 13 101 15 [1,8,11,10,12,4,14,6,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step426709 : Forces 13 101 15 [1,8,11,10,12,4,0,6,7,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step391441 : Forces 13 101 14 [1,8,11,10,12,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step426707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426708⟩, True.intro⟩, True.intro⟩, step426709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324547 : Forces 13 101 13 [1,8,11,10,12,4,0,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391441
  decide +kernel

theorem step324548 : Forces 13 101 13 [1,8,11,10,0,4,12,6,7,0,3,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step324549 : Forces 13 101 13 [1,8,11,10,0,4,0,6,7,12,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step230457 : Forces 13 101 12 [1,8,11,10,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324547⟩, True.intro⟩, step324548⟩, True.intro⟩, True.intro⟩, step324549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324550 : Forces 13 101 13 [1,8,0,10,11,4,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324551 : Forces 13 101 13 [1,8,12,10,11,4,0,6,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step324552 : Forces 13 101 13 [1,8,0,10,11,4,12,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step324553 : Forces 13 101 13 [1,8,0,10,11,4,0,6,7,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230458 : Forces 13 101 12 [1,8,0,10,11,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324552⟩, True.intro⟩, True.intro⟩, step324553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324554 : Forces 13 101 13 [1,8,0,10,0,4,11,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324555 : Forces 13 101 13 [1,8,12,10,0,4,11,6,7,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step324556 : Forces 13 101 13 [1,8,0,10,12,4,11,6,7,0,3,2] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c628c3c618830c2)] ?_
  decide +kernel

theorem step324557 : Forces 13 101 13 [1,8,0,10,0,4,11,6,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230459 : Forces 13 101 12 [1,8,0,10,0,4,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324555⟩, True.intro⟩, step324556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230460 : Forces 13 101 12 [1,8,0,10,0,4,0,6,7,11,3,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step150892 : Forces 13 101 11 [1,8,0,10,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step230456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230457⟩, True.intro⟩, step230458⟩, True.intro⟩, step230459⟩, True.intro⟩, True.intro⟩, step230460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230461 : Forces 13 101 12 [1,8,0,0,10,4,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step324558 : Forces 13 101 13 [1,8,11,0,10,4,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step442375 : Forces 13 101 16 [1,8,11,12,10,4,0,6,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step442376 : Forces 13 101 16 [1,8,11,12,10,4,15,6,7,0,3,2] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step442377 : Forces 13 101 16 [1,8,11,12,10,4,0,6,7,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step426710 : Forces 13 101 15 [1,8,11,12,10,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step442375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442376⟩, True.intro⟩, True.intro⟩, step442377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391442 : Forces 13 101 14 [1,8,11,12,10,4,0,6,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426710
  decide +kernel

theorem step324559 : Forces 13 101 13 [1,8,11,12,10,4,0,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391442
  decide +kernel

theorem step442378 : Forces 13 101 16 [1,8,11,0,10,4,12,6,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442379 : Forces 13 101 16 [1,8,11,15,10,4,12,6,7,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step442380 : Forces 13 101 16 [1,8,11,0,10,4,12,6,7,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step426711 : Forces 13 101 15 [1,8,11,0,10,4,12,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step442378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391443 : Forces 13 101 14 [1,8,11,0,10,4,12,6,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426711
  decide +kernel

theorem step324560 : Forces 13 101 13 [1,8,11,0,10,4,12,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391443
  decide +kernel

theorem step324561 : Forces 13 101 13 [1,8,11,0,10,4,0,6,7,12,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step230462 : Forces 13 101 12 [1,8,11,0,10,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324559⟩, True.intro⟩, True.intro⟩, step324560⟩, True.intro⟩, True.intro⟩, step324561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324562 : Forces 13 101 13 [1,8,0,11,10,4,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324563 : Forces 13 101 13 [1,8,12,11,10,4,0,6,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step324564 : Forces 13 101 13 [1,8,0,11,10,4,12,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step324565 : Forces 13 101 13 [1,8,0,11,10,4,0,6,7,12,3,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step230463 : Forces 13 101 12 [1,8,0,11,10,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324564⟩, True.intro⟩, True.intro⟩, step324565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324566 : Forces 13 101 13 [1,8,0,0,10,4,11,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step324567 : Forces 13 101 13 [1,8,12,0,10,4,11,6,7,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step324568 : Forces 13 101 13 [1,8,0,12,10,4,11,6,7,0,3,2] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c628c3c618830c2)] ?_
  decide +kernel

theorem step324569 : Forces 13 101 13 [1,8,0,0,10,4,11,6,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230464 : Forces 13 101 12 [1,8,0,0,10,4,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324567⟩, step324568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230465 : Forces 13 101 12 [1,8,0,0,10,4,0,6,7,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150893 : Forces 13 101 11 [1,8,0,0,10,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step230461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230462⟩, step230463⟩, True.intro⟩, True.intro⟩, step230464⟩, True.intro⟩, True.intro⟩, step230465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230466 : Forces 13 101 12 [1,8,0,0,0,4,10,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step230467 : Forces 13 101 12 [1,8,11,0,0,4,10,6,7,0,3,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step324570 : Forces 13 101 13 [1,8,0,11,0,4,10,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324571 : Forces 13 101 13 [1,8,12,11,0,4,10,6,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step324572 : Forces 13 101 13 [1,8,0,11,12,4,10,6,7,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step324573 : Forces 13 101 13 [1,8,0,11,0,4,10,6,7,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step230468 : Forces 13 101 12 [1,8,0,11,0,4,10,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324571⟩, True.intro⟩, step324572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230469 : Forces 13 101 12 [1,8,0,0,11,4,10,6,7,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d24318818c2),(4,p 0x1218c6)] ?_
  decide +kernel

theorem step230470 : Forces 13 101 12 [1,8,0,0,0,4,10,6,7,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step150894 : Forces 13 101 11 [1,8,0,0,0,4,10,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step230466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230467⟩, step230468⟩, step230469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150895 : Forces 13 101 11 [1,8,0,0,0,4,0,6,7,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step88560 : Forces 13 101 10 [1,8,0,0,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step150890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150891⟩, step150892⟩, step150893⟩, True.intro⟩, step150894⟩, True.intro⟩, True.intro⟩, step150895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42715 : Forces 13 101 9 [1,8,0,0,0,4,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88560
  decide +kernel

theorem step88561 : Forces 13 101 10 [1,0,8,0,0,4,0,6,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step230471 : Forces 13 101 12 [1,9,8,0,0,4,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step324574 : Forces 13 101 13 [1,9,8,11,0,4,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step426712 : Forces 13 101 15 [1,9,8,11,12,4,0,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426713 : Forces 13 101 15 [1,9,8,11,12,4,14,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step426714 : Forces 13 101 15 [1,9,8,11,12,4,0,6,7,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step391444 : Forces 13 101 14 [1,9,8,11,12,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step426712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426713⟩, True.intro⟩, True.intro⟩, step426714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324575 : Forces 13 101 13 [1,9,8,11,12,4,0,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391444
  decide +kernel

theorem step324576 : Forces 13 101 13 [1,9,8,11,0,4,12,6,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step324577 : Forces 13 101 13 [1,9,8,11,0,4,0,6,7,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230472 : Forces 13 101 12 [1,9,8,11,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324575⟩, True.intro⟩, step324576⟩, True.intro⟩, True.intro⟩, step324577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324578 : Forces 13 101 13 [1,9,8,0,11,4,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426715 : Forces 13 101 15 [1,9,8,12,11,4,0,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426716 : Forces 13 101 15 [1,9,8,12,11,4,14,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step426717 : Forces 13 101 15 [1,9,8,12,11,4,0,6,7,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step391445 : Forces 13 101 14 [1,9,8,12,11,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step426715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426716⟩, True.intro⟩, True.intro⟩, step426717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324579 : Forces 13 101 13 [1,9,8,12,11,4,0,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391445
  decide +kernel

theorem step324580 : Forces 13 101 13 [1,9,8,0,11,4,12,6,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step324581 : Forces 13 101 13 [1,9,8,0,11,4,0,6,7,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230473 : Forces 13 101 12 [1,9,8,0,11,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324579⟩, True.intro⟩, True.intro⟩, step324580⟩, True.intro⟩, True.intro⟩, step324581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230474 : Forces 13 101 12 [1,9,8,0,0,4,11,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step230475 : Forces 13 101 12 [1,9,8,0,0,4,0,6,7,11,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step150896 : Forces 13 101 11 [1,9,8,0,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step230471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230472⟩, step230473⟩, True.intro⟩, step230474⟩, True.intro⟩, True.intro⟩, step230475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88562 : Forces 13 101 10 [1,9,8,0,0,4,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150896
  decide +kernel

theorem step150897 : Forces 13 101 11 [1,0,8,9,0,4,0,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step324582 : Forces 13 101 13 [1,10,8,9,0,4,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324583 : Forces 13 101 13 [1,10,8,9,12,4,0,6,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324584 : Forces 13 101 13 [1,10,8,9,0,4,12,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step324585 : Forces 13 101 13 [1,10,8,9,0,4,0,6,7,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230476 : Forces 13 101 12 [1,10,8,9,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324583⟩, True.intro⟩, step324584⟩, True.intro⟩, True.intro⟩, step324585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150898 : Forces 13 101 11 [1,10,8,9,0,4,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230476
  decide +kernel

theorem step150899 : Forces 13 101 11 [1,0,8,9,10,4,0,6,7,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step150900 : Forces 13 101 11 [1,0,8,9,0,4,10,6,7,0,3,2] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e314626494820a31a3082),(3,p 0x326292314822314818a3122082)] ?_
  decide +kernel

theorem step150901 : Forces 13 101 11 [1,0,8,9,0,4,0,6,7,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step88563 : Forces 13 101 10 [1,0,8,9,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step150897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150898⟩, True.intro⟩, True.intro⟩, step150899⟩, True.intro⟩, step150900⟩, True.intro⟩, True.intro⟩, step150901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88564 : Forces 13 101 10 [1,0,8,0,9,4,0,6,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step88565 : Forces 13 101 10 [1,0,8,0,0,4,9,6,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step88566 : Forces 13 101 10 [1,0,8,0,0,4,0,6,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step42716 : Forces 13 101 9 [1,0,8,0,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step88561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88562⟩, True.intro⟩, step88563⟩, step88564⟩, True.intro⟩, step88565⟩, True.intro⟩, True.intro⟩, step88566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88567 : Forces 13 101 10 [1,0,0,8,0,4,0,6,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step230477 : Forces 13 101 12 [1,9,0,8,0,4,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324586 : Forces 13 101 13 [1,9,11,8,0,4,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324587 : Forces 13 101 13 [1,9,11,8,12,4,0,6,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step324588 : Forces 13 101 13 [1,9,11,8,0,4,12,6,7,0,3,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step324589 : Forces 13 101 13 [1,9,11,8,0,4,0,6,7,12,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step230478 : Forces 13 101 12 [1,9,11,8,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324587⟩, True.intro⟩, step324588⟩, True.intro⟩, True.intro⟩, step324589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230479 : Forces 13 101 12 [1,9,0,8,11,4,0,6,7,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step324590 : Forces 13 101 13 [1,9,0,8,0,4,11,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324591 : Forces 13 101 13 [1,9,12,8,0,4,11,6,7,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step324592 : Forces 13 101 13 [1,9,0,8,12,4,11,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step324593 : Forces 13 101 13 [1,9,0,8,0,4,11,6,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230480 : Forces 13 101 12 [1,9,0,8,0,4,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324591⟩, True.intro⟩, step324592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230481 : Forces 13 101 12 [1,9,0,8,0,4,0,6,7,11,3,2] [] Required := by
  refine priced 10002 [(441,p 0x1324e626394834618820c2),(147,p 0x1324e61e314824418820c2),(687,p 0x1320e61e314824418820c2),(49,p 0xf1ce61e31481c318818c2),(147,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step150902 : Forces 13 101 11 [1,9,0,8,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step230477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230478⟩, True.intro⟩, step230479⟩, True.intro⟩, step230480⟩, True.intro⟩, True.intro⟩, step230481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88568 : Forces 13 101 10 [1,9,0,8,0,4,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150902
  decide +kernel

theorem step150903 : Forces 13 101 11 [1,0,9,8,0,4,0,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step324594 : Forces 13 101 13 [1,10,9,8,0,4,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324595 : Forces 13 101 13 [1,10,9,8,12,4,0,6,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step426718 : Forces 13 101 15 [1,10,9,8,0,4,12,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426719 : Forces 13 101 15 [1,10,9,8,14,4,12,6,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step426720 : Forces 13 101 15 [1,10,9,8,0,4,12,6,7,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step391446 : Forces 13 101 14 [1,10,9,8,0,4,12,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step426718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324596 : Forces 13 101 13 [1,10,9,8,0,4,12,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391446
  decide +kernel

theorem step324597 : Forces 13 101 13 [1,10,9,8,0,4,0,6,7,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230482 : Forces 13 101 12 [1,10,9,8,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step324594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324595⟩, True.intro⟩, step324596⟩, True.intro⟩, True.intro⟩, step324597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150904 : Forces 13 101 11 [1,10,9,8,0,4,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230482
  decide +kernel

theorem step150905 : Forces 13 101 11 [1,0,9,8,10,4,0,6,7,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step150906 : Forces 13 101 11 [1,0,9,8,0,4,10,6,7,0,3,2] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e314626494820a31a3082),(3,p 0x326292314822314818a3122082)] ?_
  decide +kernel

theorem step150907 : Forces 13 101 11 [1,0,9,8,0,4,0,6,7,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step88569 : Forces 13 101 10 [1,0,9,8,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step150903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150904⟩, True.intro⟩, True.intro⟩, step150905⟩, True.intro⟩, step150906⟩, True.intro⟩, True.intro⟩, step150907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88570 : Forces 13 101 10 [1,0,0,8,9,4,0,6,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step88571 : Forces 13 101 10 [1,0,0,8,0,4,9,6,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step88572 : Forces 13 101 10 [1,0,0,8,0,4,0,6,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42717 : Forces 13 101 9 [1,0,0,8,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step88567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88568⟩, step88569⟩, True.intro⟩, step88570⟩, True.intro⟩, step88571⟩, True.intro⟩, True.intro⟩, step88572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88573 : Forces 13 101 10 [1,0,0,0,8,4,0,6,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step230483 : Forces 13 101 12 [1,9,0,0,8,4,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step426721 : Forces 13 101 15 [1,9,11,0,8,4,0,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step442381 : Forces 13 101 16 [1,9,11,14,8,4,0,6,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step442382 : Forces 13 101 16 [1,9,11,14,8,4,15,6,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step442383 : Forces 13 101 16 [1,9,11,14,8,4,0,6,7,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step426722 : Forces 13 101 15 [1,9,11,14,8,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step442381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442382⟩, True.intro⟩, True.intro⟩, step442383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426723 : Forces 13 101 15 [1,9,11,0,8,4,14,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step426724 : Forces 13 101 15 [1,9,11,0,8,4,0,6,7,14,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step391447 : Forces 13 101 14 [1,9,11,0,8,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step426721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426722⟩, True.intro⟩, True.intro⟩, step426723⟩, True.intro⟩, True.intro⟩, step426724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324598 : Forces 13 101 13 [1,9,11,0,8,4,0,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391447
  decide +kernel

theorem step230484 : Forces 13 101 12 [1,9,11,0,8,4,0,6,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step324598
  decide +kernel

theorem step230485 : Forces 13 101 12 [1,9,0,11,8,4,0,6,7,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step230486 : Forces 13 101 12 [1,9,0,0,8,4,11,6,7,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d24318818c2),(4,p 0x1218c6)] ?_
  decide +kernel

theorem step230487 : Forces 13 101 12 [1,9,0,0,8,4,0,6,7,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step150908 : Forces 13 101 11 [1,9,0,0,8,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step230483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230484⟩, step230485⟩, True.intro⟩, True.intro⟩, step230486⟩, True.intro⟩, True.intro⟩, step230487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88574 : Forces 13 101 10 [1,9,0,0,8,4,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150908
  decide +kernel

theorem step88575 : Forces 13 101 10 [1,0,9,0,8,4,0,6,7,0,3,2] [] Required := by
  refine priced 10000 [(139,p 0x19314918a41324e612728f18831a3082),(417,p 0x19314918a41324e612728f1883122082),(555,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step88576 : Forces 13 101 10 [1,0,0,9,8,4,0,6,7,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step88577 : Forces 13 101 10 [1,0,0,0,8,4,9,6,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step88578 : Forces 13 101 10 [1,0,0,0,8,4,0,6,7,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42718 : Forces 13 101 9 [1,0,0,0,8,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step88573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88574⟩, step88575⟩, step88576⟩, True.intro⟩, True.intro⟩, step88577⟩, True.intro⟩, True.intro⟩, step88578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42719 : Forces 13 101 9 [1,0,0,0,0,4,8,6,7,0,3,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a40a51c99e6922082),(769,p 0x64c52479a4922082),(384,p 0x64a52479648e1882),(770,p 0x59238a1082)] ?_
  decide +kernel

theorem step42720 : Forces 13 101 9 [1,0,0,0,0,4,0,6,7,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step19226 : Forces 13 101 8 [1,0,0,0,0,4,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step42714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42715⟩, step42716⟩, step42717⟩, step42718⟩, True.intro⟩, step42719⟩, True.intro⟩, True.intro⟩, step42720⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
