import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step139461 : Forces 13 101 11 [1,7,0,0,0,3,0,5,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step216593 : Forces 13 101 12 [1,7,10,0,0,3,0,5,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step309403 : Forces 13 101 13 [1,7,10,11,0,3,0,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step381235 : Forces 13 101 14 [1,7,10,11,12,3,0,5,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step381236 : Forces 13 101 14 [1,7,10,11,12,3,13,5,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step381237 : Forces 13 101 14 [1,7,10,11,12,3,0,5,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step309404 : Forces 13 101 13 [1,7,10,11,12,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step381235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381236⟩, True.intro⟩, True.intro⟩, step381237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309405 : Forces 13 101 13 [1,7,10,11,0,3,12,5,9,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step309406 : Forces 13 101 13 [1,7,10,11,0,3,0,5,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216594 : Forces 13 101 12 [1,7,10,11,0,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step309403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309404⟩, True.intro⟩, step309405⟩, True.intro⟩, True.intro⟩, step309406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216595 : Forces 13 101 12 [1,7,10,0,11,3,0,5,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step216596 : Forces 13 101 12 [1,7,10,0,0,3,11,5,9,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step216597 : Forces 13 101 12 [1,7,10,0,0,3,0,5,9,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step139462 : Forces 13 101 11 [1,7,10,0,0,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step216593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216594⟩, step216595⟩, True.intro⟩, step216596⟩, True.intro⟩, True.intro⟩, step216597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216598 : Forces 13 101 12 [1,7,0,10,0,3,0,5,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309407 : Forces 13 101 13 [1,7,11,10,0,3,0,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step381238 : Forces 13 101 14 [1,7,11,10,12,3,0,5,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step381239 : Forces 13 101 14 [1,7,11,10,12,3,13,5,9,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step381240 : Forces 13 101 14 [1,7,11,10,12,3,0,5,9,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step309408 : Forces 13 101 13 [1,7,11,10,12,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step381238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381239⟩, True.intro⟩, True.intro⟩, step381240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309409 : Forces 13 101 13 [1,7,11,10,0,3,12,5,9,0,4,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step309410 : Forces 13 101 13 [1,7,11,10,0,3,0,5,9,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216599 : Forces 13 101 12 [1,7,11,10,0,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step309407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309408⟩, True.intro⟩, step309409⟩, True.intro⟩, True.intro⟩, step309410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216600 : Forces 13 101 12 [1,7,0,10,11,3,0,5,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step216601 : Forces 13 101 12 [1,7,0,10,0,3,11,5,9,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step216602 : Forces 13 101 12 [1,7,0,10,0,3,0,5,9,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a314824318818c2)] ?_
  decide +kernel

theorem step139463 : Forces 13 101 11 [1,7,0,10,0,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step216598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216599⟩, True.intro⟩, step216600⟩, True.intro⟩, step216601⟩, True.intro⟩, True.intro⟩, step216602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216603 : Forces 13 101 12 [1,7,0,0,10,3,0,5,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step309411 : Forces 13 101 13 [1,7,11,0,10,3,0,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439489 : Forces 13 101 16 [1,7,11,12,10,3,0,5,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439490 : Forces 13 101 16 [1,7,11,12,10,3,15,5,9,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step439491 : Forces 13 101 16 [1,7,11,12,10,3,0,5,9,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step420589 : Forces 13 101 15 [1,7,11,12,10,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step439489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439490⟩, True.intro⟩, True.intro⟩, step439491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381241 : Forces 13 101 14 [1,7,11,12,10,3,0,5,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step420589
  decide +kernel

theorem step309412 : Forces 13 101 13 [1,7,11,12,10,3,0,5,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381241
  decide +kernel

theorem step309413 : Forces 13 101 13 [1,7,11,0,10,3,12,5,9,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step309414 : Forces 13 101 13 [1,7,11,0,10,3,0,5,9,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216604 : Forces 13 101 12 [1,7,11,0,10,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step309411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309412⟩, True.intro⟩, True.intro⟩, step309413⟩, True.intro⟩, True.intro⟩, step309414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309415 : Forces 13 101 13 [1,7,0,11,10,3,0,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step439492 : Forces 13 101 16 [1,7,12,11,10,3,0,5,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439493 : Forces 13 101 16 [1,7,12,11,10,3,15,5,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step439494 : Forces 13 101 16 [1,7,12,11,10,3,0,5,9,15,4,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step420590 : Forces 13 101 15 [1,7,12,11,10,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step439492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439493⟩, True.intro⟩, True.intro⟩, step439494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381242 : Forces 13 101 14 [1,7,12,11,10,3,0,5,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step420590
  decide +kernel

theorem step309416 : Forces 13 101 13 [1,7,12,11,10,3,0,5,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381242
  decide +kernel

theorem step309417 : Forces 13 101 13 [1,7,0,11,10,3,12,5,9,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0x19314918a40a51c528c34618830c2),(323,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step309418 : Forces 13 101 13 [1,7,0,11,10,3,0,5,9,12,4,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step216605 : Forces 13 101 12 [1,7,0,11,10,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step309415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309417⟩, True.intro⟩, True.intro⟩, step309418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216606 : Forces 13 101 12 [1,7,0,0,10,3,11,5,9,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step216607 : Forces 13 101 12 [1,7,0,0,10,3,0,5,9,11,4,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step139464 : Forces 13 101 11 [1,7,0,0,10,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step216603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216604⟩, step216605⟩, True.intro⟩, True.intro⟩, step216606⟩, True.intro⟩, True.intro⟩, step216607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216608 : Forces 13 101 12 [1,7,0,0,0,3,10,5,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step216609 : Forces 13 101 12 [1,7,11,0,0,3,10,5,9,0,4,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step309419 : Forces 13 101 13 [1,7,0,11,0,3,10,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step447258 : Forces 13 101 17 [1,7,12,11,0,3,10,5,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step447259 : Forces 13 101 17 [1,7,12,11,16,3,10,5,9,0,4,2] [] Required := by
  refine collision 3 5 5 9 27 ?_
  decide +kernel

theorem step447260 : Forces 13 101 17 [1,7,12,11,0,3,10,5,9,16,4,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step439495 : Forces 13 101 16 [1,7,12,11,0,3,10,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step447258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420591 : Forces 13 101 15 [1,7,12,11,0,3,10,5,9,0,4,2] [] Required := by
  refine advance 6 8 ?_ step439495
  decide +kernel

theorem step381243 : Forces 13 101 14 [1,7,12,11,0,3,10,5,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step420591
  decide +kernel

theorem step309420 : Forces 13 101 13 [1,7,12,11,0,3,10,5,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step381243
  decide +kernel

theorem step309421 : Forces 13 101 13 [1,7,0,11,12,3,10,5,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step309422 : Forces 13 101 13 [1,7,0,11,0,3,10,5,9,12,4,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step216610 : Forces 13 101 12 [1,7,0,11,0,3,10,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step309419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309420⟩, True.intro⟩, step309421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216611 : Forces 13 101 12 [1,7,0,0,11,3,10,5,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step216612 : Forces 13 101 12 [1,7,0,0,0,3,10,5,9,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step139465 : Forces 13 101 11 [1,7,0,0,0,3,10,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step216608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216609⟩, step216610⟩, step216611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139466 : Forces 13 101 11 [1,7,0,0,0,3,0,5,9,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step79083 : Forces 13 101 10 [1,7,0,0,0,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step139461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139462⟩, step139463⟩, step139464⟩, True.intro⟩, step139465⟩, True.intro⟩, True.intro⟩, step139466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139467 : Forces 13 101 11 [1,7,0,0,0,3,0,5,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step216613 : Forces 13 101 12 [1,7,10,0,0,3,0,5,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step309423 : Forces 13 101 13 [1,7,10,11,0,3,0,5,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step309424 : Forces 13 101 13 [1,7,10,11,12,3,0,5,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step309425 : Forces 13 101 13 [1,7,10,11,0,3,12,5,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step309426 : Forces 13 101 13 [1,7,10,11,0,3,0,5,12,9,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step216614 : Forces 13 101 12 [1,7,10,11,0,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step309423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309424⟩, True.intro⟩, step309425⟩, True.intro⟩, step309426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309427 : Forces 13 101 13 [1,7,10,0,11,3,0,5,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447261 : Forces 13 101 17 [1,7,10,12,11,3,0,5,0,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447262 : Forces 13 101 17 [1,7,10,12,11,3,16,5,0,9,4,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step447263 : Forces 13 101 17 [1,7,10,12,11,3,0,5,16,9,4,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step439496 : Forces 13 101 16 [1,7,10,12,11,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step447261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447262⟩, True.intro⟩, step447263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420592 : Forces 13 101 15 [1,7,10,12,11,3,0,5,0,9,4,2] [] Required := by
  refine advance 9 12 ?_ step439496
  decide +kernel

theorem step381244 : Forces 13 101 14 [1,7,10,12,11,3,0,5,0,9,4,2] [] Required := by
  refine advance 4 6 ?_ step420592
  decide +kernel

theorem step309428 : Forces 13 101 13 [1,7,10,12,11,3,0,5,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step381244
  decide +kernel

theorem step309429 : Forces 13 101 13 [1,7,10,0,11,3,12,5,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step309430 : Forces 13 101 13 [1,7,10,0,11,3,0,5,12,9,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step216615 : Forces 13 101 12 [1,7,10,0,11,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step309427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309428⟩, True.intro⟩, True.intro⟩, step309429⟩, True.intro⟩, step309430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216616 : Forces 13 101 12 [1,7,10,0,0,3,11,5,0,9,4,2] [] Required := by
  refine priced 5 [(1,p 0x5494a06962106),(1,p 0x1325281a2108)] ?_
  decide +kernel

theorem step216617 : Forces 13 101 12 [1,7,10,0,0,3,0,5,11,9,4,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step139468 : Forces 13 101 11 [1,7,10,0,0,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step216613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216614⟩, step216615⟩, True.intro⟩, step216616⟩, True.intro⟩, step216617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216618 : Forces 13 101 12 [1,7,0,10,0,3,0,5,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309431 : Forces 13 101 13 [1,7,11,10,0,3,0,5,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step309432 : Forces 13 101 13 [1,7,11,10,12,3,0,5,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step309433 : Forces 13 101 13 [1,7,11,10,0,3,12,5,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step309434 : Forces 13 101 13 [1,7,11,10,0,3,0,5,12,9,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step216619 : Forces 13 101 12 [1,7,11,10,0,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step309431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309432⟩, True.intro⟩, step309433⟩, True.intro⟩, step309434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309435 : Forces 13 101 13 [1,7,0,10,11,3,0,5,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step447264 : Forces 13 101 17 [1,7,12,10,11,3,0,5,0,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447265 : Forces 13 101 17 [1,7,12,10,11,3,16,5,0,9,4,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step447266 : Forces 13 101 17 [1,7,12,10,11,3,0,5,16,9,4,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step439497 : Forces 13 101 16 [1,7,12,10,11,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step447264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447265⟩, True.intro⟩, step447266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420593 : Forces 13 101 15 [1,7,12,10,11,3,0,5,0,9,4,2] [] Required := by
  refine advance 9 12 ?_ step439497
  decide +kernel

theorem step381245 : Forces 13 101 14 [1,7,12,10,11,3,0,5,0,9,4,2] [] Required := by
  refine advance 4 6 ?_ step420593
  decide +kernel

theorem step309436 : Forces 13 101 13 [1,7,12,10,11,3,0,5,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step381245
  decide +kernel

theorem step309437 : Forces 13 101 13 [1,7,0,10,11,3,12,5,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step309438 : Forces 13 101 13 [1,7,0,10,11,3,0,5,12,9,4,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step216620 : Forces 13 101 12 [1,7,0,10,11,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step309435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309437⟩, True.intro⟩, step309438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309439 : Forces 13 101 13 [1,7,0,10,0,3,11,5,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step309440 : Forces 13 101 13 [1,7,12,10,0,3,11,5,0,9,4,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step309441 : Forces 13 101 13 [1,7,0,10,12,3,11,5,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step309442 : Forces 13 101 13 [1,7,0,10,0,3,11,5,12,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step216621 : Forces 13 101 12 [1,7,0,10,0,3,11,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step309439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309440⟩, True.intro⟩, step309441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216622 : Forces 13 101 12 [1,7,0,10,0,3,0,5,11,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a314824318818c2)] ?_
  decide +kernel

theorem step139469 : Forces 13 101 11 [1,7,0,10,0,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step216618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216619⟩, True.intro⟩, step216620⟩, True.intro⟩, step216621⟩, True.intro⟩, step216622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139470 : Forces 13 101 11 [1,7,0,0,10,3,0,5,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step139471 : Forces 13 101 11 [1,7,0,0,0,3,10,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step139472 : Forces 13 101 11 [1,7,0,0,0,3,0,5,10,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step79084 : Forces 13 101 10 [1,7,0,0,0,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step139467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139468⟩, step139469⟩, step139470⟩, True.intro⟩, step139471⟩, True.intro⟩, step139472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37571 : Forces 13 101 9 [1,0,7,0,0,3,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step139473 : Forces 13 101 11 [1,8,7,0,0,3,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step216623 : Forces 13 101 12 [1,8,7,10,0,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step216624 : Forces 13 101 12 [1,8,7,10,11,3,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(909,p 0x1964c4a0992730839439c8),(455,p 0x65325282241cc)] ?_
  decide +kernel

theorem step216625 : Forces 13 101 12 [1,8,7,10,0,3,11,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step216626 : Forces 13 101 12 [1,8,7,10,0,3,0,5,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step216627 : Forces 13 101 12 [1,8,7,10,0,3,0,5,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step139474 : Forces 13 101 11 [1,8,7,10,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216624⟩, True.intro⟩, step216625⟩, True.intro⟩, step216626⟩, step216627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216628 : Forces 13 101 12 [1,8,7,0,10,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step216629 : Forces 13 101 12 [1,8,7,11,10,3,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(909,p 0x1964c4a0992730839439c8),(455,p 0x65325282241cc)] ?_
  decide +kernel

theorem step216630 : Forces 13 101 12 [1,8,7,0,10,3,11,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step216631 : Forces 13 101 12 [1,8,7,0,10,3,0,5,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step216632 : Forces 13 101 12 [1,8,7,0,10,3,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step139475 : Forces 13 101 11 [1,8,7,0,10,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216629⟩, True.intro⟩, True.intro⟩, step216630⟩, True.intro⟩, step216631⟩, step216632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139476 : Forces 13 101 11 [1,8,7,0,0,3,10,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step139477 : Forces 13 101 11 [1,8,7,0,0,3,0,5,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step139478 : Forces 13 101 11 [1,8,7,0,0,3,0,5,0,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step79085 : Forces 13 101 10 [1,8,7,0,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step139473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139474⟩, step139475⟩, True.intro⟩, step139476⟩, True.intro⟩, step139477⟩, step139478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37572 : Forces 13 101 9 [1,8,7,0,0,3,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step79085
  decide +kernel

theorem step79086 : Forces 13 101 10 [1,0,7,8,0,3,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step216633 : Forces 13 101 12 [1,9,7,8,0,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step216634 : Forces 13 101 12 [1,9,7,8,11,3,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step216635 : Forces 13 101 12 [1,9,7,8,0,3,11,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step216636 : Forces 13 101 12 [1,9,7,8,0,3,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step216637 : Forces 13 101 12 [1,9,7,8,0,3,0,5,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139479 : Forces 13 101 11 [1,9,7,8,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216634⟩, True.intro⟩, step216635⟩, True.intro⟩, step216636⟩, step216637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79087 : Forces 13 101 10 [1,9,7,8,0,3,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139479
  decide +kernel

theorem step79088 : Forces 13 101 10 [1,0,7,8,9,3,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step79089 : Forces 13 101 10 [1,0,7,8,0,3,9,5,0,0,4,2] [] Required := by
  refine priced 3335 [(139,p 0x1964c4a0624e312626414820a31a3082),(382,p 0xca64a5018a50e1882),(104,p 0xaa64a5018a50e1882)] ?_
  decide +kernel

theorem step139480 : Forces 13 101 11 [1,0,7,8,0,3,0,5,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step309443 : Forces 13 101 13 [1,10,7,8,0,3,0,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309444 : Forces 13 101 13 [1,10,7,8,12,3,0,5,9,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step309445 : Forces 13 101 13 [1,10,7,8,0,3,12,5,9,0,4,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step309446 : Forces 13 101 13 [1,10,7,8,0,3,0,5,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216638 : Forces 13 101 12 [1,10,7,8,0,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step309443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309444⟩, True.intro⟩, step309445⟩, True.intro⟩, True.intro⟩, step309446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139481 : Forces 13 101 11 [1,10,7,8,0,3,0,5,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step216638
  decide +kernel

theorem step139482 : Forces 13 101 11 [1,0,7,8,10,3,0,5,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step139483 : Forces 13 101 11 [1,0,7,8,0,3,10,5,9,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step139484 : Forces 13 101 11 [1,0,7,8,0,3,0,5,9,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step79090 : Forces 13 101 10 [1,0,7,8,0,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step139480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139481⟩, True.intro⟩, True.intro⟩, step139482⟩, True.intro⟩, step139483⟩, True.intro⟩, True.intro⟩, step139484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79091 : Forces 13 101 10 [1,0,7,8,0,3,0,5,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step37573 : Forces 13 101 9 [1,0,7,8,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step79086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79087⟩, True.intro⟩, True.intro⟩, step79088⟩, True.intro⟩, step79089⟩, True.intro⟩, step79090⟩, step79091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79092 : Forces 13 101 10 [1,0,7,0,8,3,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step309447 : Forces 13 101 13 [1,9,7,0,8,3,0,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step309448 : Forces 13 101 13 [1,9,7,12,8,3,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step309449 : Forces 13 101 13 [1,9,7,0,8,3,12,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step309450 : Forces 13 101 13 [1,9,7,0,8,3,0,5,12,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step309451 : Forces 13 101 13 [1,9,7,0,8,3,0,5,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216639 : Forces 13 101 12 [1,9,7,0,8,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step309447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309448⟩, True.intro⟩, True.intro⟩, step309449⟩, True.intro⟩, step309450⟩, step309451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139485 : Forces 13 101 11 [1,9,7,0,8,3,0,5,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step216639
  decide +kernel

theorem step79093 : Forces 13 101 10 [1,9,7,0,8,3,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139485
  decide +kernel

theorem step79094 : Forces 13 101 10 [1,0,7,9,8,3,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step79095 : Forces 13 101 10 [1,0,7,0,8,3,9,5,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step79096 : Forces 13 101 10 [1,0,7,0,8,3,0,5,9,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e612728d1883162882),(555,p 0x19314918a41324e612728d1883122082),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step139486 : Forces 13 101 11 [1,0,7,0,8,3,0,5,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step139487 : Forces 13 101 11 [1,10,7,0,8,3,0,5,0,9,4,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step139488 : Forces 13 101 11 [1,0,7,10,8,3,0,5,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step139489 : Forces 13 101 11 [1,0,7,0,8,3,10,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step139490 : Forces 13 101 11 [1,0,7,0,8,3,0,5,10,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step79097 : Forces 13 101 10 [1,0,7,0,8,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step139486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139487⟩, True.intro⟩, step139488⟩, True.intro⟩, True.intro⟩, step139489⟩, True.intro⟩, step139490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37574 : Forces 13 101 9 [1,0,7,0,8,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step79092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79093⟩, True.intro⟩, step79094⟩, True.intro⟩, True.intro⟩, step79095⟩, True.intro⟩, step79096⟩, step79097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37575 : Forces 13 101 9 [1,0,7,0,0,3,8,5,0,0,4,2] [] Required := by
  refine priced 10005 [(417,p 0x32c98940c49c624c4d120831a3082),(833,p 0xca64a5034910830e1882),(625,p 0xba64a5034910830e1882)] ?_
  decide +kernel

theorem step79098 : Forces 13 101 10 [1,0,7,0,0,3,0,5,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step216640 : Forces 13 101 12 [1,9,7,0,0,3,0,5,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step309452 : Forces 13 101 13 [1,9,7,11,0,3,0,5,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309453 : Forces 13 101 13 [1,9,7,11,12,3,0,5,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step309454 : Forces 13 101 13 [1,9,7,11,0,3,12,5,8,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step309455 : Forces 13 101 13 [1,9,7,11,0,3,0,5,8,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step216641 : Forces 13 101 12 [1,9,7,11,0,3,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step309452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309453⟩, True.intro⟩, step309454⟩, True.intro⟩, True.intro⟩, step309455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309456 : Forces 13 101 13 [1,9,7,0,11,3,0,5,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step309457 : Forces 13 101 13 [1,9,7,12,11,3,0,5,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step309458 : Forces 13 101 13 [1,9,7,0,11,3,12,5,8,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step309459 : Forces 13 101 13 [1,9,7,0,11,3,0,5,8,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216642 : Forces 13 101 12 [1,9,7,0,11,3,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step309456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309457⟩, True.intro⟩, True.intro⟩, step309458⟩, True.intro⟩, True.intro⟩, step309459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216643 : Forces 13 101 12 [1,9,7,0,0,3,11,5,8,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step216644 : Forces 13 101 12 [1,9,7,0,0,3,0,5,8,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139491 : Forces 13 101 11 [1,9,7,0,0,3,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step216640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216641⟩, step216642⟩, True.intro⟩, step216643⟩, True.intro⟩, True.intro⟩, step216644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79099 : Forces 13 101 10 [1,9,7,0,0,3,0,5,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139491
  decide +kernel

theorem step139492 : Forces 13 101 11 [1,0,7,9,0,3,0,5,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step309460 : Forces 13 101 13 [1,10,7,9,0,3,0,5,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309461 : Forces 13 101 13 [1,10,7,9,12,3,0,5,8,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520a94730939439c8),(323,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step309462 : Forces 13 101 13 [1,10,7,9,0,3,12,5,8,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step309463 : Forces 13 101 13 [1,10,7,9,0,3,0,5,8,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216645 : Forces 13 101 12 [1,10,7,9,0,3,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step309460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309461⟩, True.intro⟩, step309462⟩, True.intro⟩, True.intro⟩, step309463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139493 : Forces 13 101 11 [1,10,7,9,0,3,0,5,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step216645
  decide +kernel

theorem step139494 : Forces 13 101 11 [1,0,7,9,10,3,0,5,8,0,4,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step139495 : Forces 13 101 11 [1,0,7,9,0,3,10,5,8,0,4,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step139496 : Forces 13 101 11 [1,0,7,9,0,3,0,5,8,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step79100 : Forces 13 101 10 [1,0,7,9,0,3,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step139492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139493⟩, True.intro⟩, True.intro⟩, step139494⟩, True.intro⟩, step139495⟩, True.intro⟩, True.intro⟩, step139496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79101 : Forces 13 101 10 [1,0,7,0,9,3,0,5,8,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e612728d1883162882),(555,p 0x19314918a41324e612728d1883122082),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step79102 : Forces 13 101 10 [1,0,7,0,0,3,9,5,8,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x19314918a40c51c628c55320831e3882),(252,p 0x19314918a40c51c628c4d120831a3082),(1263,p 0x629434910830e1882),(303,p 0x10840a1082)] ?_
  decide +kernel

theorem step79103 : Forces 13 101 10 [1,0,7,0,0,3,0,5,8,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step37576 : Forces 13 101 9 [1,0,7,0,0,3,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step79098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79099⟩, True.intro⟩, step79100⟩, step79101⟩, True.intro⟩, step79102⟩, True.intro⟩, True.intro⟩, step79103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79104 : Forces 13 101 10 [1,0,7,0,0,3,0,5,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step216646 : Forces 13 101 12 [1,9,7,0,0,3,0,5,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step381246 : Forces 13 101 14 [1,9,7,11,0,3,0,5,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step381247 : Forces 13 101 14 [1,9,7,11,13,3,0,5,0,8,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step381248 : Forces 13 101 14 [1,9,7,11,0,3,13,5,0,8,4,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step381249 : Forces 13 101 14 [1,9,7,11,0,3,0,5,13,8,4,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step309464 : Forces 13 101 13 [1,9,7,11,0,3,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step381246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381247⟩, True.intro⟩, step381248⟩, True.intro⟩, step381249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216647 : Forces 13 101 12 [1,9,7,11,0,3,0,5,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step309464
  decide +kernel

theorem step216648 : Forces 13 101 12 [1,9,7,0,11,3,0,5,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step216649 : Forces 13 101 12 [1,9,7,0,0,3,11,5,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step216650 : Forces 13 101 12 [1,9,7,0,0,3,0,5,11,8,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step139497 : Forces 13 101 11 [1,9,7,0,0,3,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step216646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216647⟩, step216648⟩, True.intro⟩, step216649⟩, True.intro⟩, step216650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79105 : Forces 13 101 10 [1,9,7,0,0,3,0,5,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step139497
  decide +kernel

theorem step139498 : Forces 13 101 11 [1,0,7,9,0,3,0,5,0,8,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step381250 : Forces 13 101 14 [1,10,7,9,0,3,0,5,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step381251 : Forces 13 101 14 [1,10,7,9,13,3,0,5,0,8,4,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step381252 : Forces 13 101 14 [1,10,7,9,0,3,13,5,0,8,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step381253 : Forces 13 101 14 [1,10,7,9,0,3,0,5,13,8,4,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step309465 : Forces 13 101 13 [1,10,7,9,0,3,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step381250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381251⟩, True.intro⟩, step381252⟩, True.intro⟩, step381253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216651 : Forces 13 101 12 [1,10,7,9,0,3,0,5,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step309465
  decide +kernel

theorem step139499 : Forces 13 101 11 [1,10,7,9,0,3,0,5,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step216651
  decide +kernel

theorem step139500 : Forces 13 101 11 [1,0,7,9,10,3,0,5,0,8,4,2] [] Required := by
  refine priced 10001 [(335,p 0x3262504c939841ca20e41a3082),(439,p 0x1931282649cc20e5122082),(105,p 0x1931282241cc20e5122082),(167,p 0xa92941120e6122082),(460,p 0x992941120e60e1882),(272,p 0xa1082)] ?_
  decide +kernel

theorem step139501 : Forces 13 101 11 [1,0,7,9,0,3,10,5,0,8,4,2] [] Required := by
  refine priced 10003 [(349,p 0x64c4a0624e312626414820a31a3082),(814,p 0xa92940d14a40e1882),(814,p 0x264a5018a50e1882)] ?_
  decide +kernel

theorem step139502 : Forces 13 101 11 [1,0,7,9,0,3,0,5,10,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step79106 : Forces 13 101 10 [1,0,7,9,0,3,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step139498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139499⟩, True.intro⟩, True.intro⟩, step139500⟩, True.intro⟩, step139501⟩, True.intro⟩, step139502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79107 : Forces 13 101 10 [1,0,7,0,9,3,0,5,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step79108 : Forces 13 101 10 [1,0,7,0,0,3,9,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step79109 : Forces 13 101 10 [1,0,7,0,0,3,0,5,9,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step37577 : Forces 13 101 9 [1,0,7,0,0,3,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step79104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79105⟩, True.intro⟩, step79106⟩, step79107⟩, True.intro⟩, step79108⟩, True.intro⟩, step79109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16884 : Forces 13 101 8 [1,0,7,0,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step37571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37572⟩, True.intro⟩, step37573⟩, step37574⟩, True.intro⟩, step37575⟩, True.intro⟩, step37576⟩, step37577⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
