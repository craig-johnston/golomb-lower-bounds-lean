import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28218 : Forces 13 101 9 [1,5,0,0,0,4,0,2,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60471 : Forces 13 101 10 [1,5,8,0,0,4,0,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step60472 : Forces 13 101 10 [1,5,8,9,0,4,0,2,0,0,7,3] [] Required := by
  refine priced 10002 [(323,p 0x1964c4a0992731118a40c51862883142),(967,p 0x32a94941320e61a3148),(645,p 0x3299294111ce61a2948),(323,p 0x2a992940839c294a)] ?_
  decide +kernel

theorem step60473 : Forces 13 101 10 [1,5,8,0,9,4,0,2,0,0,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step60474 : Forces 13 101 10 [1,5,8,0,0,4,9,2,0,0,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step268547 : Forces 13 101 13 [1,5,8,0,0,4,0,2,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step433986 : Forces 13 101 16 [1,5,8,12,0,4,0,2,9,0,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step433987 : Forces 13 101 16 [1,5,8,12,15,4,0,2,9,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step433988 : Forces 13 101 16 [1,5,8,12,0,4,15,2,9,0,7,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step433989 : Forces 13 101 16 [1,5,8,12,0,4,0,2,9,15,7,3] [] Required := by
  refine collision 1 4 9 12 25 ?_
  decide +kernel

theorem step408395 : Forces 13 101 15 [1,5,8,12,0,4,0,2,9,0,7,3] [] Required := by
  refine splitGap ?_ step433986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433987⟩, True.intro⟩, step433988⟩, True.intro⟩, True.intro⟩, step433989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358017 : Forces 13 101 14 [1,5,8,12,0,4,0,2,9,0,7,3] [] Required := by
  refine advance 0 3 ?_ step408395
  decide +kernel

theorem step268548 : Forces 13 101 13 [1,5,8,12,0,4,0,2,9,0,7,3] [] Required := by
  refine advance 1 3 ?_ step358017
  decide +kernel

theorem step268549 : Forces 13 101 13 [1,5,8,0,12,4,0,2,9,0,7,3] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step268550 : Forces 13 101 13 [1,5,8,0,0,4,12,2,9,0,7,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step268551 : Forces 13 101 13 [1,5,8,0,0,4,0,2,9,12,7,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step180657 : Forces 13 101 12 [1,5,8,0,0,4,0,2,9,0,7,3] [] Required := by
  refine splitGap ?_ step268547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268548⟩, step268549⟩, True.intro⟩, step268550⟩, True.intro⟩, True.intro⟩, step268551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113051 : Forces 13 101 11 [1,5,8,0,0,4,0,2,9,0,7,3] [] Required := by
  refine advance 7 9 ?_ step180657
  decide +kernel

theorem step60475 : Forces 13 101 10 [1,5,8,0,0,4,0,2,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113051
  decide +kernel

theorem step180658 : Forces 13 101 12 [1,5,8,0,0,4,0,2,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step180659 : Forces 13 101 12 [1,5,8,11,0,4,0,2,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step268552 : Forces 13 101 13 [1,5,8,0,11,4,0,2,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step268553 : Forces 13 101 13 [1,5,8,12,11,4,0,2,0,9,7,3] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc)] ?_
  decide +kernel

theorem step268554 : Forces 13 101 13 [1,5,8,0,11,4,12,2,0,9,7,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step268555 : Forces 13 101 13 [1,5,8,0,11,4,0,2,12,9,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step180660 : Forces 13 101 12 [1,5,8,0,11,4,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step268552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268553⟩, True.intro⟩, True.intro⟩, step268554⟩, True.intro⟩, step268555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180661 : Forces 13 101 12 [1,5,8,0,0,4,11,2,0,9,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step180662 : Forces 13 101 12 [1,5,8,0,0,4,0,2,11,9,7,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step113052 : Forces 13 101 11 [1,5,8,0,0,4,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step180658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180659⟩, step180660⟩, True.intro⟩, step180661⟩, True.intro⟩, step180662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60476 : Forces 13 101 10 [1,5,8,0,0,4,0,2,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step113052
  decide +kernel

theorem step28219 : Forces 13 101 9 [1,5,8,0,0,4,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step60471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60472⟩, step60473⟩, True.intro⟩, step60474⟩, True.intro⟩, step60475⟩, step60476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60477 : Forces 13 101 10 [1,5,0,8,0,4,0,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60478 : Forces 13 101 10 [1,5,9,8,0,4,0,2,0,0,7,3] [] Required := by
  refine priced 9999 [(43,p 0x1964c4a0c98731324a41051882884142),(345,p 0x1964c4a0992731118a40c51862883142),(431,p 0x32a94941324e61a3148),(474,p 0x32a94941120e61a3148),(431,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step60479 : Forces 13 101 10 [1,5,0,8,9,4,0,2,0,0,7,3] [] Required := by
  refine priced 9999 [(143,p 0x1964c4a0c94730939441c834618830c2),(571,p 0x1964c4a0a92730839441c834618830c2),(143,p 0x1964c4a0a92730839441c834518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step60480 : Forces 13 101 10 [1,5,0,8,0,4,9,2,0,0,7,3] [] Required := by
  refine priced 10002 [(1667,p 0x1954a4a04a4e252622314824418820c2),(1666,p 0x5294)] ?_
  decide +kernel

theorem step60481 : Forces 13 101 10 [1,5,0,8,0,4,0,2,9,0,7,3] [] Required := by
  refine priced 9997 [(420,p 0x19314918a41528e626414834618830c2),(504,p 0x19314918a41324e61e31482c418820c2),(168,p 0x19294914a41324e61a314824418820c2),(421,p 0x18c6)] ?_
  decide +kernel

theorem step180663 : Forces 13 101 12 [1,5,0,8,0,4,0,2,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180664 : Forces 13 101 12 [1,5,11,8,0,4,0,2,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step180665 : Forces 13 101 12 [1,5,0,8,11,4,0,2,0,9,7,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step268556 : Forces 13 101 13 [1,5,0,8,0,4,11,2,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268557 : Forces 13 101 13 [1,5,12,8,0,4,11,2,0,9,7,3] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step268558 : Forces 13 101 13 [1,5,0,8,12,4,11,2,0,9,7,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step268559 : Forces 13 101 13 [1,5,0,8,0,4,11,2,12,9,7,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step180666 : Forces 13 101 12 [1,5,0,8,0,4,11,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step268556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268557⟩, True.intro⟩, step268558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180667 : Forces 13 101 12 [1,5,0,8,0,4,0,2,11,9,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step113053 : Forces 13 101 11 [1,5,0,8,0,4,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step180663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180664⟩, True.intro⟩, step180665⟩, True.intro⟩, step180666⟩, True.intro⟩, step180667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60482 : Forces 13 101 10 [1,5,0,8,0,4,0,2,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step113053
  decide +kernel

theorem step28220 : Forces 13 101 9 [1,5,0,8,0,4,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step60477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60478⟩, True.intro⟩, step60479⟩, True.intro⟩, step60480⟩, True.intro⟩, step60481⟩, step60482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60483 : Forces 13 101 10 [1,5,0,0,8,4,0,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180668 : Forces 13 101 12 [1,5,9,0,8,4,0,2,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180669 : Forces 13 101 12 [1,5,9,11,8,4,0,2,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step180670 : Forces 13 101 12 [1,5,9,0,8,4,11,2,0,0,7,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step180671 : Forces 13 101 12 [1,5,9,0,8,4,0,2,11,0,7,3] [] Required := by
  refine priced 2 [(1,p 0x14a50839c2108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step358018 : Forces 13 101 14 [1,5,9,0,8,4,0,2,0,11,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step358019 : Forces 13 101 14 [1,5,9,13,8,4,0,2,0,11,7,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step358020 : Forces 13 101 14 [1,5,9,0,8,4,13,2,0,11,7,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step358021 : Forces 13 101 14 [1,5,9,0,8,4,0,2,13,11,7,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step268560 : Forces 13 101 13 [1,5,9,0,8,4,0,2,0,11,7,3] [] Required := by
  refine splitGap ?_ step358018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358019⟩, True.intro⟩, True.intro⟩, step358020⟩, True.intro⟩, step358021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180672 : Forces 13 101 12 [1,5,9,0,8,4,0,2,0,11,7,3] [] Required := by
  refine advance 4 6 ?_ step268560
  decide +kernel

theorem step113054 : Forces 13 101 11 [1,5,9,0,8,4,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step180668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180669⟩, True.intro⟩, True.intro⟩, step180670⟩, True.intro⟩, step180671⟩, step180672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60484 : Forces 13 101 10 [1,5,9,0,8,4,0,2,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113054
  decide +kernel

theorem step60485 : Forces 13 101 10 [1,5,0,9,8,4,0,2,0,0,7,3] [] Required := by
  refine priced 9999 [(143,p 0x1964c4a0c94730939441c834618830c2),(571,p 0x1964c4a0a92730839441c834618830c2),(143,p 0x1964c4a0a92730839441c834518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step60486 : Forces 13 101 10 [1,5,0,0,8,4,9,2,0,0,7,3] [] Required := by
  refine priced 9999 [(294,p 0x1964c4a0624e31261292913c618830c2),(147,p 0xcb25a50252712930d24418820c2),(441,p 0x653252812938b24318818c2),(736,p 0x32992940b1c318818c2),(441,p 0x2e99294091c318818c2)] ?_
  decide +kernel

theorem step60487 : Forces 13 101 10 [1,5,0,0,8,4,0,2,9,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step180673 : Forces 13 101 12 [1,5,0,0,8,4,0,2,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180674 : Forces 13 101 12 [1,5,11,0,8,4,0,2,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step180675 : Forces 13 101 12 [1,5,0,11,8,4,0,2,0,9,7,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step180676 : Forces 13 101 12 [1,5,0,0,8,4,11,2,0,9,7,3] [] Required := by
  refine priced 10003 [(278,p 0x64c4a0624e29261292912c518828c2),(833,p 0x13252812938b1c318818c2),(833,p 0x992940b1c318818c2),(834,p 0x99294091c318818c2)] ?_
  decide +kernel

theorem step180677 : Forces 13 101 12 [1,5,0,0,8,4,0,2,11,9,7,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step113055 : Forces 13 101 11 [1,5,0,0,8,4,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step180673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180674⟩, step180675⟩, True.intro⟩, True.intro⟩, step180676⟩, True.intro⟩, step180677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60488 : Forces 13 101 10 [1,5,0,0,8,4,0,2,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step113055
  decide +kernel

theorem step28221 : Forces 13 101 9 [1,5,0,0,8,4,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step60483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60484⟩, step60485⟩, True.intro⟩, True.intro⟩, step60486⟩, True.intro⟩, step60487⟩, step60488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28222 : Forces 13 101 9 [1,5,0,0,0,4,8,2,0,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step28223 : Forces 13 101 9 [1,5,0,0,0,4,0,2,8,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step60489 : Forces 13 101 10 [1,5,0,0,0,4,0,2,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60490 : Forces 13 101 10 [1,5,9,0,0,4,0,2,0,8,7,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step180678 : Forces 13 101 12 [1,5,0,9,0,4,0,2,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180679 : Forces 13 101 12 [1,5,11,9,0,4,0,2,0,8,7,3] [] Required := by
  refine priced 25 [(1,p 0x192d282641cc3462902946),(1,p 0xb94941120e61a3148),(4,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step180680 : Forces 13 101 12 [1,5,0,9,11,4,0,2,0,8,7,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step180681 : Forces 13 101 12 [1,5,0,9,0,4,11,2,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step180682 : Forces 13 101 12 [1,5,0,9,0,4,0,2,11,8,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step113056 : Forces 13 101 11 [1,5,0,9,0,4,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step180678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180679⟩, True.intro⟩, step180680⟩, True.intro⟩, step180681⟩, True.intro⟩, step180682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60491 : Forces 13 101 10 [1,5,0,9,0,4,0,2,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step113056
  decide +kernel

theorem step180683 : Forces 13 101 12 [1,5,0,0,9,4,0,2,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step268561 : Forces 13 101 13 [1,5,11,0,9,4,0,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step268562 : Forces 13 101 13 [1,5,11,12,9,4,0,2,0,8,7,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0992730839441c8)] ?_
  decide +kernel

theorem step268563 : Forces 13 101 13 [1,5,11,0,9,4,12,2,0,8,7,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step268564 : Forces 13 101 13 [1,5,11,0,9,4,0,2,12,8,7,3] [] Required := by
  refine priced 10000 [(1111,p 0x2241cc1ce51a2106),(1111,p 0x4483982108),(4445,p 0x2108)] ?_
  decide +kernel

theorem step180684 : Forces 13 101 12 [1,5,11,0,9,4,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268562⟩, True.intro⟩, True.intro⟩, step268563⟩, True.intro⟩, step268564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268565 : Forces 13 101 13 [1,5,0,11,9,4,0,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268566 : Forces 13 101 13 [1,5,12,11,9,4,0,2,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step268567 : Forces 13 101 13 [1,5,0,11,9,4,12,2,0,8,7,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step268568 : Forces 13 101 13 [1,5,0,11,9,4,0,2,12,8,7,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step180685 : Forces 13 101 12 [1,5,0,11,9,4,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268567⟩, True.intro⟩, step268568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180686 : Forces 13 101 12 [1,5,0,0,9,4,11,2,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step180687 : Forces 13 101 12 [1,5,0,0,9,4,0,2,11,8,7,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step113057 : Forces 13 101 11 [1,5,0,0,9,4,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step180683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180684⟩, step180685⟩, True.intro⟩, True.intro⟩, step180686⟩, True.intro⟩, step180687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60492 : Forces 13 101 10 [1,5,0,0,9,4,0,2,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step113057
  decide +kernel

theorem step60493 : Forces 13 101 10 [1,5,0,0,0,4,9,2,0,8,7,3] [] Required := by
  refine collision 5 8 9 11 15 ?_
  decide +kernel

theorem step60494 : Forces 13 101 10 [1,5,0,0,0,4,0,2,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28224 : Forces 13 101 9 [1,5,0,0,0,4,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step60489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60490⟩, step60491⟩, step60492⟩, True.intro⟩, step60493⟩, True.intro⟩, step60494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12903 : Forces 13 101 8 [1,5,0,0,0,4,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step28218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28219⟩, step28220⟩, step28221⟩, True.intro⟩, step28222⟩, True.intro⟩, step28223⟩, step28224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2266 : Forces 13 101 6 [1,0,5,0,0,4,0,2,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x1965931282649cc44d1883162882),(834,p 0x1965325282241cc34910830e1882)] ?_
  decide +kernel

theorem step5926 : Forces 13 101 7 [1,0,0,5,0,4,0,2,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc4472905962882),(1,p 0x1965925282641cc3c62904922082),(1,p 0x1965325282239cc34529038e1882)] ?_
  decide +kernel

theorem step5927 : Forces 13 101 7 [1,6,0,5,0,4,0,2,0,0,0,3] [] Required := by
  refine priced 10004 [(556,p 0xcb2c98941728e622414834618830c2),(555,p 0xcb2a94941320e61a314824418820c2),(556,p 0x2e5294),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step5928 : Forces 13 101 7 [1,0,6,5,0,4,0,2,0,0,0,3] [] Required := by
  refine priced 10000 [(222,p 0xcb2c98941728e622414820a31a3082),(445,p 0xcb2c98941324e622394814a3162882),(666,p 0x65954a4a0890730d14a4122082)] ?_
  decide +kernel

theorem step5929 : Forces 13 101 7 [1,0,0,5,6,4,0,2,0,0,0,3] [] Required := by
  refine priced 10002 [(161,p 0xcb2c98941930e618728b3908a24082),(592,p 0xcb2c98941320e610728839069a3082),(725,p 0x192d4a0a1082)] ?_
  decide +kernel

theorem step5930 : Forces 13 101 7 [1,0,0,5,0,4,6,2,0,0,0,3] [] Required := by
  refine priced 10002 [(358,p 0xcb2c98940c49c624c54929089e3882),(144,p 0xcb2c98940c49c5a4c4482906922082),(520,p 0xcb299294062944922082),(349,p 0x192d4a0a1082)] ?_
  decide +kernel

theorem step5931 : Forces 13 101 7 [1,0,0,5,0,4,0,2,6,0,0,3] [] Required := by
  refine priced 10003 [(57,p 0xcb2629231483261cc4c929089a3082),(503,p 0xcb2629231482e51cc4c829069a3082),(28,p 0xcb2629231482649cc3462904922082),(302,p 0xcb2629231482641cc3462904922082),(28,p 0xcb2529229482641cc3462904922082),(1019,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step5932 : Forces 13 101 7 [1,0,0,5,0,4,0,2,0,6,0,3] [] Required := by
  refine priced 10000 [(156,p 0xc98b51931283259cc4482906962882),(469,p 0xc98b51931282a49cc4482906962882),(625,p 0xc98b51529282241cc3462904922082),(625,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step12904 : Forces 13 101 8 [1,0,0,5,0,4,0,2,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step113058 : Forces 13 101 11 [1,7,0,5,0,4,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113059 : Forces 13 101 11 [1,7,10,5,0,4,0,2,0,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x65529282641cc3462902946)] ?_
  decide +kernel

theorem step113060 : Forces 13 101 11 [1,7,0,5,10,4,0,2,0,0,6,3] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step180688 : Forces 13 101 12 [1,7,0,5,0,4,10,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step180689 : Forces 13 101 12 [1,7,11,5,0,4,10,2,0,0,6,3] [] Required := by
  refine collision 2 4 5 8 16 ?_
  decide +kernel

theorem step180690 : Forces 13 101 12 [1,7,0,5,11,4,10,2,0,0,6,3] [] Required := by
  refine collision 3 5 5 8 16 ?_
  decide +kernel

theorem step180691 : Forces 13 101 12 [1,7,0,5,0,4,10,2,11,0,6,3] [] Required := by
  refine priced 9997 [(714,p 0x64c52462902d4722414834518828c2),(357,p 0x325a9229481a314824418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step358022 : Forces 13 101 14 [1,7,0,5,0,4,10,2,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step358023 : Forces 13 101 14 [1,7,13,5,0,4,10,2,0,11,6,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step358024 : Forces 13 101 14 [1,7,0,5,13,4,10,2,0,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step358025 : Forces 13 101 14 [1,7,0,5,0,4,10,2,13,11,6,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step268569 : Forces 13 101 13 [1,7,0,5,0,4,10,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step358022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358023⟩, True.intro⟩, step358024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180692 : Forces 13 101 12 [1,7,0,5,0,4,10,2,0,11,6,3] [] Required := by
  refine advance 6 8 ?_ step268569
  decide +kernel

theorem step113061 : Forces 13 101 11 [1,7,0,5,0,4,10,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180689⟩, True.intro⟩, step180690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180691⟩, step180692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113062 : Forces 13 101 11 [1,7,0,5,0,4,0,2,10,0,6,3] [] Required := by
  refine priced 9997 [(714,p 0x19314918a41524e622414834518828c2),(268,p 0x19314918a41324e61a314824418820c2),(89,p 0x19294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step180693 : Forces 13 101 12 [1,7,0,5,0,4,0,2,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180694 : Forces 13 101 12 [1,7,11,5,0,4,0,2,0,10,6,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step180695 : Forces 13 101 12 [1,7,0,5,11,4,0,2,0,10,6,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step268570 : Forces 13 101 13 [1,7,0,5,0,4,11,2,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268571 : Forces 13 101 13 [1,7,12,5,0,4,11,2,0,10,6,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step268572 : Forces 13 101 13 [1,7,0,5,12,4,11,2,0,10,6,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step268573 : Forces 13 101 13 [1,7,0,5,0,4,11,2,12,10,6,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step180696 : Forces 13 101 12 [1,7,0,5,0,4,11,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step268570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268571⟩, True.intro⟩, step268572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180697 : Forces 13 101 12 [1,7,0,5,0,4,0,2,11,10,6,3] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step113063 : Forces 13 101 11 [1,7,0,5,0,4,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step180693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180694⟩, True.intro⟩, step180695⟩, True.intro⟩, step180696⟩, True.intro⟩, step180697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60495 : Forces 13 101 10 [1,7,0,5,0,4,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step113058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113059⟩, True.intro⟩, step113060⟩, True.intro⟩, step113061⟩, True.intro⟩, step113062⟩, step113063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28225 : Forces 13 101 9 [1,7,0,5,0,4,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60495
  decide +kernel

theorem step12905 : Forces 13 101 8 [1,7,0,5,0,4,0,2,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step28225
  decide +kernel

theorem step12906 : Forces 13 101 8 [1,0,7,5,0,4,0,2,0,0,6,3] [] Required := by
  refine priced 10003 [(667,p 0x32c98941324e622394818a3122082),(1000,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step12907 : Forces 13 101 8 [1,0,0,5,7,4,0,2,0,0,6,3] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c98941120e61072883906962882)] ?_
  decide +kernel

theorem step12908 : Forces 13 101 8 [1,0,0,5,0,4,7,2,0,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12909 : Forces 13 101 8 [1,0,0,5,0,4,0,2,7,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step28226 : Forces 13 101 9 [1,0,0,5,0,4,0,2,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step28227 : Forces 13 101 9 [1,8,0,5,0,4,0,2,0,7,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step28228 : Forces 13 101 9 [1,0,8,5,0,4,0,2,0,7,6,3] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step28229 : Forces 13 101 9 [1,0,0,5,8,4,0,2,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step28230 : Forces 13 101 9 [1,0,0,5,0,4,8,2,0,7,6,3] [] Required := by
  refine priced 10004 [(455,p 0xc98940c49c5a4c44829089a3082),(227,p 0xc98940c49c524c4482906962882),(682,p 0x48a1082)] ?_
  decide +kernel

theorem step28231 : Forces 13 101 9 [1,0,0,5,0,4,0,2,8,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step12910 : Forces 13 101 8 [1,0,0,5,0,4,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step28226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28227⟩, step28228⟩, True.intro⟩, step28229⟩, True.intro⟩, step28230⟩, True.intro⟩, step28231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5933 : Forces 13 101 7 [1,0,0,5,0,4,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step12904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12905⟩, step12906⟩, True.intro⟩, step12907⟩, True.intro⟩, step12908⟩, True.intro⟩, step12909⟩, step12910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2267 : Forces 13 101 6 [1,0,0,5,0,4,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step5926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5927⟩, step5928⟩, True.intro⟩, step5929⟩, True.intro⟩, step5930⟩, True.intro⟩, step5931⟩, step5932⟩, step5933⟩, True.intro⟩
  decide +kernel

theorem step2268 : Forces 13 101 6 [1,0,0,0,5,4,0,2,0,0,0,3] [] Required := by
  refine priced 9999 [(286,p 0x1965931283259cc28e52269a3082),(428,p 0x1965931282a49cc24e52269a3082),(1429,p 0x64a52838a1082)] ?_
  decide +kernel

theorem step2269 : Forces 13 101 6 [1,0,0,0,0,4,5,2,0,0,0,3] [] Required := by
  refine priced 9998 [(236,p 0x19659312818938c498aa68a24082),(433,p 0x19655292814938a4988964922082),(79,p 0x6594c94a069648e1882),(433,p 0x6594c94a069638e1882),(433,p 0x6594c94a069238e1882),(79,p 0x1955325281238e1882)] ?_
  decide +kernel

theorem step2270 : Forces 13 101 6 [1,0,0,0,0,4,0,2,5,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0x1964c524629054939899a69a3082),(769,p 0x1964c52462904c939899a6922082),(129,p 0x1964c52462904c939889a5922082),(128,p 0x1964a52452904c939869a4922082),(641,p 0x316b1238a1082)] ?_
  decide +kernel

end Pure13L101
