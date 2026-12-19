import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45592 : Forces 13 101 9 [2,1,0,0,0,0,0,7,6,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step45593 : Forces 13 101 9 [2,1,8,0,0,0,0,7,6,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157393 : Forces 13 101 11 [2,1,0,8,0,0,0,7,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step157394 : Forces 13 101 11 [2,1,10,8,0,0,0,7,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step157395 : Forces 13 101 11 [2,1,0,8,10,0,0,7,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step240138 : Forces 13 101 12 [2,1,0,8,0,10,0,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240139 : Forces 13 101 12 [2,1,11,8,0,10,0,7,6,0,5,4] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step240140 : Forces 13 101 12 [2,1,0,8,11,10,0,7,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step335589 : Forces 13 101 13 [2,1,0,8,0,10,11,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335590 : Forces 13 101 13 [2,1,12,8,0,10,11,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step429509 : Forces 13 101 15 [2,1,0,8,12,10,11,7,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429510 : Forces 13 101 15 [2,1,14,8,12,10,11,7,6,0,5,4] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step429511 : Forces 13 101 15 [2,1,0,8,12,10,11,7,6,14,5,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step397042 : Forces 13 101 14 [2,1,0,8,12,10,11,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step429509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335591 : Forces 13 101 13 [2,1,0,8,12,10,11,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step397042
  decide +kernel

theorem step335592 : Forces 13 101 13 [2,1,0,8,0,10,11,7,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step240141 : Forces 13 101 12 [2,1,0,8,0,10,11,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step335589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335590⟩, True.intro⟩, step335591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240142 : Forces 13 101 12 [2,1,0,8,0,10,0,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157396 : Forces 13 101 11 [2,1,0,8,0,10,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step240138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240139⟩, True.intro⟩, step240140⟩, True.intro⟩, step240141⟩, True.intro⟩, True.intro⟩, step240142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240143 : Forces 13 101 12 [2,1,0,8,0,0,10,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step240144 : Forces 13 101 12 [2,1,11,8,0,0,10,7,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4133c62902946),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step240145 : Forces 13 101 12 [2,1,0,8,11,0,10,7,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step335593 : Forces 13 101 13 [2,1,0,8,0,11,10,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335594 : Forces 13 101 13 [2,1,12,8,0,11,10,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335595 : Forces 13 101 13 [2,1,0,8,12,11,10,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step335596 : Forces 13 101 13 [2,1,0,8,0,11,10,7,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step240146 : Forces 13 101 12 [2,1,0,8,0,11,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step335593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335594⟩, True.intro⟩, step335595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240147 : Forces 13 101 12 [2,1,0,8,0,0,10,7,6,11,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157397 : Forces 13 101 11 [2,1,0,8,0,0,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step240143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240144⟩, True.intro⟩, step240145⟩, step240146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157398 : Forces 13 101 11 [2,1,0,8,0,0,0,7,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step93748 : Forces 13 101 10 [2,1,0,8,0,0,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step157393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157394⟩, True.intro⟩, step157395⟩, step157396⟩, step157397⟩, True.intro⟩, True.intro⟩, step157398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45594 : Forces 13 101 9 [2,1,0,8,0,0,0,7,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93748
  decide +kernel

theorem step157399 : Forces 13 101 11 [2,1,0,0,8,0,0,7,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step157400 : Forces 13 101 11 [2,1,10,0,8,0,0,7,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step157401 : Forces 13 101 11 [2,1,0,10,8,0,0,7,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step240148 : Forces 13 101 12 [2,1,0,0,8,10,0,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240149 : Forces 13 101 12 [2,1,11,0,8,10,0,7,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839468a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step240150 : Forces 13 101 12 [2,1,0,11,8,10,0,7,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step240151 : Forces 13 101 12 [2,1,0,0,8,10,11,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step240152 : Forces 13 101 12 [2,1,0,0,8,10,0,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157402 : Forces 13 101 11 [2,1,0,0,8,10,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step240148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240149⟩, step240150⟩, True.intro⟩, True.intro⟩, step240151⟩, True.intro⟩, True.intro⟩, step240152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157403 : Forces 13 101 11 [2,1,0,0,8,0,10,7,6,0,5,4] [] Required := by
  refine priced 10000 [(667,p 0x19314918a40a51c992628f2c518828c2),(333,p 0x19314918a40a51c992628d2c518828c2),(333,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step157404 : Forces 13 101 11 [2,1,0,0,8,0,0,7,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step93749 : Forces 13 101 10 [2,1,0,0,8,0,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step157399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157400⟩, step157401⟩, True.intro⟩, step157402⟩, step157403⟩, True.intro⟩, True.intro⟩, step157404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45595 : Forces 13 101 9 [2,1,0,0,8,0,0,7,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93749
  decide +kernel

theorem step157405 : Forces 13 101 11 [2,1,0,0,0,8,0,7,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157406 : Forces 13 101 11 [2,1,10,0,0,8,0,7,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step240153 : Forces 13 101 12 [2,1,0,10,0,8,0,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240154 : Forces 13 101 12 [2,1,11,10,0,8,0,7,6,0,5,4] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step335597 : Forces 13 101 13 [2,1,0,10,11,8,0,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335598 : Forces 13 101 13 [2,1,12,10,11,8,0,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335599 : Forces 13 101 13 [2,1,0,10,11,8,12,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step335600 : Forces 13 101 13 [2,1,0,10,11,8,0,7,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step240155 : Forces 13 101 12 [2,1,0,10,11,8,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step335597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335599⟩, True.intro⟩, True.intro⟩, step335600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335601 : Forces 13 101 13 [2,1,0,10,0,8,11,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335602 : Forces 13 101 13 [2,1,12,10,0,8,11,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step429512 : Forces 13 101 15 [2,1,0,10,12,8,11,7,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429513 : Forces 13 101 15 [2,1,14,10,12,8,11,7,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step429514 : Forces 13 101 15 [2,1,0,10,12,8,11,7,6,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step397043 : Forces 13 101 14 [2,1,0,10,12,8,11,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step429512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335603 : Forces 13 101 13 [2,1,0,10,12,8,11,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step397043
  decide +kernel

theorem step335604 : Forces 13 101 13 [2,1,0,10,0,8,11,7,6,12,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step240156 : Forces 13 101 12 [2,1,0,10,0,8,11,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step335601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335602⟩, True.intro⟩, step335603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240157 : Forces 13 101 12 [2,1,0,10,0,8,0,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157407 : Forces 13 101 11 [2,1,0,10,0,8,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step240153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240154⟩, True.intro⟩, step240155⟩, True.intro⟩, step240156⟩, True.intro⟩, True.intro⟩, step240157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240158 : Forces 13 101 12 [2,1,0,0,10,8,0,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240159 : Forces 13 101 12 [2,1,11,0,10,8,0,7,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839468a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step335605 : Forces 13 101 13 [2,1,0,11,10,8,0,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335606 : Forces 13 101 13 [2,1,12,11,10,8,0,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step429515 : Forces 13 101 15 [2,1,0,11,10,8,12,7,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429516 : Forces 13 101 15 [2,1,14,11,10,8,12,7,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step429517 : Forces 13 101 15 [2,1,0,11,10,8,12,7,6,14,5,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step397044 : Forces 13 101 14 [2,1,0,11,10,8,12,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step429515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335607 : Forces 13 101 13 [2,1,0,11,10,8,12,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step397044
  decide +kernel

theorem step335608 : Forces 13 101 13 [2,1,0,11,10,8,0,7,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step240160 : Forces 13 101 12 [2,1,0,11,10,8,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step335605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335607⟩, True.intro⟩, True.intro⟩, step335608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240161 : Forces 13 101 12 [2,1,0,0,10,8,11,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step240162 : Forces 13 101 12 [2,1,0,0,10,8,0,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157408 : Forces 13 101 11 [2,1,0,0,10,8,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step240158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240159⟩, step240160⟩, True.intro⟩, True.intro⟩, step240161⟩, True.intro⟩, True.intro⟩, step240162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240163 : Forces 13 101 12 [2,1,0,0,0,8,10,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step240164 : Forces 13 101 12 [2,1,11,0,0,8,10,7,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68a41842082102),(2,p 0x162108)] ?_
  decide +kernel

theorem step335609 : Forces 13 101 13 [2,1,0,11,0,8,10,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335610 : Forces 13 101 13 [2,1,12,11,0,8,10,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335611 : Forces 13 101 13 [2,1,0,11,12,8,10,7,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step335612 : Forces 13 101 13 [2,1,0,11,0,8,10,7,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step240165 : Forces 13 101 12 [2,1,0,11,0,8,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step335609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335610⟩, True.intro⟩, step335611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335613 : Forces 13 101 13 [2,1,0,0,11,8,10,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335614 : Forces 13 101 13 [2,1,12,0,11,8,10,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335615 : Forces 13 101 13 [2,1,0,12,11,8,10,7,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step335616 : Forces 13 101 13 [2,1,0,0,11,8,10,7,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step240166 : Forces 13 101 12 [2,1,0,0,11,8,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step335613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335614⟩, step335615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240167 : Forces 13 101 12 [2,1,0,0,0,8,10,7,6,11,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157409 : Forces 13 101 11 [2,1,0,0,0,8,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step240163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240164⟩, step240165⟩, step240166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157410 : Forces 13 101 11 [2,1,0,0,0,8,0,7,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93750 : Forces 13 101 10 [2,1,0,0,0,8,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step157405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157406⟩, step157407⟩, step157408⟩, True.intro⟩, step157409⟩, True.intro⟩, True.intro⟩, step157410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45596 : Forces 13 101 9 [2,1,0,0,0,8,0,7,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93750
  decide +kernel

theorem step157411 : Forces 13 101 11 [2,1,0,0,0,0,8,7,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step157412 : Forces 13 101 11 [2,1,10,0,0,0,8,7,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step240168 : Forces 13 101 12 [2,1,0,10,0,0,8,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step240169 : Forces 13 101 12 [2,1,11,10,0,0,8,7,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step240170 : Forces 13 101 12 [2,1,0,10,11,0,8,7,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step335617 : Forces 13 101 13 [2,1,0,10,0,11,8,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335618 : Forces 13 101 13 [2,1,12,10,0,11,8,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335619 : Forces 13 101 13 [2,1,0,10,12,11,8,7,6,0,5,4] [] Required := by
  refine priced 10000 [(1000,p 0xc98a48c520528e2c518828c2),(333,p 0x1c318818c2)] ?_
  decide +kernel

theorem step335620 : Forces 13 101 13 [2,1,0,10,0,11,8,7,6,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step240171 : Forces 13 101 12 [2,1,0,10,0,11,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step335617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335618⟩, True.intro⟩, step335619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240172 : Forces 13 101 12 [2,1,0,10,0,0,8,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157413 : Forces 13 101 11 [2,1,0,10,0,0,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step240168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240169⟩, True.intro⟩, step240170⟩, step240171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157414 : Forces 13 101 11 [2,1,0,0,10,0,8,7,6,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x19314918a40c51c992629134618828c2),(714,p 0x19314918a40b51c992628f2c518828c2),(536,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step240173 : Forces 13 101 12 [2,1,0,0,0,10,8,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step240174 : Forces 13 101 12 [2,1,11,0,0,10,8,7,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68a41842082102),(2,p 0x162108)] ?_
  decide +kernel

theorem step335621 : Forces 13 101 13 [2,1,0,11,0,10,8,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335622 : Forces 13 101 13 [2,1,12,11,0,10,8,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335623 : Forces 13 101 13 [2,1,0,11,12,10,8,7,6,0,5,4] [] Required := by
  refine priced 10000 [(1000,p 0xc98a48c520528e2c518828c2),(333,p 0x1c318818c2)] ?_
  decide +kernel

theorem step335624 : Forces 13 101 13 [2,1,0,11,0,10,8,7,6,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step240175 : Forces 13 101 12 [2,1,0,11,0,10,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step335621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335622⟩, True.intro⟩, step335623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240176 : Forces 13 101 12 [2,1,0,0,11,10,8,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step240177 : Forces 13 101 12 [2,1,0,0,0,10,8,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step157415 : Forces 13 101 11 [2,1,0,0,0,10,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step240173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240174⟩, step240175⟩, step240176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157416 : Forces 13 101 11 [2,1,0,0,0,0,8,7,6,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step93751 : Forces 13 101 10 [2,1,0,0,0,0,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step157411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157412⟩, step157413⟩, step157414⟩, step157415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45597 : Forces 13 101 9 [2,1,0,0,0,0,8,7,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93751
  decide +kernel

theorem step45598 : Forces 13 101 9 [2,1,0,0,0,0,0,7,6,8,5,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step20078 : Forces 13 101 8 [2,1,0,0,0,0,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step45592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45593⟩, step45594⟩, step45595⟩, step45596⟩, step45597⟩, True.intro⟩, True.intro⟩, step45598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20079 : Forces 13 101 8 [2,1,0,0,0,0,0,0,6,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step20080 : Forces 13 101 8 [2,1,0,0,0,0,0,0,0,6,5,4] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f2c518828c2),(1,p 0x6534d13cd24418820c2),(1,p 0x4d344f34b1c318818c2)] ?_
  decide +kernel

theorem step20081 : Forces 13 101 8 [2,1,7,0,0,0,0,0,0,6,5,4] [] Required := by
  refine priced 10001 [(1667,p 0x194d13cd14a40841842082102),(1666,p 0x9a279a294a),(3334,p 0x2279a294a)] ?_
  decide +kernel

theorem step45599 : Forces 13 101 9 [2,1,0,7,0,0,0,0,0,6,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step45600 : Forces 13 101 9 [2,1,8,7,0,0,0,0,0,6,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step45601 : Forces 13 101 9 [2,1,0,7,8,0,0,0,0,6,5,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step45602 : Forces 13 101 9 [2,1,0,7,0,8,0,0,0,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step157417 : Forces 13 101 11 [2,1,0,7,0,0,8,0,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step157418 : Forces 13 101 11 [2,1,10,7,0,0,8,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step335625 : Forces 13 101 13 [2,1,0,7,10,0,8,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step335626 : Forces 13 101 13 [2,1,12,7,10,0,8,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397045 : Forces 13 101 14 [2,1,0,7,10,12,8,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step397046 : Forces 13 101 14 [2,1,13,7,10,12,8,0,0,6,5,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step429518 : Forces 13 101 15 [2,1,0,7,10,12,8,13,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429519 : Forces 13 101 15 [2,1,14,7,10,12,8,13,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429520 : Forces 13 101 15 [2,1,0,7,10,12,8,13,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step397047 : Forces 13 101 14 [2,1,0,7,10,12,8,13,0,6,5,4] [] Required := by
  refine splitGap ?_ step429518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397048 : Forces 13 101 14 [2,1,0,7,10,12,8,0,13,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x26420e24418820c2)] ?_
  decide +kernel

theorem step335627 : Forces 13 101 13 [2,1,0,7,10,12,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step397045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397047⟩, step397048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397049 : Forces 13 101 14 [2,1,0,7,10,0,8,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397050 : Forces 13 101 14 [2,1,13,7,10,0,8,12,0,6,5,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step429521 : Forces 13 101 15 [2,1,0,7,10,13,8,12,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429522 : Forces 13 101 15 [2,1,14,7,10,13,8,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429523 : Forces 13 101 15 [2,1,0,7,10,13,8,12,14,6,5,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step397051 : Forces 13 101 14 [2,1,0,7,10,13,8,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step429521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397052 : Forces 13 101 14 [2,1,0,7,10,0,8,12,13,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step335628 : Forces 13 101 13 [2,1,0,7,10,0,8,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step397049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397050⟩, True.intro⟩, True.intro⟩, step397051⟩, True.intro⟩, True.intro⟩, step397052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335629 : Forces 13 101 13 [2,1,0,7,10,0,8,0,12,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1321071e318a24418820c2),(5000,p 0x8420318c)] ?_
  decide +kernel

theorem step240178 : Forces 13 101 12 [2,1,0,7,10,0,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step335625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335626⟩, True.intro⟩, True.intro⟩, step335627⟩, True.intro⟩, step335628⟩, step335629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157419 : Forces 13 101 11 [2,1,0,7,10,0,8,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240178
  decide +kernel

theorem step335630 : Forces 13 101 13 [2,1,0,7,0,10,8,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step335631 : Forces 13 101 13 [2,1,12,7,0,10,8,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397053 : Forces 13 101 14 [2,1,0,7,12,10,8,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step397054 : Forces 13 101 14 [2,1,13,7,12,10,8,0,0,6,5,4] [] Required := by
  refine priced 2 [(1,p 0xa4a4420e)] ?_
  decide +kernel

theorem step429524 : Forces 13 101 15 [2,1,0,7,12,10,8,13,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429525 : Forces 13 101 15 [2,1,14,7,12,10,8,13,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429526 : Forces 13 101 15 [2,1,0,7,12,10,8,13,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step397055 : Forces 13 101 14 [2,1,0,7,12,10,8,13,0,6,5,4] [] Required := by
  refine splitGap ?_ step429524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397056 : Forces 13 101 14 [2,1,0,7,12,10,8,0,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step335632 : Forces 13 101 13 [2,1,0,7,12,10,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step397053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397055⟩, step397056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397057 : Forces 13 101 14 [2,1,0,7,0,10,8,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step397058 : Forces 13 101 14 [2,1,13,7,0,10,8,12,0,6,5,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step397059 : Forces 13 101 14 [2,1,0,7,13,10,8,12,0,6,5,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step397060 : Forces 13 101 14 [2,1,0,7,0,10,8,12,13,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step335633 : Forces 13 101 13 [2,1,0,7,0,10,8,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step397057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397058⟩, True.intro⟩, step397059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335634 : Forces 13 101 13 [2,1,0,7,0,10,8,0,12,6,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step240179 : Forces 13 101 12 [2,1,0,7,0,10,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step335630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335631⟩, True.intro⟩, step335632⟩, True.intro⟩, True.intro⟩, step335633⟩, step335634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157420 : Forces 13 101 11 [2,1,0,7,0,10,8,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240179
  decide +kernel

theorem step335635 : Forces 13 101 13 [2,1,0,7,0,0,8,10,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step335636 : Forces 13 101 13 [2,1,12,7,0,0,8,10,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397061 : Forces 13 101 14 [2,1,0,7,12,0,8,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397062 : Forces 13 101 14 [2,1,13,7,12,0,8,10,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x29291e318a)] ?_
  decide +kernel

theorem step429527 : Forces 13 101 15 [2,1,0,7,12,13,8,10,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429528 : Forces 13 101 15 [2,1,14,7,12,13,8,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429529 : Forces 13 101 15 [2,1,0,7,12,13,8,10,14,6,5,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step397063 : Forces 13 101 14 [2,1,0,7,12,13,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step429527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397064 : Forces 13 101 14 [2,1,0,7,12,0,8,10,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step335637 : Forces 13 101 13 [2,1,0,7,12,0,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step397061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397062⟩, True.intro⟩, True.intro⟩, step397063⟩, True.intro⟩, True.intro⟩, step397064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397065 : Forces 13 101 14 [2,1,0,7,0,12,8,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step397066 : Forces 13 101 14 [2,1,13,7,0,12,8,10,0,6,5,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step397067 : Forces 13 101 14 [2,1,0,7,13,12,8,10,0,6,5,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step397068 : Forces 13 101 14 [2,1,0,7,0,12,8,10,13,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step335638 : Forces 13 101 13 [2,1,0,7,0,12,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step397065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397066⟩, True.intro⟩, step397067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335639 : Forces 13 101 13 [2,1,0,7,0,0,8,10,12,6,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step240180 : Forces 13 101 12 [2,1,0,7,0,0,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step335635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335636⟩, True.intro⟩, step335637⟩, step335638⟩, True.intro⟩, True.intro⟩, step335639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157421 : Forces 13 101 11 [2,1,0,7,0,0,8,10,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240180
  decide +kernel

theorem step157422 : Forces 13 101 11 [2,1,0,7,0,0,8,0,10,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c79e314824418820c2),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step93752 : Forces 13 101 10 [2,1,0,7,0,0,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step157417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157418⟩, True.intro⟩, step157419⟩, step157420⟩, True.intro⟩, step157421⟩, step157422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45603 : Forces 13 101 9 [2,1,0,7,0,0,8,0,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step93752
  decide +kernel

theorem step157423 : Forces 13 101 11 [2,1,0,7,0,0,0,8,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step157424 : Forces 13 101 11 [2,1,10,7,0,0,0,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step157425 : Forces 13 101 11 [2,1,0,7,10,0,0,8,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step157426 : Forces 13 101 11 [2,1,0,7,0,10,0,8,0,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step335640 : Forces 13 101 13 [2,1,0,7,0,0,10,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step335641 : Forces 13 101 13 [2,1,12,7,0,0,10,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397069 : Forces 13 101 14 [2,1,0,7,12,0,10,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397070 : Forces 13 101 14 [2,1,13,7,12,0,10,8,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x29291e318a)] ?_
  decide +kernel

theorem step429530 : Forces 13 101 15 [2,1,0,7,12,13,10,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429531 : Forces 13 101 15 [2,1,14,7,12,13,10,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429532 : Forces 13 101 15 [2,1,0,7,12,13,10,8,14,6,5,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step397071 : Forces 13 101 14 [2,1,0,7,12,13,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step429530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397072 : Forces 13 101 14 [2,1,0,7,12,0,10,8,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step335642 : Forces 13 101 13 [2,1,0,7,12,0,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step397069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397070⟩, True.intro⟩, True.intro⟩, step397071⟩, True.intro⟩, True.intro⟩, step397072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397073 : Forces 13 101 14 [2,1,0,7,0,12,10,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step397074 : Forces 13 101 14 [2,1,13,7,0,12,10,8,0,6,5,4] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step429533 : Forces 13 101 15 [2,1,0,7,13,12,10,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429534 : Forces 13 101 15 [2,1,14,7,13,12,10,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429535 : Forces 13 101 15 [2,1,0,7,13,12,10,8,14,6,5,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step397075 : Forces 13 101 14 [2,1,0,7,13,12,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step429533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397076 : Forces 13 101 14 [2,1,0,7,0,12,10,8,13,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step335643 : Forces 13 101 13 [2,1,0,7,0,12,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step397073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397074⟩, True.intro⟩, step397075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335644 : Forces 13 101 13 [2,1,0,7,0,0,10,8,12,6,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step240181 : Forces 13 101 12 [2,1,0,7,0,0,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step335640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335641⟩, True.intro⟩, step335642⟩, step335643⟩, True.intro⟩, True.intro⟩, step335644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157427 : Forces 13 101 11 [2,1,0,7,0,0,10,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240181
  decide +kernel

theorem step157428 : Forces 13 101 11 [2,1,0,7,0,0,0,8,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step93753 : Forces 13 101 10 [2,1,0,7,0,0,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step157423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157424⟩, True.intro⟩, step157425⟩, step157426⟩, step157427⟩, True.intro⟩, step157428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45604 : Forces 13 101 9 [2,1,0,7,0,0,0,8,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step93753
  decide +kernel

theorem step45605 : Forces 13 101 9 [2,1,0,7,0,0,0,0,8,6,5,4] [] Required := by
  refine priced 9998 [(370,p 0xcaa89e39482c518828c2),(741,p 0xba689e394824418820c2),(370,p 0xaa279a314824418820c2),(741,p 0x79a294a)] ?_
  decide +kernel

theorem step20082 : Forces 13 101 8 [2,1,0,7,0,0,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step45599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45600⟩, True.intro⟩, step45601⟩, step45602⟩, step45603⟩, step45604⟩, step45605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
