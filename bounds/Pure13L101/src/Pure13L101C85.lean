import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23019 : Forces 13 101 9 [1,2,0,0,0,7,0,0,0,6,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23020 : Forces 13 101 9 [1,2,8,0,0,7,0,0,0,6,4,5] [] Required := by
  refine collision 1 3 9 11 10 ?_
  decide +kernel

theorem step23021 : Forces 13 101 9 [1,2,0,8,0,7,0,0,0,6,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step23022 : Forces 13 101 9 [1,2,0,0,8,7,0,0,0,6,4,5] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step23023 : Forces 13 101 9 [1,2,0,0,0,7,8,0,0,6,4,5] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step168441 : Forces 13 101 12 [1,2,0,0,0,7,0,8,0,6,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step168442 : Forces 13 101 12 [1,2,11,0,0,7,0,8,0,6,4,5] [] Required := by
  refine priced 9998 [(1034,p 0xc96941120e61e68841842082102),(345,p 0xa92941120e61a68841842082102),(1724,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step255763 : Forces 13 101 13 [1,2,0,11,0,7,0,8,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step255764 : Forces 13 101 13 [1,2,12,11,0,7,0,8,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step350160 : Forces 13 101 14 [1,2,0,11,12,7,0,8,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350161 : Forces 13 101 14 [1,2,13,11,12,7,0,8,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404480 : Forces 13 101 15 [1,2,0,11,12,7,13,8,0,6,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404481 : Forces 13 101 15 [1,2,14,11,12,7,13,8,0,6,4,5] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step404482 : Forces 13 101 15 [1,2,0,11,12,7,13,8,14,6,4,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step350162 : Forces 13 101 14 [1,2,0,11,12,7,13,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step404480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350163 : Forces 13 101 14 [1,2,0,11,12,7,0,8,13,6,4,5] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step255765 : Forces 13 101 13 [1,2,0,11,12,7,0,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step350160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350162⟩, True.intro⟩, step350163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350164 : Forces 13 101 14 [1,2,0,11,0,7,12,8,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350165 : Forces 13 101 14 [1,2,13,11,0,7,12,8,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step350166 : Forces 13 101 14 [1,2,0,11,13,7,12,8,0,6,4,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step350167 : Forces 13 101 14 [1,2,0,11,0,7,12,8,13,6,4,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step255766 : Forces 13 101 13 [1,2,0,11,0,7,12,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step350164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350165⟩, True.intro⟩, step350166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255767 : Forces 13 101 13 [1,2,0,11,0,7,0,8,12,6,4,5] [] Required := by
  refine priced 9999 [(588,p 0x1520e62239482c518820c2),(588,p 0x1120e61e314824418820c2),(589,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168443 : Forces 13 101 12 [1,2,0,11,0,7,0,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step255763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255764⟩, True.intro⟩, step255765⟩, True.intro⟩, step255766⟩, True.intro⟩, step255767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255768 : Forces 13 101 13 [1,2,0,0,11,7,0,8,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step255769 : Forces 13 101 13 [1,2,12,0,11,7,0,8,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step350168 : Forces 13 101 14 [1,2,0,12,11,7,0,8,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350169 : Forces 13 101 14 [1,2,13,12,11,7,0,8,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404483 : Forces 13 101 15 [1,2,0,12,11,7,13,8,0,6,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404484 : Forces 13 101 15 [1,2,14,12,11,7,13,8,0,6,4,5] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step404485 : Forces 13 101 15 [1,2,0,12,11,7,13,8,14,6,4,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step350170 : Forces 13 101 14 [1,2,0,12,11,7,13,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step404483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350171 : Forces 13 101 14 [1,2,0,12,11,7,0,8,13,6,4,5] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step255770 : Forces 13 101 13 [1,2,0,12,11,7,0,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step350168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350170⟩, True.intro⟩, step350171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255771 : Forces 13 101 13 [1,2,0,0,11,7,12,8,0,6,4,5] [] Required := by
  refine priced 10000 [(1667,p 0xb92940b1c318818c2),(1666,p 0x14948b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step255772 : Forces 13 101 13 [1,2,0,0,11,7,0,8,12,6,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step168444 : Forces 13 101 12 [1,2,0,0,11,7,0,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step255768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255769⟩, step255770⟩, True.intro⟩, True.intro⟩, step255771⟩, True.intro⟩, step255772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168445 : Forces 13 101 12 [1,2,0,0,0,7,11,8,0,6,4,5] [] Required := by
  refine priced 9999 [(833,p 0x64b4a04a4e3cd24418820c2),(1667,p 0x52523491c318818c2),(2500,p 0x162108)] ?_
  decide +kernel

theorem step168446 : Forces 13 101 12 [1,2,0,0,0,7,0,8,11,6,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step102280 : Forces 13 101 11 [1,2,0,0,0,7,0,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step168441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168442⟩, step168443⟩, step168444⟩, True.intro⟩, step168445⟩, True.intro⟩, step168446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51380 : Forces 13 101 10 [1,2,0,0,0,7,0,8,0,6,4,5] [] Required := by
  refine advance 9 11 ?_ step102280
  decide +kernel

theorem step23024 : Forces 13 101 9 [1,2,0,0,0,7,0,8,0,6,4,5] [] Required := by
  refine advance 10 12 ?_ step51380
  decide +kernel

theorem step23025 : Forces 13 101 9 [1,2,0,0,0,7,0,0,8,6,4,5] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10673 : Forces 13 101 8 [1,2,0,0,0,7,0,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step23019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23020⟩, step23021⟩, step23022⟩, True.intro⟩, step23023⟩, step23024⟩, step23025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23026 : Forces 13 101 9 [1,2,0,0,0,0,7,0,0,6,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step23027 : Forces 13 101 9 [1,2,8,0,0,0,7,0,0,6,4,5] [] Required := by
  refine collision 1 3 9 11 10 ?_
  decide +kernel

theorem step168447 : Forces 13 101 12 [1,2,0,8,0,0,7,0,0,6,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step168448 : Forces 13 101 12 [1,2,11,8,0,0,7,0,0,6,4,5] [] Required := by
  refine priced 3 [(1,p 0x134c841c79a2948)] ?_
  decide +kernel

theorem step255773 : Forces 13 101 13 [1,2,0,8,11,0,7,0,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step255774 : Forces 13 101 13 [1,2,12,8,11,0,7,0,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step255775 : Forces 13 101 13 [1,2,0,8,11,12,7,0,0,6,4,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step255776 : Forces 13 101 13 [1,2,0,8,11,0,7,12,0,6,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step255777 : Forces 13 101 13 [1,2,0,8,11,0,7,0,12,6,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x1321071e318a24418820c2),(5000,p 0x8420318c)] ?_
  decide +kernel

theorem step168449 : Forces 13 101 12 [1,2,0,8,11,0,7,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step255773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255774⟩, True.intro⟩, True.intro⟩, step255775⟩, True.intro⟩, step255776⟩, step255777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255778 : Forces 13 101 13 [1,2,0,8,0,11,7,0,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step255779 : Forces 13 101 13 [1,2,12,8,0,11,7,0,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step350172 : Forces 13 101 14 [1,2,0,8,12,11,7,0,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step350173 : Forces 13 101 14 [1,2,13,8,12,11,7,0,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step350174 : Forces 13 101 14 [1,2,0,8,12,11,7,13,0,6,4,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step350175 : Forces 13 101 14 [1,2,0,8,12,11,7,0,13,6,4,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step255780 : Forces 13 101 13 [1,2,0,8,12,11,7,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step350172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350174⟩, step350175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350176 : Forces 13 101 14 [1,2,0,8,0,11,7,12,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350177 : Forces 13 101 14 [1,2,13,8,0,11,7,12,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404486 : Forces 13 101 15 [1,2,0,8,13,11,7,12,0,6,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404487 : Forces 13 101 15 [1,2,14,8,13,11,7,12,0,6,4,5] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step404488 : Forces 13 101 15 [1,2,0,8,13,11,7,12,14,6,4,5] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step350178 : Forces 13 101 14 [1,2,0,8,13,11,7,12,0,6,4,5] [] Required := by
  refine splitGap ?_ step404486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350179 : Forces 13 101 14 [1,2,0,8,0,11,7,12,13,6,4,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step255781 : Forces 13 101 13 [1,2,0,8,0,11,7,12,0,6,4,5] [] Required := by
  refine splitGap ?_ step350176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350177⟩, True.intro⟩, step350178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255782 : Forces 13 101 13 [1,2,0,8,0,11,7,0,12,6,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step168450 : Forces 13 101 12 [1,2,0,8,0,11,7,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step255778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255779⟩, True.intro⟩, step255780⟩, True.intro⟩, True.intro⟩, step255781⟩, step255782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255783 : Forces 13 101 13 [1,2,0,8,0,0,7,11,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step255784 : Forces 13 101 13 [1,2,12,8,0,0,7,11,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step350180 : Forces 13 101 14 [1,2,0,8,12,0,7,11,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step350181 : Forces 13 101 14 [1,2,13,8,12,0,7,11,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step350182 : Forces 13 101 14 [1,2,0,8,12,13,7,11,0,6,4,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step350183 : Forces 13 101 14 [1,2,0,8,12,0,7,11,13,6,4,5] [] Required := by
  refine priced 6 [(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step255785 : Forces 13 101 13 [1,2,0,8,12,0,7,11,0,6,4,5] [] Required := by
  refine splitGap ?_ step350180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350181⟩, True.intro⟩, True.intro⟩, step350182⟩, True.intro⟩, True.intro⟩, step350183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350184 : Forces 13 101 14 [1,2,0,8,0,12,7,11,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350185 : Forces 13 101 14 [1,2,13,8,0,12,7,11,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404489 : Forces 13 101 15 [1,2,0,8,13,12,7,11,0,6,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404490 : Forces 13 101 15 [1,2,14,8,13,12,7,11,0,6,4,5] [] Required := by
  refine collision 0 4 4 6 25 ?_
  decide +kernel

theorem step404491 : Forces 13 101 15 [1,2,0,8,13,12,7,11,14,6,4,5] [] Required := by
  refine collision 3 7 7 12 40 ?_
  decide +kernel

theorem step350186 : Forces 13 101 14 [1,2,0,8,13,12,7,11,0,6,4,5] [] Required := by
  refine splitGap ?_ step404489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350187 : Forces 13 101 14 [1,2,0,8,0,12,7,11,13,6,4,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step255786 : Forces 13 101 13 [1,2,0,8,0,12,7,11,0,6,4,5] [] Required := by
  refine splitGap ?_ step350184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350185⟩, True.intro⟩, step350186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255787 : Forces 13 101 13 [1,2,0,8,0,0,7,11,12,6,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168451 : Forces 13 101 12 [1,2,0,8,0,0,7,11,0,6,4,5] [] Required := by
  refine splitGap ?_ step255783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255784⟩, True.intro⟩, step255785⟩, step255786⟩, True.intro⟩, True.intro⟩, step255787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168452 : Forces 13 101 12 [1,2,0,8,0,0,7,0,11,6,4,5] [] Required := by
  refine priced 10002 [(833,p 0x5c941c89e314824418820c2),(834,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step102281 : Forces 13 101 11 [1,2,0,8,0,0,7,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step168447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168448⟩, True.intro⟩, step168449⟩, step168450⟩, True.intro⟩, step168451⟩, step168452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51381 : Forces 13 101 10 [1,2,0,8,0,0,7,0,0,6,4,5] [] Required := by
  refine advance 9 11 ?_ step102281
  decide +kernel

theorem step23028 : Forces 13 101 9 [1,2,0,8,0,0,7,0,0,6,4,5] [] Required := by
  refine advance 10 12 ?_ step51381
  decide +kernel

theorem step23029 : Forces 13 101 9 [1,2,0,0,8,0,7,0,0,6,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x1744841c78c628b1c318818c2),(3334,p 0x84202108)] ?_
  decide +kernel

theorem step23030 : Forces 13 101 9 [1,2,0,0,0,8,7,0,0,6,4,5] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step23031 : Forces 13 101 9 [1,2,0,0,0,0,7,8,0,6,4,5] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step23032 : Forces 13 101 9 [1,2,0,0,0,0,7,0,8,6,4,5] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10674 : Forces 13 101 8 [1,2,0,0,0,0,7,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step23026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23027⟩, step23028⟩, step23029⟩, step23030⟩, True.intro⟩, step23031⟩, step23032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23033 : Forces 13 101 9 [1,2,0,0,0,0,0,7,0,6,4,5] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step23034 : Forces 13 101 9 [1,2,8,0,0,0,0,7,0,6,4,5] [] Required := by
  refine collision 1 3 9 11 10 ?_
  decide +kernel

theorem step23035 : Forces 13 101 9 [1,2,0,8,0,0,0,7,0,6,4,5] [] Required := by
  refine priced 33 [(1,p 0x1931282689e31482c518828c2),(2,p 0x192d282689a314824418820c2),(2,p 0x1725282279a294824418820c2),(11,p 0x79a294a)] ?_
  decide +kernel

theorem step168453 : Forces 13 101 12 [1,2,0,0,8,0,0,7,0,6,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step168454 : Forces 13 101 12 [1,2,11,0,8,0,0,7,0,6,4,5] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step255788 : Forces 13 101 13 [1,2,0,11,8,0,0,7,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step255789 : Forces 13 101 13 [1,2,12,11,8,0,0,7,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step350188 : Forces 13 101 14 [1,2,0,11,8,12,0,7,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350189 : Forces 13 101 14 [1,2,13,11,8,12,0,7,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step350190 : Forces 13 101 14 [1,2,0,11,8,12,13,7,0,6,4,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step350191 : Forces 13 101 14 [1,2,0,11,8,12,0,7,13,6,4,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step255790 : Forces 13 101 13 [1,2,0,11,8,12,0,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step350188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350190⟩, True.intro⟩, step350191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255791 : Forces 13 101 13 [1,2,0,11,8,0,12,7,0,6,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step255792 : Forces 13 101 13 [1,2,0,11,8,0,0,7,12,6,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step168455 : Forces 13 101 12 [1,2,0,11,8,0,0,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step255788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255789⟩, True.intro⟩, True.intro⟩, step255790⟩, step255791⟩, True.intro⟩, step255792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255793 : Forces 13 101 13 [1,2,0,0,8,11,0,7,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step255794 : Forces 13 101 13 [1,2,12,0,8,11,0,7,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step350192 : Forces 13 101 14 [1,2,0,12,8,11,0,7,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350193 : Forces 13 101 14 [1,2,13,12,8,11,0,7,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step350194 : Forces 13 101 14 [1,2,0,12,8,11,13,7,0,6,4,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step350195 : Forces 13 101 14 [1,2,0,12,8,11,0,7,13,6,4,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step255795 : Forces 13 101 13 [1,2,0,12,8,11,0,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step350192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350194⟩, True.intro⟩, step350195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255796 : Forces 13 101 13 [1,2,0,0,8,11,12,7,0,6,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step255797 : Forces 13 101 13 [1,2,0,0,8,11,0,7,12,6,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step168456 : Forces 13 101 12 [1,2,0,0,8,11,0,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step255793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255794⟩, step255795⟩, True.intro⟩, True.intro⟩, step255796⟩, True.intro⟩, step255797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255798 : Forces 13 101 13 [1,2,0,0,8,0,11,7,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step255799 : Forces 13 101 13 [1,2,12,0,8,0,11,7,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step350196 : Forces 13 101 14 [1,2,0,12,8,0,11,7,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step350197 : Forces 13 101 14 [1,2,13,12,8,0,11,7,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404492 : Forces 13 101 15 [1,2,0,12,8,13,11,7,0,6,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404493 : Forces 13 101 15 [1,2,14,12,8,13,11,7,0,6,4,5] [] Required := by
  refine priced 4 [(1,p 0x2a4a50),(1,p 0x4a52)] ?_
  decide +kernel

theorem step404494 : Forces 13 101 15 [1,2,0,12,8,13,11,7,14,6,4,5] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step350198 : Forces 13 101 14 [1,2,0,12,8,13,11,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step404492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350199 : Forces 13 101 14 [1,2,0,12,8,0,11,7,13,6,4,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step255800 : Forces 13 101 13 [1,2,0,12,8,0,11,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step350196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350197⟩, True.intro⟩, True.intro⟩, step350198⟩, True.intro⟩, True.intro⟩, step350199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255801 : Forces 13 101 13 [1,2,0,0,8,12,11,7,0,6,4,5] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step255802 : Forces 13 101 13 [1,2,0,0,8,0,11,7,12,6,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168457 : Forces 13 101 12 [1,2,0,0,8,0,11,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step255798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255799⟩, step255800⟩, True.intro⟩, step255801⟩, True.intro⟩, True.intro⟩, step255802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168458 : Forces 13 101 12 [1,2,0,0,8,0,0,7,11,6,4,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step102282 : Forces 13 101 11 [1,2,0,0,8,0,0,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step168453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168454⟩, step168455⟩, True.intro⟩, step168456⟩, step168457⟩, True.intro⟩, step168458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51382 : Forces 13 101 10 [1,2,0,0,8,0,0,7,0,6,4,5] [] Required := by
  refine advance 9 11 ?_ step102282
  decide +kernel

theorem step23036 : Forces 13 101 9 [1,2,0,0,8,0,0,7,0,6,4,5] [] Required := by
  refine advance 10 12 ?_ step51382
  decide +kernel

theorem step168459 : Forces 13 101 12 [1,2,0,0,0,8,0,7,0,6,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step168460 : Forces 13 101 12 [1,2,11,0,0,8,0,7,0,6,4,5] [] Required := by
  refine priced 9998 [(1034,p 0xc96941120e61e68841842082102),(345,p 0xa92941120e61a68841842082102),(1724,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step255803 : Forces 13 101 13 [1,2,0,11,0,8,0,7,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step255804 : Forces 13 101 13 [1,2,12,11,0,8,0,7,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step350200 : Forces 13 101 14 [1,2,0,11,12,8,0,7,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350201 : Forces 13 101 14 [1,2,13,11,12,8,0,7,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step350202 : Forces 13 101 14 [1,2,0,11,12,8,13,7,0,6,4,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step350203 : Forces 13 101 14 [1,2,0,11,12,8,0,7,13,6,4,5] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step255805 : Forces 13 101 13 [1,2,0,11,12,8,0,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step350200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350202⟩, True.intro⟩, step350203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350204 : Forces 13 101 14 [1,2,0,11,0,8,12,7,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350205 : Forces 13 101 14 [1,2,13,11,0,8,12,7,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404495 : Forces 13 101 15 [1,2,0,11,13,8,12,7,0,6,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404496 : Forces 13 101 15 [1,2,14,11,13,8,12,7,0,6,4,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step404497 : Forces 13 101 15 [1,2,0,11,13,8,12,7,14,6,4,5] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step350206 : Forces 13 101 14 [1,2,0,11,13,8,12,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step404495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350207 : Forces 13 101 14 [1,2,0,11,0,8,12,7,13,6,4,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step255806 : Forces 13 101 13 [1,2,0,11,0,8,12,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step350204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350205⟩, True.intro⟩, step350206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255807 : Forces 13 101 13 [1,2,0,11,0,8,0,7,12,6,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168461 : Forces 13 101 12 [1,2,0,11,0,8,0,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step255803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255804⟩, True.intro⟩, step255805⟩, True.intro⟩, step255806⟩, True.intro⟩, step255807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255808 : Forces 13 101 13 [1,2,0,0,11,8,0,7,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step255809 : Forces 13 101 13 [1,2,12,0,11,8,0,7,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step350208 : Forces 13 101 14 [1,2,0,12,11,8,0,7,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350209 : Forces 13 101 14 [1,2,13,12,11,8,0,7,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404498 : Forces 13 101 15 [1,2,0,12,11,8,13,7,0,6,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404499 : Forces 13 101 15 [1,2,14,12,11,8,13,7,0,6,4,5] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step404500 : Forces 13 101 15 [1,2,0,12,11,8,13,7,14,6,4,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step350210 : Forces 13 101 14 [1,2,0,12,11,8,13,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step404498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350211 : Forces 13 101 14 [1,2,0,12,11,8,0,7,13,6,4,5] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step255810 : Forces 13 101 13 [1,2,0,12,11,8,0,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step350208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350210⟩, True.intro⟩, step350211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255811 : Forces 13 101 13 [1,2,0,0,11,8,12,7,0,6,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step255812 : Forces 13 101 13 [1,2,0,0,11,8,0,7,12,6,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step168462 : Forces 13 101 12 [1,2,0,0,11,8,0,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step255808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255809⟩, step255810⟩, True.intro⟩, True.intro⟩, step255811⟩, True.intro⟩, step255812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168463 : Forces 13 101 12 [1,2,0,0,0,8,11,7,0,6,4,5] [] Required := by
  refine priced 9999 [(833,p 0x64b4a04a4e3cd24418820c2),(1667,p 0x52523491c318818c2),(2500,p 0x162108)] ?_
  decide +kernel

theorem step168464 : Forces 13 101 12 [1,2,0,0,0,8,0,7,11,6,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step102283 : Forces 13 101 11 [1,2,0,0,0,8,0,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step168459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168460⟩, step168461⟩, step168462⟩, True.intro⟩, step168463⟩, True.intro⟩, step168464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51383 : Forces 13 101 10 [1,2,0,0,0,8,0,7,0,6,4,5] [] Required := by
  refine advance 9 11 ?_ step102283
  decide +kernel

theorem step23037 : Forces 13 101 9 [1,2,0,0,0,8,0,7,0,6,4,5] [] Required := by
  refine advance 10 12 ?_ step51383
  decide +kernel

theorem step23038 : Forces 13 101 9 [1,2,0,0,0,0,8,7,0,6,4,5] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step23039 : Forces 13 101 9 [1,2,0,0,0,0,0,7,8,6,4,5] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step10675 : Forces 13 101 8 [1,2,0,0,0,0,0,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step23033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23034⟩, step23035⟩, step23036⟩, step23037⟩, step23038⟩, True.intro⟩, step23039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10676 : Forces 13 101 8 [1,2,0,0,0,0,0,0,7,6,4,5] [] Required := by
  refine priced 9999 [(588,p 0x1955144f2c518820c2),(588,p 0x154513cd24418820c2),(589,p 0x1144f34b1c318818c2)] ?_
  decide +kernel

theorem step1502 : Forces 13 101 6 [1,2,0,0,0,0,0,0,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x6596594d344f2c518828c2),(1,p 0x6596534d13cd24418820c2),(1,p 0x6594d344f34b1c318818c2)] ?_
  decide +kernel

theorem step1503 : Forces 13 101 6 [1,2,5,0,0,0,0,0,0,0,0,4] [] Required := by
  refine priced 10001 [(161,p 0x32cb2aaa9a268c41862083102),(323,p 0x32cb2aa689e68a41852082902),(322,p 0x32caaaa689e58a41842082102),(162,p 0x32caa9a279a48841842082102),(645,p 0x32baa9a279a48841842082102),(1613,p 0xcaa9a279a294a),(645,p 0x2a9a279a294a)] ?_
  decide +kernel

theorem step4293 : Forces 13 101 7 [1,2,0,5,0,0,0,0,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a239482c518828c2),(1,p 0x32cb29a689e314824418820c2),(1,p 0x32ca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step4294 : Forces 13 101 7 [1,2,6,5,0,0,0,0,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x196596534d11ca40a51852882942),(1,p 0x32cb29a689e3148),(1,p 0x32ca69a279a2948)] ?_
  decide +kernel

theorem step4295 : Forces 13 101 7 [1,2,0,5,6,0,0,0,0,0,0,4] [] Required := by
  refine priced 10005 [(152,p 0x196596554c8314418834618830c2),(151,p 0x1965965544831441882c518828c2),(152,p 0x1965965544831439882c518828c2),(151,p 0x196595d344831439882c518828c2),(455,p 0x1965955344731439882c518828c2),(909,p 0x32aa689e318c),(151,p 0x64a52889e318c)] ?_
  decide +kernel

theorem step10677 : Forces 13 101 8 [1,2,0,5,0,6,0,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step10678 : Forces 13 101 8 [1,2,7,5,0,6,0,0,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step10679 : Forces 13 101 8 [1,2,0,5,7,6,0,0,0,0,0,4] [] Required := by
  refine priced 9997 [(833,p 0xcb2cb2a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step23040 : Forces 13 101 9 [1,2,0,5,0,6,7,0,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step23041 : Forces 13 101 9 [1,2,8,5,0,6,7,0,0,0,0,4] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step23042 : Forces 13 101 9 [1,2,0,5,8,6,7,0,0,0,0,4] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step51384 : Forces 13 101 10 [1,2,0,5,0,6,7,8,0,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step51385 : Forces 13 101 10 [1,2,9,5,0,6,7,8,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x32cb2625025271293111ca40a51852882942),(1,p 0x32cb24a5025271e3148),(1,p 0x1965325281a2948)] ?_
  decide +kernel

theorem step51386 : Forces 13 101 10 [1,2,0,5,9,6,7,8,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step51387 : Forces 13 101 10 [1,2,0,5,0,6,7,8,9,0,0,4] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step51388 : Forces 13 101 10 [1,2,0,5,0,6,7,8,0,9,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step51389 : Forces 13 101 10 [1,2,0,5,0,6,7,8,0,0,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23043 : Forces 13 101 9 [1,2,0,5,0,6,7,8,0,0,0,4] [] Required := by
  refine splitGap ?_ step51384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51385⟩, True.intro⟩, step51386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51387⟩, step51388⟩, step51389⟩, True.intro⟩
  decide +kernel

theorem step23044 : Forces 13 101 9 [1,2,0,5,0,6,7,0,8,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step51390 : Forces 13 101 10 [1,2,0,5,0,6,7,0,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51391 : Forces 13 101 10 [1,2,9,5,0,6,7,0,0,8,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step51392 : Forces 13 101 10 [1,2,0,5,9,6,7,0,0,8,0,4] [] Required := by
  refine priced 10004 [(455,p 0x3262d4659290712830841442082c518828c2),(227,p 0xc98b51954941c420c2c518820c2),(227,p 0xc98b51954941c420c24418820c2),(455,p 0xc98b5174c841c420c24418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step51393 : Forces 13 101 10 [1,2,0,5,0,6,7,9,0,8,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step51394 : Forces 13 101 10 [1,2,0,5,0,6,7,0,9,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51395 : Forces 13 101 10 [1,2,0,5,0,6,7,0,0,8,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23045 : Forces 13 101 9 [1,2,0,5,0,6,7,0,0,8,0,4] [] Required := by
  refine splitGap ?_ step51390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51391⟩, True.intro⟩, step51392⟩, True.intro⟩, True.intro⟩, step51393⟩, step51394⟩, True.intro⟩, step51395⟩, True.intro⟩
  decide +kernel

theorem step51396 : Forces 13 101 10 [1,2,0,5,0,6,7,0,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51397 : Forces 13 101 10 [1,2,9,5,0,6,7,0,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51398 : Forces 13 101 10 [1,2,0,5,9,6,7,0,0,0,8,4] [] Required := by
  refine priced 84 [(1,p 0x19659310716830a4144a083c718838c2),(3,p 0x196592d0714830941442083c718838c2),(4,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step102284 : Forces 13 101 11 [1,2,0,5,0,6,7,9,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102285 : Forces 13 101 11 [1,2,10,5,0,6,7,9,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102286 : Forces 13 101 11 [1,2,0,5,10,6,7,9,0,0,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step102287 : Forces 13 101 11 [1,2,0,5,0,6,7,9,10,0,8,4] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c5205a8e294626414834618830c2),(625,p 0x32629229481e394824418820c2),(625,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step102288 : Forces 13 101 11 [1,2,0,5,0,6,7,9,0,10,8,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step51399 : Forces 13 101 10 [1,2,0,5,0,6,7,9,0,0,8,4] [] Required := by
  refine splitGap ?_ step102284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102285⟩, True.intro⟩, step102286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102287⟩, step102288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51400 : Forces 13 101 10 [1,2,0,5,0,6,7,0,9,0,8,4] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step102289 : Forces 13 101 11 [1,2,0,5,0,6,7,0,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step102290 : Forces 13 101 11 [1,2,10,5,0,6,7,0,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102291 : Forces 13 101 11 [1,2,0,5,10,6,7,0,0,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step102292 : Forces 13 101 11 [1,2,0,5,0,6,7,10,0,9,8,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step102293 : Forces 13 101 11 [1,2,0,5,0,6,7,0,10,9,8,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51401 : Forces 13 101 10 [1,2,0,5,0,6,7,0,0,9,8,4] [] Required := by
  refine splitGap ?_ step102289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102290⟩, True.intro⟩, step102291⟩, True.intro⟩, True.intro⟩, step102292⟩, step102293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23046 : Forces 13 101 9 [1,2,0,5,0,6,7,0,0,0,8,4] [] Required := by
  refine splitGap ?_ step51396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51397⟩, True.intro⟩, step51398⟩, True.intro⟩, True.intro⟩, step51399⟩, step51400⟩, step51401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10680 : Forces 13 101 8 [1,2,0,5,0,6,7,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step23040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23041⟩, True.intro⟩, step23042⟩, True.intro⟩, True.intro⟩, step23043⟩, step23044⟩, step23045⟩, step23046⟩, True.intro⟩
  decide +kernel

end Pure13L101
