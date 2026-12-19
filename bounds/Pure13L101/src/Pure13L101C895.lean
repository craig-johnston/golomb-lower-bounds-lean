import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32749 : Forces 13 101 9 [1,3,0,0,0,0,5,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step32750 : Forces 13 101 9 [1,3,8,0,0,0,5,7,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step70189 : Forces 13 101 10 [1,3,0,8,0,0,5,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step70190 : Forces 13 101 10 [1,3,9,8,0,0,5,7,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step127584 : Forces 13 101 11 [1,3,0,8,9,0,5,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127585 : Forces 13 101 11 [1,3,10,8,9,0,5,7,0,6,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step201705 : Forces 13 101 12 [1,3,0,8,9,10,5,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201706 : Forces 13 101 12 [1,3,11,8,9,10,5,7,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step201707 : Forces 13 101 12 [1,3,0,8,9,10,5,7,11,6,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step201708 : Forces 13 101 12 [1,3,0,8,9,10,5,7,0,6,11,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step127586 : Forces 13 101 11 [1,3,0,8,9,10,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step201705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201707⟩, True.intro⟩, step201708⟩, True.intro⟩
  decide +kernel

theorem step127587 : Forces 13 101 11 [1,3,0,8,9,0,5,7,10,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step127588 : Forces 13 101 11 [1,3,0,8,9,0,5,7,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70191 : Forces 13 101 10 [1,3,0,8,9,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step127584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127585⟩, True.intro⟩, True.intro⟩, step127586⟩, True.intro⟩, True.intro⟩, step127587⟩, True.intro⟩, step127588⟩, True.intro⟩
  decide +kernel

theorem step127589 : Forces 13 101 11 [1,3,0,8,0,9,5,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127590 : Forces 13 101 11 [1,3,10,8,0,9,5,7,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step201709 : Forces 13 101 12 [1,3,0,8,10,9,5,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201710 : Forces 13 101 12 [1,3,11,8,10,9,5,7,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step201711 : Forces 13 101 12 [1,3,0,8,10,9,5,7,11,6,0,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step201712 : Forces 13 101 12 [1,3,0,8,10,9,5,7,0,6,11,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step127591 : Forces 13 101 11 [1,3,0,8,10,9,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step201709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201711⟩, True.intro⟩, step201712⟩, True.intro⟩
  decide +kernel

theorem step127592 : Forces 13 101 11 [1,3,0,8,0,9,5,7,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step127593 : Forces 13 101 11 [1,3,0,8,0,9,5,7,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70192 : Forces 13 101 10 [1,3,0,8,0,9,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step127589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127590⟩, True.intro⟩, step127591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127592⟩, True.intro⟩, step127593⟩, True.intro⟩
  decide +kernel

theorem step70193 : Forces 13 101 10 [1,3,0,8,0,0,5,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step127594 : Forces 13 101 11 [1,3,0,8,0,0,5,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step127595 : Forces 13 101 11 [1,3,10,8,0,0,5,7,0,6,9,2] [] Required := by
  refine priced 9999 [(769,p 0x64c4a0524e45118a40a51852882942),(2308,p 0x25291e294a)] ?_
  decide +kernel

theorem step370943 : Forces 13 101 14 [1,3,0,8,10,0,5,7,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370944 : Forces 13 101 14 [1,3,13,8,10,0,5,7,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370945 : Forces 13 101 14 [1,3,0,8,10,13,5,7,0,6,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step370946 : Forces 13 101 14 [1,3,0,8,10,0,5,7,13,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step292227 : Forces 13 101 13 [1,3,0,8,10,0,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step370943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370944⟩, True.intro⟩, True.intro⟩, step370945⟩, True.intro⟩, True.intro⟩, step370946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201713 : Forces 13 101 12 [1,3,0,8,10,0,5,7,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step292227
  decide +kernel

theorem step127596 : Forces 13 101 11 [1,3,0,8,10,0,5,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step201713
  decide +kernel

theorem step127597 : Forces 13 101 11 [1,3,0,8,0,10,5,7,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step127598 : Forces 13 101 11 [1,3,0,8,0,0,5,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step70194 : Forces 13 101 10 [1,3,0,8,0,0,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step127594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127595⟩, True.intro⟩, step127596⟩, step127597⟩, True.intro⟩, True.intro⟩, step127598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32751 : Forces 13 101 9 [1,3,0,8,0,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step70189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70190⟩, True.intro⟩, step70191⟩, step70192⟩, True.intro⟩, True.intro⟩, step70193⟩, True.intro⟩, step70194⟩, True.intro⟩
  decide +kernel

theorem step70195 : Forces 13 101 10 [1,3,0,0,8,0,5,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step70196 : Forces 13 101 10 [1,3,9,0,8,0,5,7,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step127599 : Forces 13 101 11 [1,3,0,9,8,0,5,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127600 : Forces 13 101 11 [1,3,10,9,8,0,5,7,0,6,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step201714 : Forces 13 101 12 [1,3,0,9,8,10,5,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201715 : Forces 13 101 12 [1,3,11,9,8,10,5,7,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step201716 : Forces 13 101 12 [1,3,0,9,8,10,5,7,11,6,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step201717 : Forces 13 101 12 [1,3,0,9,8,10,5,7,0,6,11,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step127601 : Forces 13 101 11 [1,3,0,9,8,10,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step201714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201716⟩, True.intro⟩, step201717⟩, True.intro⟩
  decide +kernel

theorem step127602 : Forces 13 101 11 [1,3,0,9,8,0,5,7,10,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step127603 : Forces 13 101 11 [1,3,0,9,8,0,5,7,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70197 : Forces 13 101 10 [1,3,0,9,8,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step127599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127600⟩, True.intro⟩, True.intro⟩, step127601⟩, True.intro⟩, True.intro⟩, step127602⟩, True.intro⟩, step127603⟩, True.intro⟩
  decide +kernel

theorem step127604 : Forces 13 101 11 [1,3,0,0,8,9,5,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step127605 : Forces 13 101 11 [1,3,10,0,8,9,5,7,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step201718 : Forces 13 101 12 [1,3,0,10,8,9,5,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201719 : Forces 13 101 12 [1,3,11,10,8,9,5,7,0,6,0,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step201720 : Forces 13 101 12 [1,3,0,10,8,9,5,7,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step201721 : Forces 13 101 12 [1,3,0,10,8,9,5,7,0,6,11,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127606 : Forces 13 101 11 [1,3,0,10,8,9,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step201718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201720⟩, True.intro⟩, step201721⟩, True.intro⟩
  decide +kernel

theorem step127607 : Forces 13 101 11 [1,3,0,0,8,9,5,7,10,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step127608 : Forces 13 101 11 [1,3,0,0,8,9,5,7,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70198 : Forces 13 101 10 [1,3,0,0,8,9,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step127604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127605⟩, step127606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127607⟩, True.intro⟩, step127608⟩, True.intro⟩
  decide +kernel

theorem step70199 : Forces 13 101 10 [1,3,0,0,8,0,5,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step127609 : Forces 13 101 11 [1,3,0,0,8,0,5,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step127610 : Forces 13 101 11 [1,3,10,0,8,0,5,7,0,6,9,2] [] Required := by
  refine priced 10001 [(1429,p 0xa9294073182908),(1428,p 0x1294873182908),(4286,p 0x1294863182108)] ?_
  decide +kernel

theorem step370947 : Forces 13 101 14 [1,3,0,10,8,0,5,7,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370948 : Forces 13 101 14 [1,3,13,10,8,0,5,7,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370949 : Forces 13 101 14 [1,3,0,10,8,13,5,7,0,6,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step370950 : Forces 13 101 14 [1,3,0,10,8,0,5,7,13,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step292228 : Forces 13 101 13 [1,3,0,10,8,0,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step370947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370948⟩, True.intro⟩, True.intro⟩, step370949⟩, True.intro⟩, True.intro⟩, step370950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201722 : Forces 13 101 12 [1,3,0,10,8,0,5,7,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step292228
  decide +kernel

theorem step127611 : Forces 13 101 11 [1,3,0,10,8,0,5,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step201722
  decide +kernel

theorem step127612 : Forces 13 101 11 [1,3,0,0,8,10,5,7,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step127613 : Forces 13 101 11 [1,3,0,0,8,0,5,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step70200 : Forces 13 101 10 [1,3,0,0,8,0,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step127609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127610⟩, step127611⟩, True.intro⟩, step127612⟩, True.intro⟩, True.intro⟩, step127613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32752 : Forces 13 101 9 [1,3,0,0,8,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step70195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70196⟩, step70197⟩, True.intro⟩, step70198⟩, True.intro⟩, True.intro⟩, step70199⟩, True.intro⟩, step70200⟩, True.intro⟩
  decide +kernel

theorem step70201 : Forces 13 101 10 [1,3,0,0,0,8,5,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step70202 : Forces 13 101 10 [1,3,9,0,0,8,5,7,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step127614 : Forces 13 101 11 [1,3,0,9,0,8,5,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127615 : Forces 13 101 11 [1,3,10,9,0,8,5,7,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step201723 : Forces 13 101 12 [1,3,0,9,10,8,5,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201724 : Forces 13 101 12 [1,3,11,9,10,8,5,7,0,6,0,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step201725 : Forces 13 101 12 [1,3,0,9,10,8,5,7,11,6,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step201726 : Forces 13 101 12 [1,3,0,9,10,8,5,7,0,6,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step127616 : Forces 13 101 11 [1,3,0,9,10,8,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step201723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201725⟩, True.intro⟩, step201726⟩, True.intro⟩
  decide +kernel

theorem step127617 : Forces 13 101 11 [1,3,0,9,0,8,5,7,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step127618 : Forces 13 101 11 [1,3,0,9,0,8,5,7,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70203 : Forces 13 101 10 [1,3,0,9,0,8,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step127614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127615⟩, True.intro⟩, step127616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127617⟩, True.intro⟩, step127618⟩, True.intro⟩
  decide +kernel

theorem step127619 : Forces 13 101 11 [1,3,0,0,9,8,5,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step127620 : Forces 13 101 11 [1,3,10,0,9,8,5,7,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step201727 : Forces 13 101 12 [1,3,0,10,9,8,5,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201728 : Forces 13 101 12 [1,3,11,10,9,8,5,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c),(1,p 0x3262d46494a04a4e),(1,p 0x19316a264a50)] ?_
  decide +kernel

theorem step201729 : Forces 13 101 12 [1,3,0,10,9,8,5,7,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step201730 : Forces 13 101 12 [1,3,0,10,9,8,5,7,0,6,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step127621 : Forces 13 101 11 [1,3,0,10,9,8,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step201727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201729⟩, True.intro⟩, step201730⟩, True.intro⟩
  decide +kernel

theorem step127622 : Forces 13 101 11 [1,3,0,0,9,8,5,7,10,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step127623 : Forces 13 101 11 [1,3,0,0,9,8,5,7,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70204 : Forces 13 101 10 [1,3,0,0,9,8,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step127619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127620⟩, step127621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127622⟩, True.intro⟩, step127623⟩, True.intro⟩
  decide +kernel

theorem step70205 : Forces 13 101 10 [1,3,0,0,0,8,5,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step127624 : Forces 13 101 11 [1,3,0,0,0,8,5,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step127625 : Forces 13 101 11 [1,3,10,0,0,8,5,7,0,6,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step415088 : Forces 13 101 15 [1,3,0,10,0,8,5,7,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step415089 : Forces 13 101 15 [1,3,14,10,0,8,5,7,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step446037 : Forces 13 101 17 [1,3,0,10,14,8,5,7,0,6,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446038 : Forces 13 101 17 [1,3,16,10,14,8,5,7,0,6,9,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step446039 : Forces 13 101 17 [1,3,0,10,14,8,5,7,16,6,9,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step436793 : Forces 13 101 16 [1,3,0,10,14,8,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step446037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415090 : Forces 13 101 15 [1,3,0,10,14,8,5,7,0,6,9,2] [] Required := by
  refine advance 9 11 ?_ step436793
  decide +kernel

theorem step415091 : Forces 13 101 15 [1,3,0,10,0,8,5,7,14,6,9,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step370951 : Forces 13 101 14 [1,3,0,10,0,8,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step415088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415089⟩, True.intro⟩, step415090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292229 : Forces 13 101 13 [1,3,0,10,0,8,5,7,0,6,9,2] [] Required := by
  refine advance 5 7 ?_ step370951
  decide +kernel

theorem step201731 : Forces 13 101 12 [1,3,0,10,0,8,5,7,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step292229
  decide +kernel

theorem step127626 : Forces 13 101 11 [1,3,0,10,0,8,5,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step201731
  decide +kernel

theorem step127627 : Forces 13 101 11 [1,3,0,0,10,8,5,7,0,6,9,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step127628 : Forces 13 101 11 [1,3,0,0,0,8,5,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step70206 : Forces 13 101 10 [1,3,0,0,0,8,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step127624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127625⟩, step127626⟩, step127627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32753 : Forces 13 101 9 [1,3,0,0,0,8,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step70201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70202⟩, step70203⟩, step70204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70205⟩, True.intro⟩, step70206⟩, True.intro⟩
  decide +kernel

theorem step32754 : Forces 13 101 9 [1,3,0,0,0,0,5,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step70207 : Forces 13 101 10 [1,3,0,0,0,0,5,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step70208 : Forces 13 101 10 [1,3,9,0,0,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step201732 : Forces 13 101 12 [1,3,0,9,0,0,5,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step201733 : Forces 13 101 12 [1,3,11,9,0,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step370952 : Forces 13 101 14 [1,3,0,9,11,0,5,7,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370953 : Forces 13 101 14 [1,3,13,9,11,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step436794 : Forces 13 101 16 [1,3,0,9,11,13,5,7,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436795 : Forces 13 101 16 [1,3,15,9,11,13,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step436796 : Forces 13 101 16 [1,3,0,9,11,13,5,7,15,6,8,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step415092 : Forces 13 101 15 [1,3,0,9,11,13,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step436794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370954 : Forces 13 101 14 [1,3,0,9,11,13,5,7,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step415092
  decide +kernel

theorem step370955 : Forces 13 101 14 [1,3,0,9,11,0,5,7,13,6,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step292230 : Forces 13 101 13 [1,3,0,9,11,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step370952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370953⟩, True.intro⟩, True.intro⟩, step370954⟩, True.intro⟩, True.intro⟩, step370955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201734 : Forces 13 101 12 [1,3,0,9,11,0,5,7,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step292230
  decide +kernel

theorem step201735 : Forces 13 101 12 [1,3,0,9,0,11,5,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step201736 : Forces 13 101 12 [1,3,0,9,0,0,5,7,11,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step127629 : Forces 13 101 11 [1,3,0,9,0,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step201732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201733⟩, True.intro⟩, step201734⟩, step201735⟩, True.intro⟩, True.intro⟩, step201736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70209 : Forces 13 101 10 [1,3,0,9,0,0,5,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step127629
  decide +kernel

theorem step201737 : Forces 13 101 12 [1,3,0,0,9,0,5,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step201738 : Forces 13 101 12 [1,3,11,0,9,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step370956 : Forces 13 101 14 [1,3,0,11,9,0,5,7,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370957 : Forces 13 101 14 [1,3,13,11,9,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step436797 : Forces 13 101 16 [1,3,0,11,9,13,5,7,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436798 : Forces 13 101 16 [1,3,15,11,9,13,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step436799 : Forces 13 101 16 [1,3,0,11,9,13,5,7,15,6,8,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step415093 : Forces 13 101 15 [1,3,0,11,9,13,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step436797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370958 : Forces 13 101 14 [1,3,0,11,9,13,5,7,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step415093
  decide +kernel

theorem step370959 : Forces 13 101 14 [1,3,0,11,9,0,5,7,13,6,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step292231 : Forces 13 101 13 [1,3,0,11,9,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step370956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370957⟩, True.intro⟩, True.intro⟩, step370958⟩, True.intro⟩, True.intro⟩, step370959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201739 : Forces 13 101 12 [1,3,0,11,9,0,5,7,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step292231
  decide +kernel

theorem step201740 : Forces 13 101 12 [1,3,0,0,9,11,5,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step201741 : Forces 13 101 12 [1,3,0,0,9,0,5,7,11,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step127630 : Forces 13 101 11 [1,3,0,0,9,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step201737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201738⟩, step201739⟩, True.intro⟩, step201740⟩, True.intro⟩, True.intro⟩, step201741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70210 : Forces 13 101 10 [1,3,0,0,9,0,5,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step127630
  decide +kernel

theorem step70211 : Forces 13 101 10 [1,3,0,0,0,9,5,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step70212 : Forces 13 101 10 [1,3,0,0,0,0,5,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step32755 : Forces 13 101 9 [1,3,0,0,0,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step70207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70208⟩, step70209⟩, step70210⟩, step70211⟩, True.intro⟩, True.intro⟩, step70212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14560 : Forces 13 101 8 [1,3,0,0,0,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step32749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32750⟩, step32751⟩, step32752⟩, step32753⟩, True.intro⟩, True.intro⟩, step32754⟩, True.intro⟩, step32755⟩, True.intro⟩
  decide +kernel

theorem step32756 : Forces 13 101 9 [1,3,0,0,0,0,5,0,7,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step70213 : Forces 13 101 10 [1,3,8,0,0,0,5,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a278a41852082902),(1,p 0x64c5a862d24c941c89e68841842082102),(1,p 0x3262d44c841c79a2908)] ?_
  decide +kernel

theorem step70214 : Forces 13 101 10 [1,3,8,9,0,0,5,0,7,6,0,2] [] Required := by
  refine priced 5001 [(278,p 0x3262d431692a520e54f1ca40a51852882942),(833,p 0x3262d44c841c79a2948)] ?_
  decide +kernel

theorem step127631 : Forces 13 101 11 [1,3,8,0,9,0,5,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step127632 : Forces 13 101 11 [1,3,8,10,9,0,5,0,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step415094 : Forces 13 101 15 [1,3,8,0,9,10,5,0,7,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step415095 : Forces 13 101 15 [1,3,8,14,9,10,5,0,7,6,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a)] ?_
  decide +kernel

theorem step415096 : Forces 13 101 15 [1,3,8,0,9,10,5,14,7,6,0,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step449664 : Forces 13 101 18 [1,3,8,0,9,10,5,0,7,6,14,2] [17] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step449665 : Forces 13 101 18 [1,3,8,17,9,10,5,0,7,6,14,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step449666 : Forces 13 101 18 [1,3,8,0,9,10,5,17,7,6,14,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step446040 : Forces 13 101 17 [1,3,8,0,9,10,5,0,7,6,14,2] [] Required := by
  refine splitGap ?_ step449664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436800 : Forces 13 101 16 [1,3,8,0,9,10,5,0,7,6,14,2] [] Required := by
  refine advance 10 12 ?_ step446040
  decide +kernel

theorem step415097 : Forces 13 101 15 [1,3,8,0,9,10,5,0,7,6,14,2] [] Required := by
  refine advance 5 7 ?_ step436800
  decide +kernel

theorem step370960 : Forces 13 101 14 [1,3,8,0,9,10,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step415094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415096⟩, True.intro⟩, True.intro⟩, step415097⟩, True.intro⟩
  decide +kernel

theorem step292232 : Forces 13 101 13 [1,3,8,0,9,10,5,0,7,6,0,2] [] Required := by
  refine advance 8 10 ?_ step370960
  decide +kernel

theorem step201742 : Forces 13 101 12 [1,3,8,0,9,10,5,0,7,6,0,2] [] Required := by
  refine advance 0 3 ?_ step292232
  decide +kernel

theorem step127633 : Forces 13 101 11 [1,3,8,0,9,10,5,0,7,6,0,2] [] Required := by
  refine advance 1 3 ?_ step201742
  decide +kernel

theorem step127634 : Forces 13 101 11 [1,3,8,0,9,0,5,10,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step127635 : Forces 13 101 11 [1,3,8,0,9,0,5,0,7,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70215 : Forces 13 101 10 [1,3,8,0,9,0,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step127631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127632⟩, True.intro⟩, step127633⟩, True.intro⟩, step127634⟩, True.intro⟩, True.intro⟩, step127635⟩, True.intro⟩
  decide +kernel

theorem step127636 : Forces 13 101 11 [1,3,8,0,0,9,5,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step127637 : Forces 13 101 11 [1,3,8,10,0,9,5,0,7,6,0,2] [] Required := by
  refine priced 11 [(1,p 0x19316a18b495290712830f18a40a51852882942),(2,p 0x18b588420294a),(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step436801 : Forces 13 101 16 [1,3,8,0,10,9,5,0,7,6,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step436802 : Forces 13 101 16 [1,3,8,15,10,9,5,0,7,6,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a)] ?_
  decide +kernel

theorem step436803 : Forces 13 101 16 [1,3,8,0,10,9,5,15,7,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0xc98b50c5a468a41842082102),(834,p 0xc98b50c5a458841842082102)] ?_
  decide +kernel

theorem step446041 : Forces 13 101 17 [1,3,8,0,10,9,5,0,7,6,15,2] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step446042 : Forces 13 101 17 [1,3,8,16,10,9,5,0,7,6,15,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step446043 : Forces 13 101 17 [1,3,8,0,10,9,5,16,7,6,15,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step436804 : Forces 13 101 16 [1,3,8,0,10,9,5,0,7,6,15,2] [] Required := by
  refine splitGap ?_ step446041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415098 : Forces 13 101 15 [1,3,8,0,10,9,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step436801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436803⟩, True.intro⟩, True.intro⟩, step436804⟩, True.intro⟩
  decide +kernel

theorem step370961 : Forces 13 101 14 [1,3,8,0,10,9,5,0,7,6,0,2] [] Required := by
  refine advance 5 7 ?_ step415098
  decide +kernel

theorem step292233 : Forces 13 101 13 [1,3,8,0,10,9,5,0,7,6,0,2] [] Required := by
  refine advance 8 10 ?_ step370961
  decide +kernel

theorem step201743 : Forces 13 101 12 [1,3,8,0,10,9,5,0,7,6,0,2] [] Required := by
  refine advance 0 3 ?_ step292233
  decide +kernel

theorem step127638 : Forces 13 101 11 [1,3,8,0,10,9,5,0,7,6,0,2] [] Required := by
  refine advance 1 3 ?_ step201743
  decide +kernel

theorem step127639 : Forces 13 101 11 [1,3,8,0,0,9,5,10,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step127640 : Forces 13 101 11 [1,3,8,0,0,9,5,0,7,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70216 : Forces 13 101 10 [1,3,8,0,0,9,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step127636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127637⟩, step127638⟩, True.intro⟩, True.intro⟩, step127639⟩, True.intro⟩, True.intro⟩, step127640⟩, True.intro⟩
  decide +kernel

theorem step70217 : Forces 13 101 10 [1,3,8,0,0,0,5,9,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a278a41852082902),(1,p 0xc98b50c5a489e68841842082102),(1,p 0x64c5a879a2908)] ?_
  decide +kernel

theorem step70218 : Forces 13 101 10 [1,3,8,0,0,0,5,0,7,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32757 : Forces 13 101 9 [1,3,8,0,0,0,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step70213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70214⟩, step70215⟩, step70216⟩, True.intro⟩, step70217⟩, True.intro⟩, True.intro⟩, step70218⟩, True.intro⟩
  decide +kernel

theorem step70219 : Forces 13 101 10 [1,3,0,8,0,0,5,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step70220 : Forces 13 101 10 [1,3,9,8,0,0,5,0,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step127641 : Forces 13 101 11 [1,3,0,8,9,0,5,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step127642 : Forces 13 101 11 [1,3,10,8,9,0,5,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step201744 : Forces 13 101 12 [1,3,0,8,9,10,5,0,7,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201745 : Forces 13 101 12 [1,3,11,8,9,10,5,0,7,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step201746 : Forces 13 101 12 [1,3,0,8,9,10,5,11,7,6,0,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step201747 : Forces 13 101 12 [1,3,0,8,9,10,5,0,7,6,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step127643 : Forces 13 101 11 [1,3,0,8,9,10,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step201744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201746⟩, True.intro⟩, True.intro⟩, step201747⟩, True.intro⟩
  decide +kernel

theorem step127644 : Forces 13 101 11 [1,3,0,8,9,0,5,10,7,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step201748 : Forces 13 101 12 [1,3,0,8,9,0,5,0,7,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201749 : Forces 13 101 12 [1,3,11,8,9,0,5,0,7,6,10,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step201750 : Forces 13 101 12 [1,3,0,8,9,11,5,0,7,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step201751 : Forces 13 101 12 [1,3,0,8,9,0,5,11,7,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step127645 : Forces 13 101 11 [1,3,0,8,9,0,5,0,7,6,10,2] [] Required := by
  refine splitGap ?_ step201748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201749⟩, True.intro⟩, True.intro⟩, step201750⟩, True.intro⟩, step201751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70221 : Forces 13 101 10 [1,3,0,8,9,0,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step127641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127642⟩, True.intro⟩, True.intro⟩, step127643⟩, True.intro⟩, step127644⟩, True.intro⟩, True.intro⟩, step127645⟩, True.intro⟩
  decide +kernel

theorem step70222 : Forces 13 101 10 [1,3,0,8,0,9,5,0,7,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step70223 : Forces 13 101 10 [1,3,0,8,0,0,5,9,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step127646 : Forces 13 101 11 [1,3,0,8,0,0,5,0,7,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step127647 : Forces 13 101 11 [1,3,10,8,0,0,5,0,7,6,9,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step292234 : Forces 13 101 13 [1,3,0,8,10,0,5,0,7,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292235 : Forces 13 101 13 [1,3,12,8,10,0,5,0,7,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292236 : Forces 13 101 13 [1,3,0,8,10,12,5,0,7,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step292237 : Forces 13 101 13 [1,3,0,8,10,0,5,12,7,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201752 : Forces 13 101 12 [1,3,0,8,10,0,5,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step292234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292235⟩, True.intro⟩, True.intro⟩, step292236⟩, True.intro⟩, step292237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127648 : Forces 13 101 11 [1,3,0,8,10,0,5,0,7,6,9,2] [] Required := by
  refine advance 10 12 ?_ step201752
  decide +kernel

theorem step127649 : Forces 13 101 11 [1,3,0,8,0,10,5,0,7,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step127650 : Forces 13 101 11 [1,3,0,8,0,0,5,10,7,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step70224 : Forces 13 101 10 [1,3,0,8,0,0,5,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step127646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127647⟩, True.intro⟩, step127648⟩, step127649⟩, True.intro⟩, step127650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32758 : Forces 13 101 9 [1,3,0,8,0,0,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step70219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70220⟩, True.intro⟩, step70221⟩, step70222⟩, True.intro⟩, step70223⟩, True.intro⟩, True.intro⟩, step70224⟩, True.intro⟩
  decide +kernel

theorem step70225 : Forces 13 101 10 [1,3,0,0,8,0,5,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step70226 : Forces 13 101 10 [1,3,9,0,8,0,5,0,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step127651 : Forces 13 101 11 [1,3,0,9,8,0,5,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step127652 : Forces 13 101 11 [1,3,10,9,8,0,5,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step201753 : Forces 13 101 12 [1,3,0,9,8,10,5,0,7,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201754 : Forces 13 101 12 [1,3,11,9,8,10,5,0,7,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step201755 : Forces 13 101 12 [1,3,0,9,8,10,5,11,7,6,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step201756 : Forces 13 101 12 [1,3,0,9,8,10,5,0,7,6,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step127653 : Forces 13 101 11 [1,3,0,9,8,10,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step201753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201755⟩, True.intro⟩, True.intro⟩, step201756⟩, True.intro⟩
  decide +kernel

theorem step127654 : Forces 13 101 11 [1,3,0,9,8,0,5,10,7,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step201757 : Forces 13 101 12 [1,3,0,9,8,0,5,0,7,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201758 : Forces 13 101 12 [1,3,11,9,8,0,5,0,7,6,10,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step201759 : Forces 13 101 12 [1,3,0,9,8,11,5,0,7,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step201760 : Forces 13 101 12 [1,3,0,9,8,0,5,11,7,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step127655 : Forces 13 101 11 [1,3,0,9,8,0,5,0,7,6,10,2] [] Required := by
  refine splitGap ?_ step201757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201758⟩, True.intro⟩, True.intro⟩, step201759⟩, True.intro⟩, step201760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70227 : Forces 13 101 10 [1,3,0,9,8,0,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step127651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127652⟩, True.intro⟩, True.intro⟩, step127653⟩, True.intro⟩, step127654⟩, True.intro⟩, True.intro⟩, step127655⟩, True.intro⟩
  decide +kernel

theorem step127656 : Forces 13 101 11 [1,3,0,0,8,9,5,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step127657 : Forces 13 101 11 [1,3,10,0,8,9,5,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step201761 : Forces 13 101 12 [1,3,0,10,8,9,5,0,7,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201762 : Forces 13 101 12 [1,3,11,10,8,9,5,0,7,6,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step201763 : Forces 13 101 12 [1,3,0,10,8,9,5,11,7,6,0,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step201764 : Forces 13 101 12 [1,3,0,10,8,9,5,0,7,6,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step127658 : Forces 13 101 11 [1,3,0,10,8,9,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step201761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201763⟩, True.intro⟩, True.intro⟩, step201764⟩, True.intro⟩
  decide +kernel

theorem step127659 : Forces 13 101 11 [1,3,0,0,8,9,5,10,7,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step201765 : Forces 13 101 12 [1,3,0,0,8,9,5,0,7,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step201766 : Forces 13 101 12 [1,3,11,0,8,9,5,0,7,6,10,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step436805 : Forces 13 101 16 [1,3,0,11,8,9,5,0,7,6,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step436806 : Forces 13 101 16 [1,3,15,11,8,9,5,0,7,6,10,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436807 : Forces 13 101 16 [1,3,0,11,8,9,5,15,7,6,10,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step415099 : Forces 13 101 15 [1,3,0,11,8,9,5,0,7,6,10,2] [] Required := by
  refine splitGap ?_ step436805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370962 : Forces 13 101 14 [1,3,0,11,8,9,5,0,7,6,10,2] [] Required := by
  refine advance 5 7 ?_ step415099
  decide +kernel

theorem step292238 : Forces 13 101 13 [1,3,0,11,8,9,5,0,7,6,10,2] [] Required := by
  refine advance 8 10 ?_ step370962
  decide +kernel

theorem step201767 : Forces 13 101 12 [1,3,0,11,8,9,5,0,7,6,10,2] [] Required := by
  refine advance 10 12 ?_ step292238
  decide +kernel

theorem step201768 : Forces 13 101 12 [1,3,0,0,8,9,5,11,7,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step127660 : Forces 13 101 11 [1,3,0,0,8,9,5,0,7,6,10,2] [] Required := by
  refine splitGap ?_ step201765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201766⟩, step201767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70228 : Forces 13 101 10 [1,3,0,0,8,9,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step127656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127657⟩, step127658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127659⟩, True.intro⟩, True.intro⟩, step127660⟩, True.intro⟩
  decide +kernel

theorem step70229 : Forces 13 101 10 [1,3,0,0,8,0,5,9,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step127661 : Forces 13 101 11 [1,3,0,0,8,0,5,0,7,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step127662 : Forces 13 101 11 [1,3,10,0,8,0,5,0,7,6,9,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step292239 : Forces 13 101 13 [1,3,0,10,8,0,5,0,7,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292240 : Forces 13 101 13 [1,3,12,10,8,0,5,0,7,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292241 : Forces 13 101 13 [1,3,0,10,8,12,5,0,7,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step292242 : Forces 13 101 13 [1,3,0,10,8,0,5,12,7,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201769 : Forces 13 101 12 [1,3,0,10,8,0,5,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step292239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292240⟩, True.intro⟩, True.intro⟩, step292241⟩, True.intro⟩, step292242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127663 : Forces 13 101 11 [1,3,0,10,8,0,5,0,7,6,9,2] [] Required := by
  refine advance 10 12 ?_ step201769
  decide +kernel

theorem step127664 : Forces 13 101 11 [1,3,0,0,8,10,5,0,7,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step127665 : Forces 13 101 11 [1,3,0,0,8,0,5,10,7,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step70230 : Forces 13 101 10 [1,3,0,0,8,0,5,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step127661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127662⟩, step127663⟩, True.intro⟩, step127664⟩, True.intro⟩, step127665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32759 : Forces 13 101 9 [1,3,0,0,8,0,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step70225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70226⟩, step70227⟩, True.intro⟩, step70228⟩, True.intro⟩, step70229⟩, True.intro⟩, True.intro⟩, step70230⟩, True.intro⟩
  decide +kernel

theorem step32760 : Forces 13 101 9 [1,3,0,0,0,8,5,0,7,6,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step32761 : Forces 13 101 9 [1,3,0,0,0,0,5,8,7,6,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step70231 : Forces 13 101 10 [1,3,0,0,0,0,5,0,7,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step70232 : Forces 13 101 10 [1,3,9,0,0,0,5,0,7,6,8,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step201770 : Forces 13 101 12 [1,3,0,9,0,0,5,0,7,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201771 : Forces 13 101 12 [1,3,11,9,0,0,5,0,7,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step292243 : Forces 13 101 13 [1,3,0,9,11,0,5,0,7,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292244 : Forces 13 101 13 [1,3,12,9,11,0,5,0,7,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step292245 : Forces 13 101 13 [1,3,0,9,11,12,5,0,7,6,8,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step292246 : Forces 13 101 13 [1,3,0,9,11,0,5,12,7,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step201772 : Forces 13 101 12 [1,3,0,9,11,0,5,0,7,6,8,2] [] Required := by
  refine splitGap ?_ step292243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292244⟩, True.intro⟩, True.intro⟩, step292245⟩, True.intro⟩, step292246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201773 : Forces 13 101 12 [1,3,0,9,0,11,5,0,7,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step201774 : Forces 13 101 12 [1,3,0,9,0,0,5,11,7,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step127666 : Forces 13 101 11 [1,3,0,9,0,0,5,0,7,6,8,2] [] Required := by
  refine splitGap ?_ step201770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201771⟩, True.intro⟩, step201772⟩, step201773⟩, True.intro⟩, step201774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70233 : Forces 13 101 10 [1,3,0,9,0,0,5,0,7,6,8,2] [] Required := by
  refine advance 10 12 ?_ step127666
  decide +kernel

theorem step70234 : Forces 13 101 10 [1,3,0,0,9,0,5,0,7,6,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step70235 : Forces 13 101 10 [1,3,0,0,0,9,5,0,7,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step70236 : Forces 13 101 10 [1,3,0,0,0,0,5,9,7,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step32762 : Forces 13 101 9 [1,3,0,0,0,0,5,0,7,6,8,2] [] Required := by
  refine splitGap ?_ step70231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70232⟩, step70233⟩, step70234⟩, step70235⟩, True.intro⟩, step70236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14561 : Forces 13 101 8 [1,3,0,0,0,0,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step32756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32757⟩, step32758⟩, step32759⟩, step32760⟩, True.intro⟩, step32761⟩, True.intro⟩, True.intro⟩, step32762⟩, True.intro⟩
  decide +kernel

end Pure13L101
