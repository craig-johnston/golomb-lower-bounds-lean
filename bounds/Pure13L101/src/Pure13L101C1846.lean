import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45543 : Forces 13 101 9 [2,1,0,0,0,0,7,6,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step45544 : Forces 13 101 9 [2,1,8,0,0,0,7,6,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157225 : Forces 13 101 11 [2,1,0,8,0,0,7,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step157226 : Forces 13 101 11 [2,1,10,8,0,0,7,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step239761 : Forces 13 101 12 [2,1,0,8,10,0,7,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step239762 : Forces 13 101 12 [2,1,11,8,10,0,7,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step239763 : Forces 13 101 12 [2,1,0,8,10,11,7,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step335208 : Forces 13 101 13 [2,1,0,8,10,0,7,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step335209 : Forces 13 101 13 [2,1,12,8,10,0,7,6,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step429434 : Forces 13 101 15 [2,1,0,8,10,12,7,6,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429435 : Forces 13 101 15 [2,1,14,8,10,12,7,6,11,0,5,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step429436 : Forces 13 101 15 [2,1,0,8,10,12,7,6,11,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step396870 : Forces 13 101 14 [2,1,0,8,10,12,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step429434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335210 : Forces 13 101 13 [2,1,0,8,10,12,7,6,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step396870
  decide +kernel

theorem step335211 : Forces 13 101 13 [2,1,0,8,10,0,7,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239764 : Forces 13 101 12 [2,1,0,8,10,0,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step335208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335209⟩, True.intro⟩, True.intro⟩, step335210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335212 : Forces 13 101 13 [2,1,0,8,10,0,7,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step335213 : Forces 13 101 13 [2,1,12,8,10,0,7,6,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step429437 : Forces 13 101 15 [2,1,0,8,10,12,7,6,0,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429438 : Forces 13 101 15 [2,1,14,8,10,12,7,6,0,11,5,4] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step429439 : Forces 13 101 15 [2,1,0,8,10,12,7,6,14,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step396871 : Forces 13 101 14 [2,1,0,8,10,12,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step429437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335214 : Forces 13 101 13 [2,1,0,8,10,12,7,6,0,11,5,4] [] Required := by
  refine advance 6 8 ?_ step396871
  decide +kernel

theorem step335215 : Forces 13 101 13 [2,1,0,8,10,0,7,6,12,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239765 : Forces 13 101 12 [2,1,0,8,10,0,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335213⟩, True.intro⟩, True.intro⟩, step335214⟩, True.intro⟩, True.intro⟩, step335215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157227 : Forces 13 101 11 [2,1,0,8,10,0,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239762⟩, True.intro⟩, True.intro⟩, step239763⟩, True.intro⟩, True.intro⟩, step239764⟩, step239765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239766 : Forces 13 101 12 [2,1,0,8,0,10,7,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239767 : Forces 13 101 12 [2,1,11,8,0,10,7,6,0,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step335216 : Forces 13 101 13 [2,1,0,8,11,10,7,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335217 : Forces 13 101 13 [2,1,12,8,11,10,7,6,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step429440 : Forces 13 101 15 [2,1,0,8,11,10,7,6,12,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429441 : Forces 13 101 15 [2,1,14,8,11,10,7,6,12,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step429442 : Forces 13 101 15 [2,1,0,8,11,10,7,6,12,14,5,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step396872 : Forces 13 101 14 [2,1,0,8,11,10,7,6,12,0,5,4] [] Required := by
  refine splitGap ?_ step429440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335218 : Forces 13 101 13 [2,1,0,8,11,10,7,6,12,0,5,4] [] Required := by
  refine advance 6 8 ?_ step396872
  decide +kernel

theorem step335219 : Forces 13 101 13 [2,1,0,8,11,10,7,6,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step239768 : Forces 13 101 12 [2,1,0,8,11,10,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step335216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335218⟩, step335219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239769 : Forces 13 101 12 [2,1,0,8,0,10,7,6,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step335220 : Forces 13 101 13 [2,1,0,8,0,10,7,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step335221 : Forces 13 101 13 [2,1,12,8,0,10,7,6,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step335222 : Forces 13 101 13 [2,1,0,8,12,10,7,6,0,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step335223 : Forces 13 101 13 [2,1,0,8,0,10,7,6,12,11,5,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step239770 : Forces 13 101 12 [2,1,0,8,0,10,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335221⟩, True.intro⟩, step335222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157228 : Forces 13 101 11 [2,1,0,8,0,10,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239767⟩, True.intro⟩, step239768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239769⟩, step239770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239771 : Forces 13 101 12 [2,1,0,8,0,0,7,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239772 : Forces 13 101 12 [2,1,11,8,0,0,7,6,10,0,5,4] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step335224 : Forces 13 101 13 [2,1,0,8,11,0,7,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step335225 : Forces 13 101 13 [2,1,12,8,11,0,7,6,10,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step335226 : Forces 13 101 13 [2,1,0,8,11,12,7,6,10,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step335227 : Forces 13 101 13 [2,1,0,8,11,0,7,6,10,12,5,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step239773 : Forces 13 101 12 [2,1,0,8,11,0,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335225⟩, True.intro⟩, True.intro⟩, step335226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335228 : Forces 13 101 13 [2,1,0,8,0,11,7,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335229 : Forces 13 101 13 [2,1,12,8,0,11,7,6,10,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step335230 : Forces 13 101 13 [2,1,0,8,12,11,7,6,10,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step335231 : Forces 13 101 13 [2,1,0,8,0,11,7,6,10,12,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step239774 : Forces 13 101 12 [2,1,0,8,0,11,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335229⟩, True.intro⟩, step335230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239775 : Forces 13 101 12 [2,1,0,8,0,0,7,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157229 : Forces 13 101 11 [2,1,0,8,0,0,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step239771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239772⟩, True.intro⟩, step239773⟩, step239774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239776 : Forces 13 101 12 [2,1,0,8,0,0,7,6,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step239777 : Forces 13 101 12 [2,1,11,8,0,0,7,6,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step239778 : Forces 13 101 12 [2,1,0,8,11,0,7,6,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step335232 : Forces 13 101 13 [2,1,0,8,0,11,7,6,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step335233 : Forces 13 101 13 [2,1,12,8,0,11,7,6,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step429443 : Forces 13 101 15 [2,1,0,8,12,11,7,6,0,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429444 : Forces 13 101 15 [2,1,14,8,12,11,7,6,0,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429445 : Forces 13 101 15 [2,1,0,8,12,11,7,6,14,10,5,4] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step396873 : Forces 13 101 14 [2,1,0,8,12,11,7,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step429443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335234 : Forces 13 101 13 [2,1,0,8,12,11,7,6,0,10,5,4] [] Required := by
  refine advance 6 8 ?_ step396873
  decide +kernel

theorem step335235 : Forces 13 101 13 [2,1,0,8,0,11,7,6,12,10,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step239779 : Forces 13 101 12 [2,1,0,8,0,11,7,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step335232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335233⟩, True.intro⟩, step335234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239780 : Forces 13 101 12 [2,1,0,8,0,0,7,6,11,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157230 : Forces 13 101 11 [2,1,0,8,0,0,7,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step239776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239777⟩, True.intro⟩, step239778⟩, step239779⟩, True.intro⟩, True.intro⟩, step239780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93720 : Forces 13 101 10 [2,1,0,8,0,0,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step157225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157226⟩, True.intro⟩, step157227⟩, step157228⟩, True.intro⟩, True.intro⟩, step157229⟩, step157230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45545 : Forces 13 101 9 [2,1,0,8,0,0,7,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93720
  decide +kernel

theorem step157231 : Forces 13 101 11 [2,1,0,0,8,0,7,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step157232 : Forces 13 101 11 [2,1,10,0,8,0,7,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step239781 : Forces 13 101 12 [2,1,0,10,8,0,7,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step239782 : Forces 13 101 12 [2,1,11,10,8,0,7,6,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step239783 : Forces 13 101 12 [2,1,0,10,8,11,7,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step335236 : Forces 13 101 13 [2,1,0,10,8,0,7,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step335237 : Forces 13 101 13 [2,1,12,10,8,0,7,6,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step335238 : Forces 13 101 13 [2,1,0,10,8,12,7,6,11,0,5,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step335239 : Forces 13 101 13 [2,1,0,10,8,0,7,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239784 : Forces 13 101 12 [2,1,0,10,8,0,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step335236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335237⟩, True.intro⟩, True.intro⟩, step335238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335240 : Forces 13 101 13 [2,1,0,10,8,0,7,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step335241 : Forces 13 101 13 [2,1,12,10,8,0,7,6,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step335242 : Forces 13 101 13 [2,1,0,10,8,12,7,6,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step335243 : Forces 13 101 13 [2,1,0,10,8,0,7,6,12,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239785 : Forces 13 101 12 [2,1,0,10,8,0,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335241⟩, True.intro⟩, True.intro⟩, step335242⟩, True.intro⟩, True.intro⟩, step335243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157233 : Forces 13 101 11 [2,1,0,10,8,0,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239782⟩, True.intro⟩, True.intro⟩, step239783⟩, True.intro⟩, True.intro⟩, step239784⟩, step239785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239786 : Forces 13 101 12 [2,1,0,0,8,10,7,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239787 : Forces 13 101 12 [2,1,11,0,8,10,7,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step335244 : Forces 13 101 13 [2,1,0,11,8,10,7,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335245 : Forces 13 101 13 [2,1,12,11,8,10,7,6,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step335246 : Forces 13 101 13 [2,1,0,11,8,10,7,6,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step335247 : Forces 13 101 13 [2,1,0,11,8,10,7,6,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239788 : Forces 13 101 12 [2,1,0,11,8,10,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step335244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335246⟩, step335247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239789 : Forces 13 101 12 [2,1,0,0,8,10,7,6,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step335248 : Forces 13 101 13 [2,1,0,0,8,10,7,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step335249 : Forces 13 101 13 [2,1,12,0,8,10,7,6,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step335250 : Forces 13 101 13 [2,1,0,12,8,10,7,6,0,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step335251 : Forces 13 101 13 [2,1,0,0,8,10,7,6,12,11,5,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step239790 : Forces 13 101 12 [2,1,0,0,8,10,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335249⟩, step335250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157234 : Forces 13 101 11 [2,1,0,0,8,10,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239787⟩, step239788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239789⟩, step239790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239791 : Forces 13 101 12 [2,1,0,0,8,0,7,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step239792 : Forces 13 101 12 [2,1,11,0,8,0,7,6,10,0,5,4] [] Required := by
  refine priced 2 [(1,p 0x16a5063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step335252 : Forces 13 101 13 [2,1,0,11,8,0,7,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step335253 : Forces 13 101 13 [2,1,12,11,8,0,7,6,10,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step335254 : Forces 13 101 13 [2,1,0,11,8,12,7,6,10,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step335255 : Forces 13 101 13 [2,1,0,11,8,0,7,6,10,12,5,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step239793 : Forces 13 101 12 [2,1,0,11,8,0,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335253⟩, True.intro⟩, True.intro⟩, step335254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335256 : Forces 13 101 13 [2,1,0,0,8,11,7,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335257 : Forces 13 101 13 [2,1,12,0,8,11,7,6,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step335258 : Forces 13 101 13 [2,1,0,12,8,11,7,6,10,0,5,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step335259 : Forces 13 101 13 [2,1,0,0,8,11,7,6,10,12,5,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step239794 : Forces 13 101 12 [2,1,0,0,8,11,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335257⟩, step335258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239795 : Forces 13 101 12 [2,1,0,0,8,0,7,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157235 : Forces 13 101 11 [2,1,0,0,8,0,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step239791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239792⟩, step239793⟩, True.intro⟩, step239794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239796 : Forces 13 101 12 [2,1,0,0,8,0,7,6,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step239797 : Forces 13 101 12 [2,1,11,0,8,0,7,6,0,10,5,4] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step239798 : Forces 13 101 12 [2,1,0,11,8,0,7,6,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step239799 : Forces 13 101 12 [2,1,0,0,8,11,7,6,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step239800 : Forces 13 101 12 [2,1,0,0,8,0,7,6,11,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157236 : Forces 13 101 11 [2,1,0,0,8,0,7,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step239796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239797⟩, step239798⟩, True.intro⟩, step239799⟩, True.intro⟩, True.intro⟩, step239800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93721 : Forces 13 101 10 [2,1,0,0,8,0,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step157231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157232⟩, step157233⟩, True.intro⟩, step157234⟩, True.intro⟩, True.intro⟩, step157235⟩, step157236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45546 : Forces 13 101 9 [2,1,0,0,8,0,7,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93721
  decide +kernel

theorem step157237 : Forces 13 101 11 [2,1,0,0,0,8,7,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step157238 : Forces 13 101 11 [2,1,10,0,0,8,7,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step239801 : Forces 13 101 12 [2,1,0,10,0,8,7,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239802 : Forces 13 101 12 [2,1,11,10,0,8,7,6,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step239803 : Forces 13 101 12 [2,1,0,10,11,8,7,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step335260 : Forces 13 101 13 [2,1,0,10,0,8,7,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335261 : Forces 13 101 13 [2,1,12,10,0,8,7,6,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step429446 : Forces 13 101 15 [2,1,0,10,12,8,7,6,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429447 : Forces 13 101 15 [2,1,14,10,12,8,7,6,11,0,5,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step429448 : Forces 13 101 15 [2,1,0,10,12,8,7,6,11,14,5,4] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step396874 : Forces 13 101 14 [2,1,0,10,12,8,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step429446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335262 : Forces 13 101 13 [2,1,0,10,12,8,7,6,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step396874
  decide +kernel

theorem step335263 : Forces 13 101 13 [2,1,0,10,0,8,7,6,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239804 : Forces 13 101 12 [2,1,0,10,0,8,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step335260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335261⟩, True.intro⟩, step335262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335264 : Forces 13 101 13 [2,1,0,10,0,8,7,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step335265 : Forces 13 101 13 [2,1,12,10,0,8,7,6,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step335266 : Forces 13 101 13 [2,1,0,10,12,8,7,6,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step335267 : Forces 13 101 13 [2,1,0,10,0,8,7,6,12,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step239805 : Forces 13 101 12 [2,1,0,10,0,8,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335265⟩, True.intro⟩, step335266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157239 : Forces 13 101 11 [2,1,0,10,0,8,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239802⟩, True.intro⟩, step239803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239804⟩, step239805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239806 : Forces 13 101 12 [2,1,0,0,10,8,7,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239807 : Forces 13 101 12 [2,1,11,0,10,8,7,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step239808 : Forces 13 101 12 [2,1,0,11,10,8,7,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step335268 : Forces 13 101 13 [2,1,0,0,10,8,7,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335269 : Forces 13 101 13 [2,1,12,0,10,8,7,6,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step429449 : Forces 13 101 15 [2,1,0,12,10,8,7,6,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429450 : Forces 13 101 15 [2,1,14,12,10,8,7,6,11,0,5,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step429451 : Forces 13 101 15 [2,1,0,12,10,8,7,6,11,14,5,4] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step396875 : Forces 13 101 14 [2,1,0,12,10,8,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step429449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335270 : Forces 13 101 13 [2,1,0,12,10,8,7,6,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step396875
  decide +kernel

theorem step335271 : Forces 13 101 13 [2,1,0,0,10,8,7,6,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239809 : Forces 13 101 12 [2,1,0,0,10,8,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step335268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335269⟩, step335270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335272 : Forces 13 101 13 [2,1,0,0,10,8,7,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step335273 : Forces 13 101 13 [2,1,12,0,10,8,7,6,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step429452 : Forces 13 101 15 [2,1,0,12,10,8,7,6,0,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429453 : Forces 13 101 15 [2,1,14,12,10,8,7,6,0,11,5,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step429454 : Forces 13 101 15 [2,1,0,12,10,8,7,6,14,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step396876 : Forces 13 101 14 [2,1,0,12,10,8,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step429452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335274 : Forces 13 101 13 [2,1,0,12,10,8,7,6,0,11,5,4] [] Required := by
  refine advance 6 8 ?_ step396876
  decide +kernel

theorem step335275 : Forces 13 101 13 [2,1,0,0,10,8,7,6,12,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239810 : Forces 13 101 12 [2,1,0,0,10,8,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335273⟩, step335274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157240 : Forces 13 101 11 [2,1,0,0,10,8,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239807⟩, step239808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239809⟩, step239810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239811 : Forces 13 101 12 [2,1,0,0,0,8,7,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239812 : Forces 13 101 12 [2,1,11,0,0,8,7,6,10,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step335276 : Forces 13 101 13 [2,1,0,11,0,8,7,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335277 : Forces 13 101 13 [2,1,12,11,0,8,7,6,10,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step335278 : Forces 13 101 13 [2,1,0,11,12,8,7,6,10,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step335279 : Forces 13 101 13 [2,1,0,11,0,8,7,6,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239813 : Forces 13 101 12 [2,1,0,11,0,8,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335277⟩, True.intro⟩, step335278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335280 : Forces 13 101 13 [2,1,0,0,11,8,7,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335281 : Forces 13 101 13 [2,1,12,0,11,8,7,6,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step335282 : Forces 13 101 13 [2,1,0,12,11,8,7,6,10,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step335283 : Forces 13 101 13 [2,1,0,0,11,8,7,6,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239814 : Forces 13 101 12 [2,1,0,0,11,8,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335281⟩, step335282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239815 : Forces 13 101 12 [2,1,0,0,0,8,7,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157241 : Forces 13 101 11 [2,1,0,0,0,8,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step239811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239812⟩, step239813⟩, step239814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157242 : Forces 13 101 11 [2,1,0,0,0,8,7,6,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step93722 : Forces 13 101 10 [2,1,0,0,0,8,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step157237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157238⟩, step157239⟩, step157240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157241⟩, step157242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45547 : Forces 13 101 9 [2,1,0,0,0,8,7,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93722
  decide +kernel

theorem step157243 : Forces 13 101 11 [2,1,0,0,0,0,7,6,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step157244 : Forces 13 101 11 [2,1,10,0,0,0,7,6,8,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step239816 : Forces 13 101 12 [2,1,0,10,0,0,7,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239817 : Forces 13 101 12 [2,1,11,10,0,0,7,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step239818 : Forces 13 101 12 [2,1,0,10,11,0,7,6,8,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step335284 : Forces 13 101 13 [2,1,0,10,0,11,7,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335285 : Forces 13 101 13 [2,1,12,10,0,11,7,6,8,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step443380 : Forces 13 101 16 [2,1,0,10,12,11,7,6,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step443381 : Forces 13 101 16 [2,1,15,10,12,11,7,6,8,0,5,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step443382 : Forces 13 101 16 [2,1,0,10,12,11,7,6,8,15,5,4] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step429455 : Forces 13 101 15 [2,1,0,10,12,11,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step443380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396877 : Forces 13 101 14 [2,1,0,10,12,11,7,6,8,0,5,4] [] Required := by
  refine advance 7 9 ?_ step429455
  decide +kernel

theorem step335286 : Forces 13 101 13 [2,1,0,10,12,11,7,6,8,0,5,4] [] Required := by
  refine advance 6 8 ?_ step396877
  decide +kernel

theorem step335287 : Forces 13 101 13 [2,1,0,10,0,11,7,6,8,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step239819 : Forces 13 101 12 [2,1,0,10,0,11,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step335284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335285⟩, True.intro⟩, step335286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239820 : Forces 13 101 12 [2,1,0,10,0,0,7,6,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157245 : Forces 13 101 11 [2,1,0,10,0,0,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step239816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239817⟩, True.intro⟩, step239818⟩, step239819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157246 : Forces 13 101 11 [2,1,0,0,10,0,7,6,8,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x19314918a40c51c992629134618828c2),(714,p 0x19314918a40b51c992628f2c518828c2),(536,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step239821 : Forces 13 101 12 [2,1,0,0,0,10,7,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239822 : Forces 13 101 12 [2,1,11,0,0,10,7,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step335288 : Forces 13 101 13 [2,1,0,11,0,10,7,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335289 : Forces 13 101 13 [2,1,12,11,0,10,7,6,8,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step335290 : Forces 13 101 13 [2,1,0,11,12,10,7,6,8,0,5,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step335291 : Forces 13 101 13 [2,1,0,11,0,10,7,6,8,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step239823 : Forces 13 101 12 [2,1,0,11,0,10,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step335288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335289⟩, True.intro⟩, step335290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239824 : Forces 13 101 12 [2,1,0,0,11,10,7,6,8,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step239825 : Forces 13 101 12 [2,1,0,0,0,10,7,6,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step157247 : Forces 13 101 11 [2,1,0,0,0,10,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step239821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239822⟩, step239823⟩, step239824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157248 : Forces 13 101 11 [2,1,0,0,0,0,7,6,8,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step93723 : Forces 13 101 10 [2,1,0,0,0,0,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step157243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157244⟩, step157245⟩, step157246⟩, step157247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45548 : Forces 13 101 9 [2,1,0,0,0,0,7,6,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93723
  decide +kernel

theorem step45549 : Forces 13 101 9 [2,1,0,0,0,0,7,6,0,8,5,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step20069 : Forces 13 101 8 [2,1,0,0,0,0,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step45543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45544⟩, step45545⟩, step45546⟩, step45547⟩, True.intro⟩, True.intro⟩, step45548⟩, step45549⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
