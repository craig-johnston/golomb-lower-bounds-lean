import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25896 : Forces 13 101 9 [1,4,0,0,2,0,0,0,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step25897 : Forces 13 101 9 [1,4,8,0,2,0,0,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step25898 : Forces 13 101 9 [1,4,0,8,2,0,0,0,0,7,6,3] [] Required := by
  refine priced 9 [(1,p 0x195d344731439882c518828c2),(1,p 0x9a279a318a),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step25899 : Forces 13 101 9 [1,4,0,0,2,8,0,0,0,7,6,3] [] Required := by
  refine priced 20 [(3,p 0x174d11ce60e728d1c318818c2),(1,p 0x154511ce60e728d1c318818c2),(2,p 0x2a88e738b1c318818c2),(2,p 0x4d11ce71618c6),(5,p 0x4210)] ?_
  decide +kernel

theorem step109074 : Forces 13 101 11 [1,4,0,0,2,0,8,0,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109075 : Forces 13 101 11 [1,4,10,0,2,0,8,0,0,7,6,3] [] Required := by
  refine priced 2 [(1,p 0xaa2420e3463142908)] ?_
  decide +kernel

theorem step175803 : Forces 13 101 12 [1,4,0,10,2,0,8,0,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step175804 : Forces 13 101 12 [1,4,11,10,2,0,8,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step175805 : Forces 13 101 12 [1,4,0,10,2,11,8,0,0,7,6,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step406359 : Forces 13 101 15 [1,4,0,10,2,0,8,11,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step406360 : Forces 13 101 15 [1,4,14,10,2,0,8,11,0,7,6,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step406361 : Forces 13 101 15 [1,4,0,10,2,14,8,11,0,7,6,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step433137 : Forces 13 101 16 [1,4,0,10,2,0,8,11,14,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step433138 : Forces 13 101 16 [1,4,15,10,2,0,8,11,14,7,6,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step433139 : Forces 13 101 16 [1,4,0,10,2,15,8,11,14,7,6,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step406362 : Forces 13 101 15 [1,4,0,10,2,0,8,11,14,7,6,3] [] Required := by
  refine splitGap ?_ step433137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433138⟩, True.intro⟩, True.intro⟩, step433139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353965 : Forces 13 101 14 [1,4,0,10,2,0,8,11,0,7,6,3] [] Required := by
  refine splitGap ?_ step406359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406360⟩, True.intro⟩, True.intro⟩, step406361⟩, True.intro⟩, True.intro⟩, step406362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263828 : Forces 13 101 13 [1,4,0,10,2,0,8,11,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step353965
  decide +kernel

theorem step175806 : Forces 13 101 12 [1,4,0,10,2,0,8,11,0,7,6,3] [] Required := by
  refine advance 3 5 ?_ step263828
  decide +kernel

theorem step406363 : Forces 13 101 15 [1,4,0,10,2,0,8,0,11,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step406364 : Forces 13 101 15 [1,4,14,10,2,0,8,0,11,7,6,3] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step406365 : Forces 13 101 15 [1,4,0,10,2,14,8,0,11,7,6,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step433140 : Forces 13 101 16 [1,4,0,10,2,0,8,14,11,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step433141 : Forces 13 101 16 [1,4,15,10,2,0,8,14,11,7,6,3] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step433142 : Forces 13 101 16 [1,4,0,10,2,15,8,14,11,7,6,3] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step406366 : Forces 13 101 15 [1,4,0,10,2,0,8,14,11,7,6,3] [] Required := by
  refine splitGap ?_ step433140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433141⟩, True.intro⟩, True.intro⟩, step433142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353966 : Forces 13 101 14 [1,4,0,10,2,0,8,0,11,7,6,3] [] Required := by
  refine splitGap ?_ step406363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406364⟩, True.intro⟩, True.intro⟩, step406365⟩, True.intro⟩, step406366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263829 : Forces 13 101 13 [1,4,0,10,2,0,8,0,11,7,6,3] [] Required := by
  refine advance 9 11 ?_ step353966
  decide +kernel

theorem step175807 : Forces 13 101 12 [1,4,0,10,2,0,8,0,11,7,6,3] [] Required := by
  refine advance 3 5 ?_ step263829
  decide +kernel

theorem step109076 : Forces 13 101 11 [1,4,0,10,2,0,8,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step175803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175804⟩, True.intro⟩, True.intro⟩, step175805⟩, True.intro⟩, step175806⟩, step175807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109077 : Forces 13 101 11 [1,4,0,0,2,10,8,0,0,7,6,3] [] Required := by
  refine priced 8 [(1,p 0x2e990838b1c318818c2),(1,p 0x2a890838b1c318818c2),(1,p 0x4d121071618c6),(1,p 0x1321081618c6)] ?_
  decide +kernel

theorem step175808 : Forces 13 101 12 [1,4,0,0,2,0,8,10,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175809 : Forces 13 101 12 [1,4,11,0,2,0,8,10,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step175810 : Forces 13 101 12 [1,4,0,11,2,0,8,10,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step175811 : Forces 13 101 12 [1,4,0,0,2,11,8,10,0,7,6,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step175812 : Forces 13 101 12 [1,4,0,0,2,0,8,10,11,7,6,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step109078 : Forces 13 101 11 [1,4,0,0,2,0,8,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step175808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175809⟩, step175810⟩, True.intro⟩, step175811⟩, True.intro⟩, True.intro⟩, step175812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175813 : Forces 13 101 12 [1,4,0,0,2,0,8,0,10,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175814 : Forces 13 101 12 [1,4,11,0,2,0,8,0,10,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step175815 : Forces 13 101 12 [1,4,0,11,2,0,8,0,10,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step175816 : Forces 13 101 12 [1,4,0,0,2,11,8,0,10,7,6,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step175817 : Forces 13 101 12 [1,4,0,0,2,0,8,11,10,7,6,3] [] Required := by
  refine priced 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step109079 : Forces 13 101 11 [1,4,0,0,2,0,8,0,10,7,6,3] [] Required := by
  refine splitGap ?_ step175813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175814⟩, step175815⟩, True.intro⟩, step175816⟩, True.intro⟩, step175817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56956 : Forces 13 101 10 [1,4,0,0,2,0,8,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step109074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109075⟩, step109076⟩, True.intro⟩, step109077⟩, True.intro⟩, step109078⟩, step109079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25900 : Forces 13 101 9 [1,4,0,0,2,0,8,0,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step56956
  decide +kernel

theorem step109080 : Forces 13 101 11 [1,4,0,0,2,0,0,8,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step109081 : Forces 13 101 11 [1,4,10,0,2,0,0,8,0,7,6,3] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x12948f3463142908)] ?_
  decide +kernel

theorem step175818 : Forces 13 101 12 [1,4,0,10,2,0,0,8,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step175819 : Forces 13 101 12 [1,4,11,10,2,0,0,8,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step175820 : Forces 13 101 12 [1,4,0,10,2,11,0,8,0,7,6,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step406367 : Forces 13 101 15 [1,4,0,10,2,0,11,8,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step406368 : Forces 13 101 15 [1,4,14,10,2,0,11,8,0,7,6,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step406369 : Forces 13 101 15 [1,4,0,10,2,14,11,8,0,7,6,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step406370 : Forces 13 101 15 [1,4,0,10,2,0,11,8,14,7,6,3] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] ?_
  decide +kernel

theorem step353967 : Forces 13 101 14 [1,4,0,10,2,0,11,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step406367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406368⟩, True.intro⟩, True.intro⟩, step406369⟩, True.intro⟩, True.intro⟩, step406370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263830 : Forces 13 101 13 [1,4,0,10,2,0,11,8,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step353967
  decide +kernel

theorem step175821 : Forces 13 101 12 [1,4,0,10,2,0,11,8,0,7,6,3] [] Required := by
  refine advance 3 5 ?_ step263830
  decide +kernel

theorem step175822 : Forces 13 101 12 [1,4,0,10,2,0,0,8,11,7,6,3] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step109082 : Forces 13 101 11 [1,4,0,10,2,0,0,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step175818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175819⟩, True.intro⟩, True.intro⟩, step175820⟩, step175821⟩, True.intro⟩, step175822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175823 : Forces 13 101 12 [1,4,0,0,2,10,0,8,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step175824 : Forces 13 101 12 [1,4,11,0,2,10,0,8,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step175825 : Forces 13 101 12 [1,4,0,11,2,10,0,8,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step406371 : Forces 13 101 15 [1,4,0,0,2,10,11,8,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step406372 : Forces 13 101 15 [1,4,14,0,2,10,11,8,0,7,6,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step406373 : Forces 13 101 15 [1,4,0,14,2,10,11,8,0,7,6,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step406374 : Forces 13 101 15 [1,4,0,0,2,10,11,8,14,7,6,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step353968 : Forces 13 101 14 [1,4,0,0,2,10,11,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step406371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406372⟩, step406373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263831 : Forces 13 101 13 [1,4,0,0,2,10,11,8,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step353968
  decide +kernel

theorem step175826 : Forces 13 101 12 [1,4,0,0,2,10,11,8,0,7,6,3] [] Required := by
  refine advance 4 6 ?_ step263831
  decide +kernel

theorem step175827 : Forces 13 101 12 [1,4,0,0,2,10,0,8,11,7,6,3] [] Required := by
  refine priced 10 [(2,p 0x111ce60e728d1c318818c2),(1,p 0xe738b1c318818c2),(1,p 0x1ce71618c6)] ?_
  decide +kernel

theorem step109083 : Forces 13 101 11 [1,4,0,0,2,10,0,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step175823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175824⟩, step175825⟩, True.intro⟩, True.intro⟩, step175826⟩, True.intro⟩, step175827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175828 : Forces 13 101 12 [1,4,0,0,2,0,10,8,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175829 : Forces 13 101 12 [1,4,11,0,2,0,10,8,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step175830 : Forces 13 101 12 [1,4,0,11,2,0,10,8,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step175831 : Forces 13 101 12 [1,4,0,0,2,11,10,8,0,7,6,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step175832 : Forces 13 101 12 [1,4,0,0,2,0,10,8,11,7,6,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step109084 : Forces 13 101 11 [1,4,0,0,2,0,10,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step175828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175829⟩, step175830⟩, True.intro⟩, step175831⟩, True.intro⟩, True.intro⟩, step175832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109085 : Forces 13 101 11 [1,4,0,0,2,0,0,8,10,7,6,3] [] Required := by
  refine priced 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] ?_
  decide +kernel

theorem step56957 : Forces 13 101 10 [1,4,0,0,2,0,0,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step109080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109081⟩, step109082⟩, True.intro⟩, step109083⟩, step109084⟩, True.intro⟩, step109085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25901 : Forces 13 101 9 [1,4,0,0,2,0,0,8,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step56957
  decide +kernel

theorem step25902 : Forces 13 101 9 [1,4,0,0,2,0,0,0,8,7,6,3] [] Required := by
  refine priced 10003 [(541,p 0xcaa890628f2c518828c2),(540,p 0xaa278e628d2c318818c2),(270,p 0x9a278e628d1c318818c2),(541,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11712 : Forces 13 101 8 [1,4,0,0,2,0,0,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step25896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25897⟩, step25898⟩, True.intro⟩, step25899⟩, step25900⟩, step25901⟩, step25902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1814 : Forces 13 101 6 [1,0,4,0,2,0,0,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f1483162882),(1,p 0x32cb29a688e628d1083122082),(1,p 0xcb29a689e318a14840e1882)] ?_
  decide +kernel

theorem step1815 : Forces 13 101 6 [1,5,4,0,2,0,0,0,0,0,0,3] [] Required := by
  refine priced 10001 [(286,p 0x196595d544831468a41852082902),(571,p 0x1965955344831468a41852082902),(286,p 0x1965955344831458a41852082902),(190,p 0xcaa9a289a318a),(857,p 0xcaa9a279a318a),(191,p 0x32aa689e318c),(190,p 0x195494a439ce)] ?_
  decide +kernel

theorem step1816 : Forces 13 101 6 [1,0,4,5,2,0,0,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb29a6418a1cc4162882),(1,p 0xcb2ca69a2398a18c4122082),(1,p 0x6594d344f18c50e1882)] ?_
  decide +kernel

theorem step1817 : Forces 13 101 6 [1,0,4,0,2,5,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(333,p 0x1965965524e612728f1c831a3082),(667,p 0x196595d320e610728d1883122082),(667,p 0x195d344f1ce60e1882)] ?_
  decide +kernel

theorem step4941 : Forces 13 101 7 [1,0,4,0,2,0,5,0,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f1483162882),(1,p 0x196594c941c88e628d1083122082),(1,p 0x6594d321071e318a14840e1882)] ?_
  decide +kernel

theorem step4942 : Forces 13 101 7 [1,6,4,0,2,0,5,0,0,0,0,3] [] Required := by
  refine priced 10002 [(24,p 0xcb2cb2620e4c931478e41862083102),(288,p 0xcb2caa520e44831478c41852082902),(433,p 0xcb2caa520e44831468a41852082902),(289,p 0xcb2caa4a0e44831468a41852082902),(48,p 0x65755121071e398a),(48,p 0x1955321081a318a),(1731,p 0x6554c8420318c)] ?_
  decide +kernel

theorem step4943 : Forces 13 101 7 [1,0,4,6,2,0,5,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x659659250726418a1cc4162882),(1,p 0x659653250722398a18c4122082),(1,p 0x32ca6990838f18c50e1882)] ?_
  decide +kernel

theorem step4944 : Forces 13 101 7 [1,0,4,0,2,6,5,0,0,0,0,3] [] Required := by
  refine priced 40 [(2,p 0xcb2cb2620e290614828f1c831e3882),(1,p 0x32caa990838b14830e1882),(1,p 0xcb2aa6420e14840e1882),(1,p 0x32ca6421014840e1882),(1,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step4945 : Forces 13 101 7 [1,0,4,0,2,0,5,6,0,0,0,3] [] Required := by
  refine priced 10001 [(556,p 0xcb2c96940a49c890628d1483162882),(69,p 0xcb2b94940949c890628b1483162882),(1111,p 0xcb2a92940949c88e628b14830e1882),(139,p 0xcaa4a5218c60e1882)] ?_
  decide +kernel

theorem step4946 : Forces 13 101 7 [1,0,4,0,2,0,5,0,6,0,0,3] [] Required := by
  refine priced 9999 [(526,p 0xcb262925ca41c992628f1883162882),(1053,p 0xcb25a924c941c78e628b14830e1882),(789,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4947 : Forces 13 101 7 [1,0,4,0,2,0,5,0,0,6,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51964a41c890628d1883162882),(2,p 0xc98b5154c841c78e628b10830e1882)] ?_
  decide +kernel

theorem step11713 : Forces 13 101 8 [1,0,4,0,2,0,5,0,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step109086 : Forces 13 101 11 [1,7,4,0,2,0,5,0,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step109087 : Forces 13 101 11 [1,7,4,10,2,0,5,0,0,0,6,3] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step109088 : Forces 13 101 11 [1,7,4,0,2,10,5,0,0,0,6,3] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step109089 : Forces 13 101 11 [1,7,4,0,2,0,5,10,0,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x1964a4a04a4e44831468a41852082902),(2,p 0x5494a4318c)] ?_
  decide +kernel

theorem step353969 : Forces 13 101 14 [1,7,4,0,2,0,5,0,10,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step353970 : Forces 13 101 14 [1,7,4,13,2,0,5,0,10,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step353971 : Forces 13 101 14 [1,7,4,0,2,13,5,0,10,0,6,3] [] Required := by
  refine priced 11 [(1,p 0xc98a495250710830841478c41852082902),(4,p 0xa5284210)] ?_
  decide +kernel

theorem step406375 : Forces 13 101 15 [1,7,4,0,2,0,5,13,10,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406376 : Forces 13 101 15 [1,7,4,14,2,0,5,13,10,0,6,3] [] Required := by
  refine collision 0 5 6 9 28 ?_
  decide +kernel

theorem step433143 : Forces 13 101 16 [1,7,4,0,2,14,5,13,10,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433144 : Forces 13 101 16 [1,7,4,15,2,14,5,13,10,0,6,3] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step433145 : Forces 13 101 16 [1,7,4,0,2,14,5,13,10,15,6,3] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step406377 : Forces 13 101 15 [1,7,4,0,2,14,5,13,10,0,6,3] [] Required := by
  refine splitGap ?_ step433143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406378 : Forces 13 101 15 [1,7,4,0,2,0,5,13,10,14,6,3] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step353972 : Forces 13 101 14 [1,7,4,0,2,0,5,13,10,0,6,3] [] Required := by
  refine splitGap ?_ step406375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406376⟩, True.intro⟩, step406377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406379 : Forces 13 101 15 [1,7,4,0,2,0,5,0,10,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step406380 : Forces 13 101 15 [1,7,4,14,2,0,5,0,10,13,6,3] [] Required := by
  refine priced 18 [(1,p 0x324a0e4c83143988),(1,p 0x264a0e4473143188),(1,p 0x1321071e318a)] ?_
  decide +kernel

theorem step406381 : Forces 13 101 15 [1,7,4,0,2,14,5,0,10,13,6,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step406382 : Forces 13 101 15 [1,7,4,0,2,0,5,14,10,13,6,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step353973 : Forces 13 101 14 [1,7,4,0,2,0,5,0,10,13,6,3] [] Required := by
  refine splitGap ?_ step406379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406380⟩, True.intro⟩, step406381⟩, True.intro⟩, step406382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263832 : Forces 13 101 13 [1,7,4,0,2,0,5,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step353969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353970⟩, True.intro⟩, step353971⟩, True.intro⟩, step353972⟩, True.intro⟩, step353973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175833 : Forces 13 101 12 [1,7,4,0,2,0,5,0,10,0,6,3] [] Required := by
  refine advance 0 3 ?_ step263832
  decide +kernel

theorem step109090 : Forces 13 101 11 [1,7,4,0,2,0,5,0,10,0,6,3] [] Required := by
  refine advance 1 3 ?_ step175833
  decide +kernel

theorem step109091 : Forces 13 101 11 [1,7,4,0,2,0,5,0,0,10,6,3] [] Required := by
  refine priced 4 [(1,p 0x2a890838f1cc5162906),(2,p 0x264210)] ?_
  decide +kernel

theorem step56958 : Forces 13 101 10 [1,7,4,0,2,0,5,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step109086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109087⟩, True.intro⟩, step109088⟩, True.intro⟩, step109089⟩, step109090⟩, step109091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25903 : Forces 13 101 9 [1,7,4,0,2,0,5,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56958
  decide +kernel

theorem step11714 : Forces 13 101 8 [1,7,4,0,2,0,5,0,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step25903
  decide +kernel

theorem step11715 : Forces 13 101 8 [1,0,4,7,2,0,5,0,0,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11716 : Forces 13 101 8 [1,0,4,0,2,7,5,0,0,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step25904 : Forces 13 101 9 [1,0,4,0,2,0,5,7,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step25905 : Forces 13 101 9 [1,8,4,0,2,0,5,7,0,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step25906 : Forces 13 101 9 [1,0,4,8,2,0,5,7,0,0,6,3] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step25907 : Forces 13 101 9 [1,0,4,0,2,8,5,7,0,0,6,3] [] Required := by
  refine priced 9997 [(636,p 0x1964c4a0624e25261292911c83162882),(91,p 0x6592d2812938f1883162882),(182,p 0x32992940b14830e1882),(1091,p 0x294a0a1082)] ?_
  decide +kernel

theorem step25908 : Forces 13 101 9 [1,0,4,0,2,0,5,7,8,0,6,3] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c99262911883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step109092 : Forces 13 101 11 [1,0,4,0,2,0,5,7,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109093 : Forces 13 101 11 [1,10,4,0,2,0,5,7,0,8,6,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step109094 : Forces 13 101 11 [1,0,4,10,2,0,5,7,0,8,6,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step109095 : Forces 13 101 11 [1,0,4,0,2,10,5,7,0,8,6,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step109096 : Forces 13 101 11 [1,0,4,0,2,0,5,7,10,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step56959 : Forces 13 101 10 [1,0,4,0,2,0,5,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step109092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109093⟩, True.intro⟩, step109094⟩, True.intro⟩, step109095⟩, True.intro⟩, True.intro⟩, step109096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25909 : Forces 13 101 9 [1,0,4,0,2,0,5,7,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step56959
  decide +kernel

theorem step11717 : Forces 13 101 8 [1,0,4,0,2,0,5,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step25904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25905⟩, True.intro⟩, step25906⟩, True.intro⟩, step25907⟩, True.intro⟩, True.intro⟩, step25908⟩, step25909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25910 : Forces 13 101 9 [1,0,4,0,2,0,5,0,7,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step25911 : Forces 13 101 9 [1,8,4,0,2,0,5,0,7,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step25912 : Forces 13 101 9 [1,0,4,8,2,0,5,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step25913 : Forces 13 101 9 [1,0,4,0,2,8,5,0,7,0,6,3] [] Required := by
  refine priced 9999 [(714,p 0x193149324a0e250612828f1883162882),(536,p 0x64c524990838b14830e1882),(357,p 0x529421080e1882),(179,p 0x21080a1082),(178,p 0xa1082)] ?_
  decide +kernel

theorem step25914 : Forces 13 101 9 [1,0,4,0,2,0,5,8,7,0,6,3] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c99262911883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step25915 : Forces 13 101 9 [1,0,4,0,2,0,5,0,7,8,6,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step11718 : Forces 13 101 8 [1,0,4,0,2,0,5,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step25910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25911⟩, True.intro⟩, step25912⟩, True.intro⟩, step25913⟩, True.intro⟩, step25914⟩, True.intro⟩, step25915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11719 : Forces 13 101 8 [1,0,4,0,2,0,5,0,0,7,6,3] [] Required := by
  refine priced 10000 [(370,p 0x1964a41c890628d1483162882),(278,p 0x1954941c890628b14830e1882),(93,p 0x174c841c78e628b14830e1882),(1296,p 0x154c841c78e628b14830e1882),(93,p 0x26890838d18c50e1882)] ?_
  decide +kernel

theorem step4948 : Forces 13 101 7 [1,0,4,0,2,0,5,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step11713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11714⟩, True.intro⟩, step11715⟩, True.intro⟩, step11716⟩, True.intro⟩, step11717⟩, step11718⟩, step11719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1818 : Forces 13 101 6 [1,0,4,0,2,0,5,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step4941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4942⟩, True.intro⟩, step4943⟩, True.intro⟩, step4944⟩, True.intro⟩, step4945⟩, step4946⟩, step4947⟩, step4948⟩, True.intro⟩
  decide +kernel

theorem step4949 : Forces 13 101 7 [1,0,4,0,2,0,0,5,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f1483162882),(1,p 0x1965925282688e628d1083122082),(1,p 0x6594c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step4950 : Forces 13 101 7 [1,6,4,0,2,0,0,5,0,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0xcb2c9894154c931478c41852082902),(64,p 0xcb2c98941544831468a41852082902),(834,p 0xcb2c94941344831468a41852082902),(64,p 0xcb2c94941344831458a41852082902),(961,p 0x195494a479a318a),(577,p 0x195494a439ce),(257,p 0xa52839ce)] ?_
  decide +kernel

theorem step4951 : Forces 13 101 7 [1,0,4,6,2,0,0,5,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x65964c4a09a6418a1cc4162882),(1,p 0x6596494a09a2398a18c4122082),(1,p 0x32ca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step4952 : Forces 13 101 7 [1,0,4,0,2,6,0,5,0,0,0,3] [] Required := by
  refine priced 10000 [(789,p 0xcb2c98941324e610728d1883162882),(132,p 0xcb2a92941120e610728b14830e1882),(526,p 0xcb2a92941120e60e728b10830e1882),(132,p 0xcaa4a521ce70e1882),(132,p 0x3252941ce70e1882)] ?_
  decide +kernel

theorem step4953 : Forces 13 101 7 [1,0,4,0,2,0,6,5,0,0,0,3] [] Required := by
  refine priced 5001 [(345,p 0xcb2c96940a49c890628d1483162882),(43,p 0xcb2b94940949c890628b1483162882),(388,p 0xcb2a92940949c890628b14830e1882),(86,p 0x65525290e1882)] ?_
  decide +kernel

theorem step4954 : Forces 13 101 7 [1,0,4,0,2,0,0,5,6,0,0,3] [] Required := by
  refine priced 10002 [(1000,p 0xcb2629231482a990628d1883162882),(167,p 0x62d64d11cc50e1882)] ?_
  decide +kernel

theorem step4955 : Forces 13 101 7 [1,0,4,0,2,0,0,5,0,6,0,3] [] Required := by
  refine priced 10001 [(96,p 0xc98b51931282a992628d1883162882),(769,p 0xc98b51931282a890628d1883162882),(193,p 0xc98b515252822890628b14830e1882),(577,p 0xc98b5094a489e318a10840e1882)] ?_
  decide +kernel

theorem step11720 : Forces 13 101 8 [1,0,4,0,2,0,0,5,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step11721 : Forces 13 101 8 [1,7,4,0,2,0,0,5,0,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x32c96941344831468a41852082902),(1,p 0x5494a489a318a)] ?_
  decide +kernel

theorem step11722 : Forces 13 101 8 [1,0,4,7,2,0,0,5,0,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11723 : Forces 13 101 8 [1,0,4,0,2,7,0,5,0,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step25916 : Forces 13 101 9 [1,0,4,0,2,0,7,5,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step25917 : Forces 13 101 9 [1,8,4,0,2,0,7,5,0,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step25918 : Forces 13 101 9 [1,0,4,8,2,0,7,5,0,0,6,3] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step25919 : Forces 13 101 9 [1,0,4,0,2,8,7,5,0,0,6,3] [] Required := by
  refine priced 9997 [(636,p 0x1964c4a0624e25261292911c83162882),(91,p 0x6592d2812938f1883162882),(182,p 0x32992940b14830e1882),(1091,p 0x294a0a1082)] ?_
  decide +kernel

theorem step25920 : Forces 13 101 9 [1,0,4,0,2,0,7,5,8,0,6,3] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c99262911883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step109097 : Forces 13 101 11 [1,0,4,0,2,0,7,5,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109098 : Forces 13 101 11 [1,10,4,0,2,0,7,5,0,8,6,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step109099 : Forces 13 101 11 [1,0,4,10,2,0,7,5,0,8,6,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step109100 : Forces 13 101 11 [1,0,4,0,2,10,7,5,0,8,6,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step109101 : Forces 13 101 11 [1,0,4,0,2,0,7,5,10,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step56960 : Forces 13 101 10 [1,0,4,0,2,0,7,5,0,8,6,3] [] Required := by
  refine splitGap ?_ step109097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109098⟩, True.intro⟩, step109099⟩, True.intro⟩, step109100⟩, True.intro⟩, True.intro⟩, step109101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25921 : Forces 13 101 9 [1,0,4,0,2,0,7,5,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step56960
  decide +kernel

theorem step11724 : Forces 13 101 8 [1,0,4,0,2,0,7,5,0,0,6,3] [] Required := by
  refine splitGap ?_ step25916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25917⟩, True.intro⟩, step25918⟩, True.intro⟩, step25919⟩, True.intro⟩, True.intro⟩, step25920⟩, step25921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11725 : Forces 13 101 8 [1,0,4,0,2,0,0,5,7,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11726 : Forces 13 101 8 [1,0,4,0,2,0,0,5,0,7,6,3] [] Required := by
  refine priced 10001 [(686,p 0x1931282a890628d1883162882),(98,p 0x1931282a890628d1883122082),(589,p 0x1525282288e628b14830e1882),(392,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step4956 : Forces 13 101 7 [1,0,4,0,2,0,0,5,0,0,6,3] [] Required := by
  refine splitGap ?_ step11720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11721⟩, True.intro⟩, step11722⟩, True.intro⟩, step11723⟩, step11724⟩, True.intro⟩, step11725⟩, step11726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1819 : Forces 13 101 6 [1,0,4,0,2,0,0,5,0,0,0,3] [] Required := by
  refine splitGap ?_ step4949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4950⟩, True.intro⟩, step4951⟩, True.intro⟩, step4952⟩, step4953⟩, True.intro⟩, step4954⟩, step4955⟩, step4956⟩, True.intro⟩
  decide +kernel

end Pure13L101
