import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24650 : Forces 13 101 9 [1,2,0,0,0,0,7,6,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step24651 : Forces 13 101 9 [1,2,8,0,0,0,7,6,0,0,5,4] [] Required := by
  refine priced 10001 [(571,p 0x195494a079a58841842082102),(572,p 0x194c94a079a58841842082102),(286,p 0x194c94a079658841842082102),(1142,p 0x194c94a07962908),(572,p 0x194c94a06962108),(3143,p 0x25291a294a)] ?_
  decide +kernel

theorem step106797 : Forces 13 101 11 [1,2,0,8,0,0,7,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step106798 : Forces 13 101 11 [1,2,10,8,0,0,7,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step173099 : Forces 13 101 12 [1,2,0,8,10,0,7,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step173100 : Forces 13 101 12 [1,2,11,8,10,0,7,6,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step173101 : Forces 13 101 12 [1,2,0,8,10,11,7,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step261144 : Forces 13 101 13 [1,2,0,8,10,0,7,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261145 : Forces 13 101 13 [1,2,12,8,10,0,7,6,11,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step405490 : Forces 13 101 15 [1,2,0,8,10,12,7,6,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405491 : Forces 13 101 15 [1,2,14,8,10,12,7,6,11,0,5,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step405492 : Forces 13 101 15 [1,2,0,8,10,12,7,6,11,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step352412 : Forces 13 101 14 [1,2,0,8,10,12,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step405490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261146 : Forces 13 101 13 [1,2,0,8,10,12,7,6,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step352412
  decide +kernel

theorem step261147 : Forces 13 101 13 [1,2,0,8,10,0,7,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step173102 : Forces 13 101 12 [1,2,0,8,10,0,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step261144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261145⟩, True.intro⟩, True.intro⟩, step261146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261148 : Forces 13 101 13 [1,2,0,8,10,0,7,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step261149 : Forces 13 101 13 [1,2,12,8,10,0,7,6,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step405493 : Forces 13 101 15 [1,2,0,8,10,12,7,6,0,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405494 : Forces 13 101 15 [1,2,14,8,10,12,7,6,0,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step405495 : Forces 13 101 15 [1,2,0,8,10,12,7,6,14,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step352413 : Forces 13 101 14 [1,2,0,8,10,12,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step405493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261150 : Forces 13 101 13 [1,2,0,8,10,12,7,6,0,11,5,4] [] Required := by
  refine advance 6 8 ?_ step352413
  decide +kernel

theorem step261151 : Forces 13 101 13 [1,2,0,8,10,0,7,6,12,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step173103 : Forces 13 101 12 [1,2,0,8,10,0,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step261148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261149⟩, True.intro⟩, True.intro⟩, step261150⟩, True.intro⟩, True.intro⟩, step261151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106799 : Forces 13 101 11 [1,2,0,8,10,0,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step173099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173100⟩, True.intro⟩, True.intro⟩, step173101⟩, True.intro⟩, True.intro⟩, step173102⟩, step173103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173104 : Forces 13 101 12 [1,2,0,8,0,10,7,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173105 : Forces 13 101 12 [1,2,11,8,0,10,7,6,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step261152 : Forces 13 101 13 [1,2,0,8,11,10,7,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step261153 : Forces 13 101 13 [1,2,12,8,11,10,7,6,0,0,5,4] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step405496 : Forces 13 101 15 [1,2,0,8,11,10,7,6,12,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405497 : Forces 13 101 15 [1,2,14,8,11,10,7,6,12,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step405498 : Forces 13 101 15 [1,2,0,8,11,10,7,6,12,14,5,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step352414 : Forces 13 101 14 [1,2,0,8,11,10,7,6,12,0,5,4] [] Required := by
  refine splitGap ?_ step405496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261154 : Forces 13 101 13 [1,2,0,8,11,10,7,6,12,0,5,4] [] Required := by
  refine advance 6 8 ?_ step352414
  decide +kernel

theorem step261155 : Forces 13 101 13 [1,2,0,8,11,10,7,6,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step173106 : Forces 13 101 12 [1,2,0,8,11,10,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step261152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261154⟩, step261155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173107 : Forces 13 101 12 [1,2,0,8,0,10,7,6,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step261156 : Forces 13 101 13 [1,2,0,8,0,10,7,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step261157 : Forces 13 101 13 [1,2,12,8,0,10,7,6,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step261158 : Forces 13 101 13 [1,2,0,8,12,10,7,6,0,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step261159 : Forces 13 101 13 [1,2,0,8,0,10,7,6,12,11,5,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step173108 : Forces 13 101 12 [1,2,0,8,0,10,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step261156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261157⟩, True.intro⟩, step261158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106800 : Forces 13 101 11 [1,2,0,8,0,10,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step173104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173105⟩, True.intro⟩, step173106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173107⟩, step173108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173109 : Forces 13 101 12 [1,2,0,8,0,0,7,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173110 : Forces 13 101 12 [1,2,11,8,0,0,7,6,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step261160 : Forces 13 101 13 [1,2,0,8,11,0,7,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261161 : Forces 13 101 13 [1,2,12,8,11,0,7,6,10,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step261162 : Forces 13 101 13 [1,2,0,8,11,12,7,6,10,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step261163 : Forces 13 101 13 [1,2,0,8,11,0,7,6,10,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step173111 : Forces 13 101 12 [1,2,0,8,11,0,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261161⟩, True.intro⟩, True.intro⟩, step261162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261164 : Forces 13 101 13 [1,2,0,8,0,11,7,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261165 : Forces 13 101 13 [1,2,12,8,0,11,7,6,10,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step261166 : Forces 13 101 13 [1,2,0,8,12,11,7,6,10,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step261167 : Forces 13 101 13 [1,2,0,8,0,11,7,6,10,12,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step173112 : Forces 13 101 12 [1,2,0,8,0,11,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261165⟩, True.intro⟩, step261166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173113 : Forces 13 101 12 [1,2,0,8,0,0,7,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106801 : Forces 13 101 11 [1,2,0,8,0,0,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step173109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173110⟩, True.intro⟩, step173111⟩, step173112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173114 : Forces 13 101 12 [1,2,0,8,0,0,7,6,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step173115 : Forces 13 101 12 [1,2,11,8,0,0,7,6,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step173116 : Forces 13 101 12 [1,2,0,8,11,0,7,6,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step261168 : Forces 13 101 13 [1,2,0,8,0,11,7,6,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step261169 : Forces 13 101 13 [1,2,12,8,0,11,7,6,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step405499 : Forces 13 101 15 [1,2,0,8,12,11,7,6,0,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405500 : Forces 13 101 15 [1,2,14,8,12,11,7,6,0,10,5,4] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step405501 : Forces 13 101 15 [1,2,0,8,12,11,7,6,14,10,5,4] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step352415 : Forces 13 101 14 [1,2,0,8,12,11,7,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step405499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261170 : Forces 13 101 13 [1,2,0,8,12,11,7,6,0,10,5,4] [] Required := by
  refine advance 6 8 ?_ step352415
  decide +kernel

theorem step261171 : Forces 13 101 13 [1,2,0,8,0,11,7,6,12,10,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step173117 : Forces 13 101 12 [1,2,0,8,0,11,7,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step261168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261169⟩, True.intro⟩, step261170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173118 : Forces 13 101 12 [1,2,0,8,0,0,7,6,11,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106802 : Forces 13 101 11 [1,2,0,8,0,0,7,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step173114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173115⟩, True.intro⟩, step173116⟩, step173117⟩, True.intro⟩, True.intro⟩, step173118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55050 : Forces 13 101 10 [1,2,0,8,0,0,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step106797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106798⟩, True.intro⟩, step106799⟩, step106800⟩, True.intro⟩, True.intro⟩, step106801⟩, step106802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24652 : Forces 13 101 9 [1,2,0,8,0,0,7,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55050
  decide +kernel

theorem step106803 : Forces 13 101 11 [1,2,0,0,8,0,7,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step106804 : Forces 13 101 11 [1,2,10,0,8,0,7,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step173119 : Forces 13 101 12 [1,2,0,10,8,0,7,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step173120 : Forces 13 101 12 [1,2,11,10,8,0,7,6,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step173121 : Forces 13 101 12 [1,2,0,10,8,11,7,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step261172 : Forces 13 101 13 [1,2,0,10,8,0,7,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261173 : Forces 13 101 13 [1,2,12,10,8,0,7,6,11,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step405502 : Forces 13 101 15 [1,2,0,10,8,12,7,6,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405503 : Forces 13 101 15 [1,2,14,10,8,12,7,6,11,0,5,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step405504 : Forces 13 101 15 [1,2,0,10,8,12,7,6,11,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step352416 : Forces 13 101 14 [1,2,0,10,8,12,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step405502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261174 : Forces 13 101 13 [1,2,0,10,8,12,7,6,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step352416
  decide +kernel

theorem step261175 : Forces 13 101 13 [1,2,0,10,8,0,7,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step173122 : Forces 13 101 12 [1,2,0,10,8,0,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step261172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261173⟩, True.intro⟩, True.intro⟩, step261174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261176 : Forces 13 101 13 [1,2,0,10,8,0,7,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step261177 : Forces 13 101 13 [1,2,12,10,8,0,7,6,0,11,5,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step261178 : Forces 13 101 13 [1,2,0,10,8,12,7,6,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step261179 : Forces 13 101 13 [1,2,0,10,8,0,7,6,12,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step173123 : Forces 13 101 12 [1,2,0,10,8,0,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step261176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261177⟩, True.intro⟩, True.intro⟩, step261178⟩, True.intro⟩, True.intro⟩, step261179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106805 : Forces 13 101 11 [1,2,0,10,8,0,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step173119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173120⟩, True.intro⟩, True.intro⟩, step173121⟩, True.intro⟩, True.intro⟩, step173122⟩, step173123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173124 : Forces 13 101 12 [1,2,0,0,8,10,7,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step173125 : Forces 13 101 12 [1,2,11,0,8,10,7,6,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step261180 : Forces 13 101 13 [1,2,0,11,8,10,7,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step261181 : Forces 13 101 13 [1,2,12,11,8,10,7,6,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step261182 : Forces 13 101 13 [1,2,0,11,8,10,7,6,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261183 : Forces 13 101 13 [1,2,0,11,8,10,7,6,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step173126 : Forces 13 101 12 [1,2,0,11,8,10,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step261180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261182⟩, step261183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173127 : Forces 13 101 12 [1,2,0,0,8,10,7,6,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step261184 : Forces 13 101 13 [1,2,0,0,8,10,7,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step261185 : Forces 13 101 13 [1,2,12,0,8,10,7,6,0,11,5,4] [] Required := by
  refine priced 5 [(1,p 0x5494a02908),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step261186 : Forces 13 101 13 [1,2,0,12,8,10,7,6,0,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step261187 : Forces 13 101 13 [1,2,0,0,8,10,7,6,12,11,5,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step173128 : Forces 13 101 12 [1,2,0,0,8,10,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step261184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261185⟩, step261186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106806 : Forces 13 101 11 [1,2,0,0,8,10,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step173124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173125⟩, step173126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173127⟩, step173128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173129 : Forces 13 101 12 [1,2,0,0,8,0,7,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step173130 : Forces 13 101 12 [1,2,11,0,8,0,7,6,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step261188 : Forces 13 101 13 [1,2,0,11,8,0,7,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261189 : Forces 13 101 13 [1,2,12,11,8,0,7,6,10,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step261190 : Forces 13 101 13 [1,2,0,11,8,12,7,6,10,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step261191 : Forces 13 101 13 [1,2,0,11,8,0,7,6,10,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step173131 : Forces 13 101 12 [1,2,0,11,8,0,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261189⟩, True.intro⟩, True.intro⟩, step261190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261192 : Forces 13 101 13 [1,2,0,0,8,11,7,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261193 : Forces 13 101 13 [1,2,12,0,8,11,7,6,10,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step405505 : Forces 13 101 15 [1,2,0,12,8,11,7,6,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405506 : Forces 13 101 15 [1,2,14,12,8,11,7,6,10,0,5,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step405507 : Forces 13 101 15 [1,2,0,12,8,11,7,6,10,14,5,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step352417 : Forces 13 101 14 [1,2,0,12,8,11,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step405505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261194 : Forces 13 101 13 [1,2,0,12,8,11,7,6,10,0,5,4] [] Required := by
  refine advance 6 8 ?_ step352417
  decide +kernel

theorem step261195 : Forces 13 101 13 [1,2,0,0,8,11,7,6,10,12,5,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step173132 : Forces 13 101 12 [1,2,0,0,8,11,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261193⟩, step261194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173133 : Forces 13 101 12 [1,2,0,0,8,0,7,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106807 : Forces 13 101 11 [1,2,0,0,8,0,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step173129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173130⟩, step173131⟩, True.intro⟩, step173132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173134 : Forces 13 101 12 [1,2,0,0,8,0,7,6,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step173135 : Forces 13 101 12 [1,2,11,0,8,0,7,6,0,10,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step173136 : Forces 13 101 12 [1,2,0,11,8,0,7,6,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step173137 : Forces 13 101 12 [1,2,0,0,8,11,7,6,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step173138 : Forces 13 101 12 [1,2,0,0,8,0,7,6,11,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106808 : Forces 13 101 11 [1,2,0,0,8,0,7,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step173134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173135⟩, step173136⟩, True.intro⟩, step173137⟩, True.intro⟩, True.intro⟩, step173138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55051 : Forces 13 101 10 [1,2,0,0,8,0,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step106803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106804⟩, step106805⟩, True.intro⟩, step106806⟩, True.intro⟩, True.intro⟩, step106807⟩, step106808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24653 : Forces 13 101 9 [1,2,0,0,8,0,7,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55051
  decide +kernel

theorem step106809 : Forces 13 101 11 [1,2,0,0,0,8,7,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step106810 : Forces 13 101 11 [1,2,10,0,0,8,7,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step173139 : Forces 13 101 12 [1,2,0,10,0,8,7,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173140 : Forces 13 101 12 [1,2,11,10,0,8,7,6,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step173141 : Forces 13 101 12 [1,2,0,10,11,8,7,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step261196 : Forces 13 101 13 [1,2,0,10,0,8,7,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261197 : Forces 13 101 13 [1,2,12,10,0,8,7,6,11,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step405508 : Forces 13 101 15 [1,2,0,10,12,8,7,6,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405509 : Forces 13 101 15 [1,2,14,10,12,8,7,6,11,0,5,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step405510 : Forces 13 101 15 [1,2,0,10,12,8,7,6,11,14,5,4] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step352418 : Forces 13 101 14 [1,2,0,10,12,8,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step405508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261198 : Forces 13 101 13 [1,2,0,10,12,8,7,6,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step352418
  decide +kernel

theorem step261199 : Forces 13 101 13 [1,2,0,10,0,8,7,6,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step173142 : Forces 13 101 12 [1,2,0,10,0,8,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step261196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261197⟩, True.intro⟩, step261198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261200 : Forces 13 101 13 [1,2,0,10,0,8,7,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step261201 : Forces 13 101 13 [1,2,12,10,0,8,7,6,0,11,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step261202 : Forces 13 101 13 [1,2,0,10,12,8,7,6,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step261203 : Forces 13 101 13 [1,2,0,10,0,8,7,6,12,11,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step173143 : Forces 13 101 12 [1,2,0,10,0,8,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step261200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261201⟩, True.intro⟩, step261202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106811 : Forces 13 101 11 [1,2,0,10,0,8,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step173139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173140⟩, True.intro⟩, step173141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173142⟩, step173143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173144 : Forces 13 101 12 [1,2,0,0,10,8,7,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step173145 : Forces 13 101 12 [1,2,11,0,10,8,7,6,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step173146 : Forces 13 101 12 [1,2,0,11,10,8,7,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step261204 : Forces 13 101 13 [1,2,0,0,10,8,7,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261205 : Forces 13 101 13 [1,2,12,0,10,8,7,6,11,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step405511 : Forces 13 101 15 [1,2,0,12,10,8,7,6,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405512 : Forces 13 101 15 [1,2,14,12,10,8,7,6,11,0,5,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step405513 : Forces 13 101 15 [1,2,0,12,10,8,7,6,11,14,5,4] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step352419 : Forces 13 101 14 [1,2,0,12,10,8,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step405511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261206 : Forces 13 101 13 [1,2,0,12,10,8,7,6,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step352419
  decide +kernel

theorem step261207 : Forces 13 101 13 [1,2,0,0,10,8,7,6,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step173147 : Forces 13 101 12 [1,2,0,0,10,8,7,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step261204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261205⟩, step261206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261208 : Forces 13 101 13 [1,2,0,0,10,8,7,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step261209 : Forces 13 101 13 [1,2,12,0,10,8,7,6,0,11,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step405514 : Forces 13 101 15 [1,2,0,12,10,8,7,6,0,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405515 : Forces 13 101 15 [1,2,14,12,10,8,7,6,0,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step405516 : Forces 13 101 15 [1,2,0,12,10,8,7,6,14,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step352420 : Forces 13 101 14 [1,2,0,12,10,8,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step405514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261210 : Forces 13 101 13 [1,2,0,12,10,8,7,6,0,11,5,4] [] Required := by
  refine advance 6 8 ?_ step352420
  decide +kernel

theorem step261211 : Forces 13 101 13 [1,2,0,0,10,8,7,6,12,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step173148 : Forces 13 101 12 [1,2,0,0,10,8,7,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step261208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261209⟩, step261210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106812 : Forces 13 101 11 [1,2,0,0,10,8,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step173144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173145⟩, step173146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173147⟩, step173148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173149 : Forces 13 101 12 [1,2,0,0,0,8,7,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step173150 : Forces 13 101 12 [1,2,11,0,0,8,7,6,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step261212 : Forces 13 101 13 [1,2,0,11,0,8,7,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261213 : Forces 13 101 13 [1,2,12,11,0,8,7,6,10,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step261214 : Forces 13 101 13 [1,2,0,11,12,8,7,6,10,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step261215 : Forces 13 101 13 [1,2,0,11,0,8,7,6,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step173151 : Forces 13 101 12 [1,2,0,11,0,8,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261213⟩, True.intro⟩, step261214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261216 : Forces 13 101 13 [1,2,0,0,11,8,7,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261217 : Forces 13 101 13 [1,2,12,0,11,8,7,6,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step261218 : Forces 13 101 13 [1,2,0,12,11,8,7,6,10,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step261219 : Forces 13 101 13 [1,2,0,0,11,8,7,6,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step173152 : Forces 13 101 12 [1,2,0,0,11,8,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261217⟩, step261218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173153 : Forces 13 101 12 [1,2,0,0,0,8,7,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106813 : Forces 13 101 11 [1,2,0,0,0,8,7,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step173149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173150⟩, step173151⟩, step173152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106814 : Forces 13 101 11 [1,2,0,0,0,8,7,6,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step55052 : Forces 13 101 10 [1,2,0,0,0,8,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step106809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106810⟩, step106811⟩, step106812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106813⟩, step106814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24654 : Forces 13 101 9 [1,2,0,0,0,8,7,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55052
  decide +kernel

theorem step106815 : Forces 13 101 11 [1,2,0,0,0,0,7,6,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step106816 : Forces 13 101 11 [1,2,10,0,0,0,7,6,8,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step173154 : Forces 13 101 12 [1,2,0,10,0,0,7,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173155 : Forces 13 101 12 [1,2,11,10,0,0,7,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step173156 : Forces 13 101 12 [1,2,0,10,11,0,7,6,8,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step261220 : Forces 13 101 13 [1,2,0,10,0,11,7,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261221 : Forces 13 101 13 [1,2,12,10,0,11,7,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step432793 : Forces 13 101 16 [1,2,0,10,12,11,7,6,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432794 : Forces 13 101 16 [1,2,15,10,12,11,7,6,8,0,5,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step432795 : Forces 13 101 16 [1,2,0,10,12,11,7,6,8,15,5,4] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step405517 : Forces 13 101 15 [1,2,0,10,12,11,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step432793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352421 : Forces 13 101 14 [1,2,0,10,12,11,7,6,8,0,5,4] [] Required := by
  refine advance 7 9 ?_ step405517
  decide +kernel

theorem step261222 : Forces 13 101 13 [1,2,0,10,12,11,7,6,8,0,5,4] [] Required := by
  refine advance 6 8 ?_ step352421
  decide +kernel

theorem step261223 : Forces 13 101 13 [1,2,0,10,0,11,7,6,8,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step173157 : Forces 13 101 12 [1,2,0,10,0,11,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step261220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261221⟩, True.intro⟩, step261222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173158 : Forces 13 101 12 [1,2,0,10,0,0,7,6,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106817 : Forces 13 101 11 [1,2,0,10,0,0,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step173154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173155⟩, True.intro⟩, step173156⟩, step173157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173159 : Forces 13 101 12 [1,2,0,0,10,0,7,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step173160 : Forces 13 101 12 [1,2,11,0,10,0,7,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step173161 : Forces 13 101 12 [1,2,0,11,10,0,7,6,8,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step173162 : Forces 13 101 12 [1,2,0,0,10,11,7,6,8,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step173163 : Forces 13 101 12 [1,2,0,0,10,0,7,6,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106818 : Forces 13 101 11 [1,2,0,0,10,0,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step173159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173160⟩, step173161⟩, True.intro⟩, step173162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173164 : Forces 13 101 12 [1,2,0,0,0,10,7,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step173165 : Forces 13 101 12 [1,2,11,0,0,10,7,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261224 : Forces 13 101 13 [1,2,0,11,0,10,7,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261225 : Forces 13 101 13 [1,2,12,11,0,10,7,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step261226 : Forces 13 101 13 [1,2,0,11,12,10,7,6,8,0,5,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step261227 : Forces 13 101 13 [1,2,0,11,0,10,7,6,8,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step173166 : Forces 13 101 12 [1,2,0,11,0,10,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step261224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261225⟩, True.intro⟩, step261226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173167 : Forces 13 101 12 [1,2,0,0,11,10,7,6,8,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step173168 : Forces 13 101 12 [1,2,0,0,0,10,7,6,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step106819 : Forces 13 101 11 [1,2,0,0,0,10,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step173164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173165⟩, step173166⟩, step173167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106820 : Forces 13 101 11 [1,2,0,0,0,0,7,6,8,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step55053 : Forces 13 101 10 [1,2,0,0,0,0,7,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step106815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106816⟩, step106817⟩, step106818⟩, step106819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24655 : Forces 13 101 9 [1,2,0,0,0,0,7,6,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55053
  decide +kernel

theorem step24656 : Forces 13 101 9 [1,2,0,0,0,0,7,6,0,8,5,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step11074 : Forces 13 101 8 [1,2,0,0,0,0,7,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step24650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24651⟩, step24652⟩, step24653⟩, step24654⟩, True.intro⟩, True.intro⟩, step24655⟩, step24656⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
