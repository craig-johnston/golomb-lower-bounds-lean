import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72607 : Forces 13 101 10 [1,3,0,0,0,0,6,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step72608 : Forces 13 101 10 [1,3,9,0,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step131932 : Forces 13 101 11 [1,3,0,9,0,0,6,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step131933 : Forces 13 101 11 [1,3,10,9,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step207723 : Forces 13 101 12 [1,3,0,9,10,0,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step207724 : Forces 13 101 12 [1,3,11,9,10,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step299664 : Forces 13 101 13 [1,3,0,9,10,11,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299665 : Forces 13 101 13 [1,3,12,9,10,11,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step375235 : Forces 13 101 14 [1,3,0,9,10,11,6,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375236 : Forces 13 101 14 [1,3,13,9,10,11,6,8,12,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step375237 : Forces 13 101 14 [1,3,0,9,10,11,6,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step299666 : Forces 13 101 13 [1,3,0,9,10,11,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step375235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299667 : Forces 13 101 13 [1,3,0,9,10,11,6,8,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207725 : Forces 13 101 12 [1,3,0,9,10,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step299664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299666⟩, step299667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207726 : Forces 13 101 12 [1,3,0,9,10,0,6,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step299668 : Forces 13 101 13 [1,3,0,9,10,0,6,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step299669 : Forces 13 101 13 [1,3,12,9,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299670 : Forces 13 101 13 [1,3,0,9,10,12,6,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step375238 : Forces 13 101 14 [1,3,0,9,10,0,6,8,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375239 : Forces 13 101 14 [1,3,13,9,10,0,6,8,12,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375240 : Forces 13 101 14 [1,3,0,9,10,13,6,8,12,11,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step299671 : Forces 13 101 13 [1,3,0,9,10,0,6,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step375238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375239⟩, True.intro⟩, True.intro⟩, step375240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207727 : Forces 13 101 12 [1,3,0,9,10,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step299668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299669⟩, True.intro⟩, True.intro⟩, step299670⟩, True.intro⟩, True.intro⟩, step299671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131934 : Forces 13 101 11 [1,3,0,9,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207724⟩, True.intro⟩, True.intro⟩, step207725⟩, True.intro⟩, True.intro⟩, step207726⟩, step207727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207728 : Forces 13 101 12 [1,3,0,9,0,10,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207729 : Forces 13 101 12 [1,3,11,9,0,10,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step299672 : Forces 13 101 13 [1,3,0,9,11,10,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299673 : Forces 13 101 13 [1,3,12,9,11,10,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step299674 : Forces 13 101 13 [1,3,0,9,11,10,6,8,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step375241 : Forces 13 101 14 [1,3,0,9,11,10,6,8,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375242 : Forces 13 101 14 [1,3,13,9,11,10,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375243 : Forces 13 101 14 [1,3,0,9,11,10,6,8,13,12,5,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step299675 : Forces 13 101 13 [1,3,0,9,11,10,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step375241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207730 : Forces 13 101 12 [1,3,0,9,11,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step299672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299674⟩, step299675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299676 : Forces 13 101 13 [1,3,0,9,0,10,6,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299677 : Forces 13 101 13 [1,3,12,9,0,10,6,8,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step375244 : Forces 13 101 14 [1,3,0,9,12,10,6,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375245 : Forces 13 101 14 [1,3,13,9,12,10,6,8,11,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step375246 : Forces 13 101 14 [1,3,0,9,12,10,6,8,11,13,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step299678 : Forces 13 101 13 [1,3,0,9,12,10,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step375244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299679 : Forces 13 101 13 [1,3,0,9,0,10,6,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207731 : Forces 13 101 12 [1,3,0,9,0,10,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step299676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299677⟩, True.intro⟩, step299678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207732 : Forces 13 101 12 [1,3,0,9,0,10,6,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131935 : Forces 13 101 11 [1,3,0,9,0,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207729⟩, True.intro⟩, step207730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207731⟩, step207732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207733 : Forces 13 101 12 [1,3,0,9,0,0,6,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step207734 : Forces 13 101 12 [1,3,11,9,0,0,6,8,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step299680 : Forces 13 101 13 [1,3,0,9,11,0,6,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step299681 : Forces 13 101 13 [1,3,12,9,11,0,6,8,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step299682 : Forces 13 101 13 [1,3,0,9,11,12,6,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step375247 : Forces 13 101 14 [1,3,0,9,11,0,6,8,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375248 : Forces 13 101 14 [1,3,13,9,11,0,6,8,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375249 : Forces 13 101 14 [1,3,0,9,11,13,6,8,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step299683 : Forces 13 101 13 [1,3,0,9,11,0,6,8,10,12,5,2] [] Required := by
  refine splitGap ?_ step375247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375248⟩, True.intro⟩, True.intro⟩, step375249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207735 : Forces 13 101 12 [1,3,0,9,11,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step299680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299681⟩, True.intro⟩, True.intro⟩, step299682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299684 : Forces 13 101 13 [1,3,0,9,0,11,6,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299685 : Forces 13 101 13 [1,3,12,9,0,11,6,8,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step375250 : Forces 13 101 14 [1,3,0,9,12,11,6,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375251 : Forces 13 101 14 [1,3,13,9,12,11,6,8,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step375252 : Forces 13 101 14 [1,3,0,9,12,11,6,8,10,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step299686 : Forces 13 101 13 [1,3,0,9,12,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step375250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299687 : Forces 13 101 13 [1,3,0,9,0,11,6,8,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207736 : Forces 13 101 12 [1,3,0,9,0,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step299684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299685⟩, True.intro⟩, step299686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207737 : Forces 13 101 12 [1,3,0,9,0,0,6,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131936 : Forces 13 101 11 [1,3,0,9,0,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step207733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207734⟩, True.intro⟩, step207735⟩, step207736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207738 : Forces 13 101 12 [1,3,0,9,0,0,6,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step207739 : Forces 13 101 12 [1,3,11,9,0,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step299688 : Forces 13 101 13 [1,3,0,9,11,0,6,8,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step299689 : Forces 13 101 13 [1,3,12,9,11,0,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step375253 : Forces 13 101 14 [1,3,0,9,11,12,6,8,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375254 : Forces 13 101 14 [1,3,13,9,11,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step375255 : Forces 13 101 14 [1,3,0,9,11,12,6,8,13,10,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step299690 : Forces 13 101 13 [1,3,0,9,11,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step375253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299691 : Forces 13 101 13 [1,3,0,9,11,0,6,8,12,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step207740 : Forces 13 101 12 [1,3,0,9,11,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step299688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299689⟩, True.intro⟩, True.intro⟩, step299690⟩, True.intro⟩, True.intro⟩, step299691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207741 : Forces 13 101 12 [1,3,0,9,0,11,6,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step299692 : Forces 13 101 13 [1,3,0,9,0,0,6,8,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step299693 : Forces 13 101 13 [1,3,12,9,0,0,6,8,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step299694 : Forces 13 101 13 [1,3,0,9,12,0,6,8,11,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step299695 : Forces 13 101 13 [1,3,0,9,0,12,6,8,11,10,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step207742 : Forces 13 101 12 [1,3,0,9,0,0,6,8,11,10,5,2] [] Required := by
  refine splitGap ?_ step299692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299693⟩, True.intro⟩, step299694⟩, step299695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131937 : Forces 13 101 11 [1,3,0,9,0,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step207738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207739⟩, True.intro⟩, step207740⟩, step207741⟩, True.intro⟩, True.intro⟩, step207742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72609 : Forces 13 101 10 [1,3,0,9,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131933⟩, True.intro⟩, step131934⟩, step131935⟩, True.intro⟩, True.intro⟩, step131936⟩, step131937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131938 : Forces 13 101 11 [1,3,0,0,9,0,6,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step131939 : Forces 13 101 11 [1,3,10,0,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step207743 : Forces 13 101 12 [1,3,0,10,9,0,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step207744 : Forces 13 101 12 [1,3,11,10,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step299696 : Forces 13 101 13 [1,3,0,10,9,11,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299697 : Forces 13 101 13 [1,3,12,10,9,11,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step299698 : Forces 13 101 13 [1,3,0,10,9,11,6,8,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step299699 : Forces 13 101 13 [1,3,0,10,9,11,6,8,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207745 : Forces 13 101 12 [1,3,0,10,9,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step299696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299698⟩, step299699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207746 : Forces 13 101 12 [1,3,0,10,9,0,6,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step299700 : Forces 13 101 13 [1,3,0,10,9,0,6,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step299701 : Forces 13 101 13 [1,3,12,10,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299702 : Forces 13 101 13 [1,3,0,10,9,12,6,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step375256 : Forces 13 101 14 [1,3,0,10,9,0,6,8,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375257 : Forces 13 101 14 [1,3,13,10,9,0,6,8,12,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375258 : Forces 13 101 14 [1,3,0,10,9,13,6,8,12,11,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step299703 : Forces 13 101 13 [1,3,0,10,9,0,6,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step375256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375257⟩, True.intro⟩, True.intro⟩, step375258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207747 : Forces 13 101 12 [1,3,0,10,9,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step299700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299701⟩, True.intro⟩, True.intro⟩, step299702⟩, True.intro⟩, True.intro⟩, step299703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131940 : Forces 13 101 11 [1,3,0,10,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207744⟩, True.intro⟩, True.intro⟩, step207745⟩, True.intro⟩, True.intro⟩, step207746⟩, step207747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207748 : Forces 13 101 12 [1,3,0,0,9,10,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step207749 : Forces 13 101 12 [1,3,11,0,9,10,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step299704 : Forces 13 101 13 [1,3,0,11,9,10,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299705 : Forces 13 101 13 [1,3,12,11,9,10,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step299706 : Forces 13 101 13 [1,3,0,11,9,10,6,8,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299707 : Forces 13 101 13 [1,3,0,11,9,10,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207750 : Forces 13 101 12 [1,3,0,11,9,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step299704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299706⟩, step299707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207751 : Forces 13 101 12 [1,3,0,0,9,10,6,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step207752 : Forces 13 101 12 [1,3,0,0,9,10,6,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131941 : Forces 13 101 11 [1,3,0,0,9,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207749⟩, step207750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207751⟩, step207752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207753 : Forces 13 101 12 [1,3,0,0,9,0,6,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step207754 : Forces 13 101 12 [1,3,11,0,9,0,6,8,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step299708 : Forces 13 101 13 [1,3,0,11,9,0,6,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step375259 : Forces 13 101 14 [1,3,12,11,9,0,6,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step375260 : Forces 13 101 14 [1,3,12,11,9,13,6,8,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step375261 : Forces 13 101 14 [1,3,12,11,9,0,6,8,10,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step299709 : Forces 13 101 13 [1,3,12,11,9,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step375259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299710 : Forces 13 101 13 [1,3,0,11,9,12,6,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step375262 : Forces 13 101 14 [1,3,0,11,9,0,6,8,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375263 : Forces 13 101 14 [1,3,13,11,9,0,6,8,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375264 : Forces 13 101 14 [1,3,0,11,9,13,6,8,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step299711 : Forces 13 101 13 [1,3,0,11,9,0,6,8,10,12,5,2] [] Required := by
  refine splitGap ?_ step375262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375263⟩, True.intro⟩, True.intro⟩, step375264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207755 : Forces 13 101 12 [1,3,0,11,9,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step299708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299709⟩, True.intro⟩, True.intro⟩, step299710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299712 : Forces 13 101 13 [1,3,0,0,9,11,6,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step375265 : Forces 13 101 14 [1,3,12,0,9,11,6,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375266 : Forces 13 101 14 [1,3,12,13,9,11,6,8,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step375267 : Forces 13 101 14 [1,3,12,0,9,11,6,8,10,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step299713 : Forces 13 101 13 [1,3,12,0,9,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step375265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375268 : Forces 13 101 14 [1,3,0,12,9,11,6,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375269 : Forces 13 101 14 [1,3,13,12,9,11,6,8,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step375270 : Forces 13 101 14 [1,3,0,12,9,11,6,8,10,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step299714 : Forces 13 101 13 [1,3,0,12,9,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step375268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299715 : Forces 13 101 13 [1,3,0,0,9,11,6,8,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207756 : Forces 13 101 12 [1,3,0,0,9,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step299712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299713⟩, step299714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207757 : Forces 13 101 12 [1,3,0,0,9,0,6,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131942 : Forces 13 101 11 [1,3,0,0,9,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step207753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207754⟩, step207755⟩, True.intro⟩, step207756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207758 : Forces 13 101 12 [1,3,0,0,9,0,6,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step207759 : Forces 13 101 12 [1,3,11,0,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step299716 : Forces 13 101 13 [1,3,0,11,9,0,6,8,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step299717 : Forces 13 101 13 [1,3,12,11,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step375271 : Forces 13 101 14 [1,3,0,11,9,12,6,8,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375272 : Forces 13 101 14 [1,3,13,11,9,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step375273 : Forces 13 101 14 [1,3,0,11,9,12,6,8,13,10,5,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step299718 : Forces 13 101 13 [1,3,0,11,9,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step375271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299719 : Forces 13 101 13 [1,3,0,11,9,0,6,8,12,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step207760 : Forces 13 101 12 [1,3,0,11,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step299716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299717⟩, True.intro⟩, True.intro⟩, step299718⟩, True.intro⟩, True.intro⟩, step299719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207761 : Forces 13 101 12 [1,3,0,0,9,11,6,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step299720 : Forces 13 101 13 [1,3,0,0,9,0,6,8,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step299721 : Forces 13 101 13 [1,3,12,0,9,0,6,8,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step299722 : Forces 13 101 13 [1,3,0,12,9,0,6,8,11,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step299723 : Forces 13 101 13 [1,3,0,0,9,12,6,8,11,10,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step207762 : Forces 13 101 12 [1,3,0,0,9,0,6,8,11,10,5,2] [] Required := by
  refine splitGap ?_ step299720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299721⟩, step299722⟩, True.intro⟩, step299723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131943 : Forces 13 101 11 [1,3,0,0,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step207758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207759⟩, step207760⟩, True.intro⟩, step207761⟩, True.intro⟩, True.intro⟩, step207762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72610 : Forces 13 101 10 [1,3,0,0,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131939⟩, step131940⟩, True.intro⟩, step131941⟩, True.intro⟩, True.intro⟩, step131942⟩, step131943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131944 : Forces 13 101 11 [1,3,0,0,0,9,6,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step131945 : Forces 13 101 11 [1,3,10,0,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step207763 : Forces 13 101 12 [1,3,0,10,0,9,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207764 : Forces 13 101 12 [1,3,11,10,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step299724 : Forces 13 101 13 [1,3,0,10,11,9,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299725 : Forces 13 101 13 [1,3,12,10,11,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299726 : Forces 13 101 13 [1,3,0,10,11,9,6,8,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step375274 : Forces 13 101 14 [1,3,0,10,11,9,6,8,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375275 : Forces 13 101 14 [1,3,13,10,11,9,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375276 : Forces 13 101 14 [1,3,0,10,11,9,6,8,13,12,5,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step299727 : Forces 13 101 13 [1,3,0,10,11,9,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step375274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207765 : Forces 13 101 12 [1,3,0,10,11,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step299724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299726⟩, step299727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299728 : Forces 13 101 13 [1,3,0,10,0,9,6,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299729 : Forces 13 101 13 [1,3,12,10,0,9,6,8,11,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step375277 : Forces 13 101 14 [1,3,0,10,12,9,6,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375278 : Forces 13 101 14 [1,3,13,10,12,9,6,8,11,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step375279 : Forces 13 101 14 [1,3,0,10,12,9,6,8,11,13,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step299730 : Forces 13 101 13 [1,3,0,10,12,9,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step375277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299731 : Forces 13 101 13 [1,3,0,10,0,9,6,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207766 : Forces 13 101 12 [1,3,0,10,0,9,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step299728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299729⟩, True.intro⟩, step299730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299732 : Forces 13 101 13 [1,3,0,10,0,9,6,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step299733 : Forces 13 101 13 [1,3,12,10,0,9,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375280 : Forces 13 101 14 [1,3,0,10,12,9,6,8,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375281 : Forces 13 101 14 [1,3,13,10,12,9,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375282 : Forces 13 101 14 [1,3,0,10,12,9,6,8,13,11,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step299734 : Forces 13 101 13 [1,3,0,10,12,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step375280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299735 : Forces 13 101 13 [1,3,0,10,0,9,6,8,12,11,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step207767 : Forces 13 101 12 [1,3,0,10,0,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step299732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299733⟩, True.intro⟩, step299734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131946 : Forces 13 101 11 [1,3,0,10,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207764⟩, True.intro⟩, step207765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207766⟩, step207767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207768 : Forces 13 101 12 [1,3,0,0,10,9,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step207769 : Forces 13 101 12 [1,3,11,0,10,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step299736 : Forces 13 101 13 [1,3,0,11,10,9,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299737 : Forces 13 101 13 [1,3,12,11,10,9,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step375283 : Forces 13 101 14 [1,3,0,11,10,9,6,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step450631 : Forces 13 101 19 [1,3,13,11,10,9,6,8,12,0,5,2] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450632 : Forces 13 101 19 [1,3,13,11,10,9,6,8,12,18,5,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step449756 : Forces 13 101 18 [1,3,13,11,10,9,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step450631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446255 : Forces 13 101 17 [1,3,13,11,10,9,6,8,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step449756
  decide +kernel

theorem step437749 : Forces 13 101 16 [1,3,13,11,10,9,6,8,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step446255
  decide +kernel

theorem step417040 : Forces 13 101 15 [1,3,13,11,10,9,6,8,12,0,5,2] [] Required := by
  refine advance 5 7 ?_ step437749
  decide +kernel

theorem step375284 : Forces 13 101 14 [1,3,13,11,10,9,6,8,12,0,5,2] [] Required := by
  refine advance 6 8 ?_ step417040
  decide +kernel

theorem step375285 : Forces 13 101 14 [1,3,0,11,10,9,6,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step299738 : Forces 13 101 13 [1,3,0,11,10,9,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step375283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299739 : Forces 13 101 13 [1,3,0,11,10,9,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207770 : Forces 13 101 12 [1,3,0,11,10,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step299736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299738⟩, step299739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207771 : Forces 13 101 12 [1,3,0,0,10,9,6,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step299740 : Forces 13 101 13 [1,3,0,0,10,9,6,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step299741 : Forces 13 101 13 [1,3,12,0,10,9,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375286 : Forces 13 101 14 [1,3,0,12,10,9,6,8,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375287 : Forces 13 101 14 [1,3,13,12,10,9,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375288 : Forces 13 101 14 [1,3,0,12,10,9,6,8,13,11,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step299742 : Forces 13 101 13 [1,3,0,12,10,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step375286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299743 : Forces 13 101 13 [1,3,0,0,10,9,6,8,12,11,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step207772 : Forces 13 101 12 [1,3,0,0,10,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step299740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299741⟩, step299742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131947 : Forces 13 101 11 [1,3,0,0,10,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207769⟩, step207770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207771⟩, step207772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207773 : Forces 13 101 12 [1,3,0,0,0,9,6,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step207774 : Forces 13 101 12 [1,3,11,0,0,9,6,8,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step299744 : Forces 13 101 13 [1,3,0,11,0,9,6,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299745 : Forces 13 101 13 [1,3,12,11,0,9,6,8,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step299746 : Forces 13 101 13 [1,3,0,11,12,9,6,8,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step375289 : Forces 13 101 14 [1,3,0,11,0,9,6,8,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375290 : Forces 13 101 14 [1,3,13,11,0,9,6,8,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375291 : Forces 13 101 14 [1,3,0,11,13,9,6,8,10,12,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step299747 : Forces 13 101 13 [1,3,0,11,0,9,6,8,10,12,5,2] [] Required := by
  refine splitGap ?_ step375289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375290⟩, True.intro⟩, step375291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207775 : Forces 13 101 12 [1,3,0,11,0,9,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step299744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299745⟩, True.intro⟩, step299746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299748 : Forces 13 101 13 [1,3,0,0,11,9,6,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299749 : Forces 13 101 13 [1,3,12,0,11,9,6,8,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299750 : Forces 13 101 13 [1,3,0,12,11,9,6,8,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step375292 : Forces 13 101 14 [1,3,0,0,11,9,6,8,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step375293 : Forces 13 101 14 [1,3,13,0,11,9,6,8,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375294 : Forces 13 101 14 [1,3,0,13,11,9,6,8,10,12,5,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step299751 : Forces 13 101 13 [1,3,0,0,11,9,6,8,10,12,5,2] [] Required := by
  refine splitGap ?_ step375292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375293⟩, step375294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207776 : Forces 13 101 12 [1,3,0,0,11,9,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step299748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299749⟩, step299750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207777 : Forces 13 101 12 [1,3,0,0,0,9,6,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131948 : Forces 13 101 11 [1,3,0,0,0,9,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step207773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207774⟩, step207775⟩, step207776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131949 : Forces 13 101 11 [1,3,0,0,0,9,6,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72611 : Forces 13 101 10 [1,3,0,0,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131945⟩, step131946⟩, step131947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131948⟩, step131949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131950 : Forces 13 101 11 [1,3,0,0,0,0,6,8,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step131951 : Forces 13 101 11 [1,3,10,0,0,0,6,8,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step207778 : Forces 13 101 12 [1,3,0,10,0,0,6,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step207779 : Forces 13 101 12 [1,3,11,10,0,0,6,8,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step299752 : Forces 13 101 13 [1,3,0,10,11,0,6,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step375295 : Forces 13 101 14 [1,3,12,10,11,0,6,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step375296 : Forces 13 101 14 [1,3,12,10,11,13,6,8,9,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step375297 : Forces 13 101 14 [1,3,12,10,11,0,6,8,9,13,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step299753 : Forces 13 101 13 [1,3,12,10,11,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step375295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299754 : Forces 13 101 13 [1,3,0,10,11,12,6,8,9,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step299755 : Forces 13 101 13 [1,3,0,10,11,0,6,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207780 : Forces 13 101 12 [1,3,0,10,11,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step299752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299753⟩, True.intro⟩, True.intro⟩, step299754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207781 : Forces 13 101 12 [1,3,0,10,0,11,6,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step207782 : Forces 13 101 12 [1,3,0,10,0,0,6,8,9,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step131952 : Forces 13 101 11 [1,3,0,10,0,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step207778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207779⟩, True.intro⟩, step207780⟩, step207781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207783 : Forces 13 101 12 [1,3,0,0,10,0,6,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step207784 : Forces 13 101 12 [1,3,11,0,10,0,6,8,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step299756 : Forces 13 101 13 [1,3,0,11,10,0,6,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step299757 : Forces 13 101 13 [1,3,12,11,10,0,6,8,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step375298 : Forces 13 101 14 [1,3,0,11,10,12,6,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375299 : Forces 13 101 14 [1,3,13,11,10,12,6,8,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375300 : Forces 13 101 14 [1,3,0,11,10,12,6,8,9,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step299758 : Forces 13 101 13 [1,3,0,11,10,12,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step375298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299759 : Forces 13 101 13 [1,3,0,11,10,0,6,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207785 : Forces 13 101 12 [1,3,0,11,10,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step299756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299757⟩, True.intro⟩, True.intro⟩, step299758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207786 : Forces 13 101 12 [1,3,0,0,10,11,6,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step299760 : Forces 13 101 13 [1,3,0,0,10,0,6,8,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step299761 : Forces 13 101 13 [1,3,12,0,10,0,6,8,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299762 : Forces 13 101 13 [1,3,0,12,10,0,6,8,9,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step299763 : Forces 13 101 13 [1,3,0,0,10,12,6,8,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step207787 : Forces 13 101 12 [1,3,0,0,10,0,6,8,9,11,5,2] [] Required := by
  refine splitGap ?_ step299760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299761⟩, step299762⟩, True.intro⟩, step299763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131953 : Forces 13 101 11 [1,3,0,0,10,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step207783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207784⟩, step207785⟩, True.intro⟩, step207786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207788 : Forces 13 101 12 [1,3,0,0,0,10,6,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step207789 : Forces 13 101 12 [1,3,11,0,0,10,6,8,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step299764 : Forces 13 101 13 [1,3,0,11,0,10,6,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299765 : Forces 13 101 13 [1,3,12,11,0,10,6,8,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step299766 : Forces 13 101 13 [1,3,0,11,12,10,6,8,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step299767 : Forces 13 101 13 [1,3,0,11,0,10,6,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207790 : Forces 13 101 12 [1,3,0,11,0,10,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step299764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299765⟩, True.intro⟩, step299766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299768 : Forces 13 101 13 [1,3,0,0,11,10,6,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299769 : Forces 13 101 13 [1,3,12,0,11,10,6,8,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step299770 : Forces 13 101 13 [1,3,0,12,11,10,6,8,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step299771 : Forces 13 101 13 [1,3,0,0,11,10,6,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207791 : Forces 13 101 12 [1,3,0,0,11,10,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step299768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299769⟩, step299770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207792 : Forces 13 101 12 [1,3,0,0,0,10,6,8,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131954 : Forces 13 101 11 [1,3,0,0,0,10,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step207788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207789⟩, step207790⟩, step207791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131955 : Forces 13 101 11 [1,3,0,0,0,0,6,8,9,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step72612 : Forces 13 101 10 [1,3,0,0,0,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step131950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131951⟩, step131952⟩, step131953⟩, step131954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72613 : Forces 13 101 10 [1,3,0,0,0,0,6,8,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step33661 : Forces 13 101 9 [1,3,0,0,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step72607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72608⟩, step72609⟩, step72610⟩, step72611⟩, True.intro⟩, True.intro⟩, step72612⟩, step72613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72614 : Forces 13 101 10 [1,3,0,0,0,0,6,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step131956 : Forces 13 101 11 [1,3,9,0,0,0,6,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step207793 : Forces 13 101 12 [1,3,9,10,0,0,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step417041 : Forces 13 101 15 [1,3,9,10,11,0,6,0,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417042 : Forces 13 101 15 [1,3,9,10,11,14,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step417043 : Forces 13 101 15 [1,3,9,10,11,0,6,14,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step417044 : Forces 13 101 15 [1,3,9,10,11,0,6,0,8,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step375301 : Forces 13 101 14 [1,3,9,10,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step417041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417042⟩, True.intro⟩, step417043⟩, True.intro⟩, step417044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299772 : Forces 13 101 13 [1,3,9,10,11,0,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375301
  decide +kernel

theorem step207794 : Forces 13 101 12 [1,3,9,10,11,0,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step299772
  decide +kernel

theorem step417045 : Forces 13 101 15 [1,3,9,10,0,11,6,0,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step437750 : Forces 13 101 16 [1,3,9,10,14,11,6,0,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437751 : Forces 13 101 16 [1,3,9,10,14,11,6,15,8,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step437752 : Forces 13 101 16 [1,3,9,10,14,11,6,0,8,15,5,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step417046 : Forces 13 101 15 [1,3,9,10,14,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step437750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437751⟩, True.intro⟩, step437752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417047 : Forces 13 101 15 [1,3,9,10,0,11,6,14,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step417048 : Forces 13 101 15 [1,3,9,10,0,11,6,0,8,14,5,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step375302 : Forces 13 101 14 [1,3,9,10,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step417045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417046⟩, True.intro⟩, True.intro⟩, step417047⟩, True.intro⟩, step417048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299773 : Forces 13 101 13 [1,3,9,10,0,11,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375302
  decide +kernel

theorem step207795 : Forces 13 101 12 [1,3,9,10,0,11,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step299773
  decide +kernel

theorem step207796 : Forces 13 101 12 [1,3,9,10,0,0,6,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step207797 : Forces 13 101 12 [1,3,9,10,0,0,6,0,8,11,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step131957 : Forces 13 101 11 [1,3,9,10,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207794⟩, step207795⟩, True.intro⟩, step207796⟩, True.intro⟩, step207797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207798 : Forces 13 101 12 [1,3,9,0,10,0,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step417049 : Forces 13 101 15 [1,3,9,11,10,0,6,0,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417050 : Forces 13 101 15 [1,3,9,11,10,14,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step417051 : Forces 13 101 15 [1,3,9,11,10,0,6,14,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step417052 : Forces 13 101 15 [1,3,9,11,10,0,6,0,8,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step375303 : Forces 13 101 14 [1,3,9,11,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step417049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417050⟩, True.intro⟩, step417051⟩, True.intro⟩, step417052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299774 : Forces 13 101 13 [1,3,9,11,10,0,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375303
  decide +kernel

theorem step207799 : Forces 13 101 12 [1,3,9,11,10,0,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step299774
  decide +kernel

theorem step417053 : Forces 13 101 15 [1,3,9,0,10,11,6,0,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417054 : Forces 13 101 15 [1,3,9,14,10,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step437753 : Forces 13 101 16 [1,3,9,0,10,11,6,14,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437754 : Forces 13 101 16 [1,3,9,15,10,11,6,14,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step437755 : Forces 13 101 16 [1,3,9,0,10,11,6,14,8,15,5,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step417055 : Forces 13 101 15 [1,3,9,0,10,11,6,14,8,0,5,2] [] Required := by
  refine splitGap ?_ step437753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417056 : Forces 13 101 15 [1,3,9,0,10,11,6,0,8,14,5,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step375304 : Forces 13 101 14 [1,3,9,0,10,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step417053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417055⟩, True.intro⟩, step417056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299775 : Forces 13 101 13 [1,3,9,0,10,11,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375304
  decide +kernel

theorem step207800 : Forces 13 101 12 [1,3,9,0,10,11,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step299775
  decide +kernel

theorem step417057 : Forces 13 101 15 [1,3,9,0,10,0,6,11,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step437756 : Forces 13 101 16 [1,3,9,14,10,0,6,11,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step437757 : Forces 13 101 16 [1,3,9,14,10,15,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step437758 : Forces 13 101 16 [1,3,9,14,10,0,6,11,8,15,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step417058 : Forces 13 101 15 [1,3,9,14,10,0,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step437756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437759 : Forces 13 101 16 [1,3,9,0,10,14,6,11,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437760 : Forces 13 101 16 [1,3,9,15,10,14,6,11,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step437761 : Forces 13 101 16 [1,3,9,0,10,14,6,11,8,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step417059 : Forces 13 101 15 [1,3,9,0,10,14,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step437759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417060 : Forces 13 101 15 [1,3,9,0,10,0,6,11,8,14,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step375305 : Forces 13 101 14 [1,3,9,0,10,0,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step417057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417058⟩, True.intro⟩, step417059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299776 : Forces 13 101 13 [1,3,9,0,10,0,6,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375305
  decide +kernel

theorem step207801 : Forces 13 101 12 [1,3,9,0,10,0,6,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step299776
  decide +kernel

theorem step207802 : Forces 13 101 12 [1,3,9,0,10,0,6,0,8,11,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step131958 : Forces 13 101 11 [1,3,9,0,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207799⟩, True.intro⟩, step207800⟩, True.intro⟩, step207801⟩, True.intro⟩, step207802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131959 : Forces 13 101 11 [1,3,9,0,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step131960 : Forces 13 101 11 [1,3,9,0,0,0,6,10,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step131961 : Forces 13 101 11 [1,3,9,0,0,0,6,0,8,10,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79e58841842082102),(1666,p 0x84207962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step72615 : Forces 13 101 10 [1,3,9,0,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131957⟩, step131958⟩, step131959⟩, True.intro⟩, step131960⟩, True.intro⟩, step131961⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
