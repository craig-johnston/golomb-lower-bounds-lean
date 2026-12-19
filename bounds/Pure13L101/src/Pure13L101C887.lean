import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32665 : Forces 13 101 9 [1,3,0,0,0,0,5,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step32666 : Forces 13 101 9 [1,3,8,0,0,0,5,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step127184 : Forces 13 101 11 [1,3,0,8,0,0,5,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step127185 : Forces 13 101 11 [1,3,10,8,0,0,5,6,0,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x32992940949c89a2948),(1,p 0x5d325281a294a)] ?_
  decide +kernel

theorem step291817 : Forces 13 101 13 [1,3,0,8,10,0,5,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370686 : Forces 13 101 14 [1,3,12,8,10,0,5,6,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step370687 : Forces 13 101 14 [1,3,12,8,10,13,5,6,0,0,7,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step370688 : Forces 13 101 14 [1,3,12,8,10,0,5,6,13,0,7,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step370689 : Forces 13 101 14 [1,3,12,8,10,0,5,6,0,13,7,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step291818 : Forces 13 101 13 [1,3,12,8,10,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step370686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370687⟩, True.intro⟩, True.intro⟩, step370688⟩, step370689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370690 : Forces 13 101 14 [1,3,0,8,10,12,5,6,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370691 : Forces 13 101 14 [1,3,13,8,10,12,5,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step414951 : Forces 13 101 15 [1,3,0,8,10,12,5,6,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414952 : Forces 13 101 15 [1,3,14,8,10,12,5,6,13,0,7,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step414953 : Forces 13 101 15 [1,3,0,8,10,12,5,6,13,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step370692 : Forces 13 101 14 [1,3,0,8,10,12,5,6,13,0,7,2] [] Required := by
  refine splitGap ?_ step414951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370693 : Forces 13 101 14 [1,3,0,8,10,12,5,6,0,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step291819 : Forces 13 101 13 [1,3,0,8,10,12,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step370690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370692⟩, step370693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291820 : Forces 13 101 13 [1,3,0,8,10,0,5,6,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step370694 : Forces 13 101 14 [1,3,0,8,10,0,5,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370695 : Forces 13 101 14 [1,3,13,8,10,0,5,6,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step370696 : Forces 13 101 14 [1,3,0,8,10,13,5,6,0,12,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step370697 : Forces 13 101 14 [1,3,0,8,10,0,5,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step291821 : Forces 13 101 13 [1,3,0,8,10,0,5,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step370694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370695⟩, True.intro⟩, True.intro⟩, step370696⟩, True.intro⟩, True.intro⟩, step370697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201319 : Forces 13 101 12 [1,3,0,8,10,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step291817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291818⟩, True.intro⟩, True.intro⟩, step291819⟩, True.intro⟩, True.intro⟩, step291820⟩, step291821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127186 : Forces 13 101 11 [1,3,0,8,10,0,5,6,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step201319
  decide +kernel

theorem step291822 : Forces 13 101 13 [1,3,0,8,0,10,5,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step291823 : Forces 13 101 13 [1,3,12,8,0,10,5,6,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step370698 : Forces 13 101 14 [1,3,0,8,12,10,5,6,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370699 : Forces 13 101 14 [1,3,13,8,12,10,5,6,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step414954 : Forces 13 101 15 [1,3,0,8,12,10,5,6,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414955 : Forces 13 101 15 [1,3,14,8,12,10,5,6,13,0,7,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step414956 : Forces 13 101 15 [1,3,0,8,12,10,5,6,13,14,7,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step370700 : Forces 13 101 14 [1,3,0,8,12,10,5,6,13,0,7,2] [] Required := by
  refine splitGap ?_ step414954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370701 : Forces 13 101 14 [1,3,0,8,12,10,5,6,0,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step291824 : Forces 13 101 13 [1,3,0,8,12,10,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step370698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370700⟩, step370701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370702 : Forces 13 101 14 [1,3,0,8,0,10,5,6,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370703 : Forces 13 101 14 [1,3,13,8,0,10,5,6,12,0,7,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step370704 : Forces 13 101 14 [1,3,0,8,13,10,5,6,12,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step414957 : Forces 13 101 15 [1,3,0,8,0,10,5,6,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414958 : Forces 13 101 15 [1,3,14,8,0,10,5,6,12,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step414959 : Forces 13 101 15 [1,3,0,8,14,10,5,6,12,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step370705 : Forces 13 101 14 [1,3,0,8,0,10,5,6,12,13,7,2] [] Required := by
  refine splitGap ?_ step414957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414958⟩, True.intro⟩, step414959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291825 : Forces 13 101 13 [1,3,0,8,0,10,5,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step370702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370703⟩, True.intro⟩, step370704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291826 : Forces 13 101 13 [1,3,0,8,0,10,5,6,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step201320 : Forces 13 101 12 [1,3,0,8,0,10,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step291822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291823⟩, True.intro⟩, step291824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291825⟩, step291826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127187 : Forces 13 101 11 [1,3,0,8,0,10,5,6,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step201320
  decide +kernel

theorem step291827 : Forces 13 101 13 [1,3,0,8,0,0,5,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step291828 : Forces 13 101 13 [1,3,12,8,0,0,5,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step370706 : Forces 13 101 14 [1,3,0,8,12,0,5,6,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step370707 : Forces 13 101 14 [1,3,13,8,12,0,5,6,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step414960 : Forces 13 101 15 [1,3,0,8,12,13,5,6,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414961 : Forces 13 101 15 [1,3,14,8,12,13,5,6,10,0,7,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step414962 : Forces 13 101 15 [1,3,0,8,12,13,5,6,10,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step370708 : Forces 13 101 14 [1,3,0,8,12,13,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step414960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370709 : Forces 13 101 14 [1,3,0,8,12,0,5,6,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step291829 : Forces 13 101 13 [1,3,0,8,12,0,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step370706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370707⟩, True.intro⟩, True.intro⟩, step370708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370710 : Forces 13 101 14 [1,3,0,8,0,12,5,6,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370711 : Forces 13 101 14 [1,3,13,8,0,12,5,6,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step370712 : Forces 13 101 14 [1,3,0,8,13,12,5,6,10,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step370713 : Forces 13 101 14 [1,3,0,8,0,12,5,6,10,13,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step291830 : Forces 13 101 13 [1,3,0,8,0,12,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step370710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370711⟩, True.intro⟩, step370712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291831 : Forces 13 101 13 [1,3,0,8,0,0,5,6,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step201321 : Forces 13 101 12 [1,3,0,8,0,0,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step291827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291828⟩, True.intro⟩, step291829⟩, step291830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127188 : Forces 13 101 11 [1,3,0,8,0,0,5,6,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step201321
  decide +kernel

theorem step291832 : Forces 13 101 13 [1,3,0,8,0,0,5,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step291833 : Forces 13 101 13 [1,3,12,8,0,0,5,6,0,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step370714 : Forces 13 101 14 [1,3,0,8,12,0,5,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370715 : Forces 13 101 14 [1,3,13,8,12,0,5,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step414963 : Forces 13 101 15 [1,3,0,8,12,13,5,6,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414964 : Forces 13 101 15 [1,3,14,8,12,13,5,6,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414965 : Forces 13 101 15 [1,3,0,8,12,13,5,6,14,10,7,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step370716 : Forces 13 101 14 [1,3,0,8,12,13,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step414963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370717 : Forces 13 101 14 [1,3,0,8,12,0,5,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step291834 : Forces 13 101 13 [1,3,0,8,12,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step370714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370715⟩, True.intro⟩, True.intro⟩, step370716⟩, True.intro⟩, True.intro⟩, step370717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291835 : Forces 13 101 13 [1,3,0,8,0,12,5,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step370718 : Forces 13 101 14 [1,3,0,8,0,0,5,6,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step370719 : Forces 13 101 14 [1,3,13,8,0,0,5,6,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370720 : Forces 13 101 14 [1,3,0,8,13,0,5,6,12,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step370721 : Forces 13 101 14 [1,3,0,8,0,13,5,6,12,10,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step291836 : Forces 13 101 13 [1,3,0,8,0,0,5,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step370718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370719⟩, True.intro⟩, step370720⟩, step370721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201322 : Forces 13 101 12 [1,3,0,8,0,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step291832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291833⟩, True.intro⟩, step291834⟩, step291835⟩, True.intro⟩, True.intro⟩, step291836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127189 : Forces 13 101 11 [1,3,0,8,0,0,5,6,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step201322
  decide +kernel

theorem step69926 : Forces 13 101 10 [1,3,0,8,0,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step127184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127185⟩, True.intro⟩, step127186⟩, step127187⟩, True.intro⟩, True.intro⟩, step127188⟩, step127189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32667 : Forces 13 101 9 [1,3,0,8,0,0,5,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69926
  decide +kernel

theorem step127190 : Forces 13 101 11 [1,3,0,0,8,0,5,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step127191 : Forces 13 101 11 [1,3,10,0,8,0,5,6,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step291837 : Forces 13 101 13 [1,3,0,10,8,0,5,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370722 : Forces 13 101 14 [1,3,12,10,8,0,5,6,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step370723 : Forces 13 101 14 [1,3,12,10,8,13,5,6,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step414966 : Forces 13 101 15 [1,3,12,10,8,0,5,6,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step414967 : Forces 13 101 15 [1,3,12,10,8,14,5,6,13,0,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step414968 : Forces 13 101 15 [1,3,12,10,8,0,5,6,13,14,7,2] [] Required := by
  refine collision 0 5 8 11 34 ?_
  decide +kernel

theorem step370724 : Forces 13 101 14 [1,3,12,10,8,0,5,6,13,0,7,2] [] Required := by
  refine splitGap ?_ step414966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370725 : Forces 13 101 14 [1,3,12,10,8,0,5,6,0,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step291838 : Forces 13 101 13 [1,3,12,10,8,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step370722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370723⟩, True.intro⟩, True.intro⟩, step370724⟩, step370725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370726 : Forces 13 101 14 [1,3,0,10,8,12,5,6,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370727 : Forces 13 101 14 [1,3,13,10,8,12,5,6,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step414969 : Forces 13 101 15 [1,3,0,10,8,12,5,6,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414970 : Forces 13 101 15 [1,3,14,10,8,12,5,6,13,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step414971 : Forces 13 101 15 [1,3,0,10,8,12,5,6,13,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step370728 : Forces 13 101 14 [1,3,0,10,8,12,5,6,13,0,7,2] [] Required := by
  refine splitGap ?_ step414969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370729 : Forces 13 101 14 [1,3,0,10,8,12,5,6,0,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step291839 : Forces 13 101 13 [1,3,0,10,8,12,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step370726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370728⟩, step370729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291840 : Forces 13 101 13 [1,3,0,10,8,0,5,6,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step370730 : Forces 13 101 14 [1,3,0,10,8,0,5,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step414972 : Forces 13 101 15 [1,3,13,10,8,0,5,6,0,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step414973 : Forces 13 101 15 [1,3,13,10,8,14,5,6,0,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step414974 : Forces 13 101 15 [1,3,13,10,8,0,5,6,14,12,7,2] [] Required := by
  refine collision 0 5 8 12 35 ?_
  decide +kernel

theorem step370731 : Forces 13 101 14 [1,3,13,10,8,0,5,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step414972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414973⟩, True.intro⟩, True.intro⟩, step414974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370732 : Forces 13 101 14 [1,3,0,10,8,13,5,6,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step370733 : Forces 13 101 14 [1,3,0,10,8,0,5,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step291841 : Forces 13 101 13 [1,3,0,10,8,0,5,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step370730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370731⟩, True.intro⟩, True.intro⟩, step370732⟩, True.intro⟩, True.intro⟩, step370733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201323 : Forces 13 101 12 [1,3,0,10,8,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step291837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291838⟩, True.intro⟩, True.intro⟩, step291839⟩, True.intro⟩, True.intro⟩, step291840⟩, step291841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127192 : Forces 13 101 11 [1,3,0,10,8,0,5,6,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step201323
  decide +kernel

theorem step291842 : Forces 13 101 13 [1,3,0,0,8,10,5,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step291843 : Forces 13 101 13 [1,3,12,0,8,10,5,6,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step370734 : Forces 13 101 14 [1,3,0,12,8,10,5,6,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370735 : Forces 13 101 14 [1,3,13,12,8,10,5,6,0,0,7,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step414975 : Forces 13 101 15 [1,3,0,12,8,10,5,6,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414976 : Forces 13 101 15 [1,3,14,12,8,10,5,6,13,0,7,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step414977 : Forces 13 101 15 [1,3,0,12,8,10,5,6,13,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step370736 : Forces 13 101 14 [1,3,0,12,8,10,5,6,13,0,7,2] [] Required := by
  refine splitGap ?_ step414975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370737 : Forces 13 101 14 [1,3,0,12,8,10,5,6,0,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step291844 : Forces 13 101 13 [1,3,0,12,8,10,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step370734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370736⟩, step370737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291845 : Forces 13 101 13 [1,3,0,0,8,10,5,6,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step291846 : Forces 13 101 13 [1,3,0,0,8,10,5,6,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step201324 : Forces 13 101 12 [1,3,0,0,8,10,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step291842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291843⟩, step291844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291845⟩, step291846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127193 : Forces 13 101 11 [1,3,0,0,8,10,5,6,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step201324
  decide +kernel

theorem step291847 : Forces 13 101 13 [1,3,0,0,8,0,5,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step291848 : Forces 13 101 13 [1,3,12,0,8,0,5,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step370738 : Forces 13 101 14 [1,3,0,12,8,0,5,6,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step370739 : Forces 13 101 14 [1,3,13,12,8,0,5,6,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step370740 : Forces 13 101 14 [1,3,0,12,8,13,5,6,10,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step370741 : Forces 13 101 14 [1,3,0,12,8,0,5,6,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step291849 : Forces 13 101 13 [1,3,0,12,8,0,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step370738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370739⟩, True.intro⟩, True.intro⟩, step370740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370742 : Forces 13 101 14 [1,3,0,0,8,12,5,6,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step370743 : Forces 13 101 14 [1,3,13,0,8,12,5,6,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step370744 : Forces 13 101 14 [1,3,0,13,8,12,5,6,10,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step370745 : Forces 13 101 14 [1,3,0,0,8,12,5,6,10,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step291850 : Forces 13 101 13 [1,3,0,0,8,12,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step370742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370743⟩, step370744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291851 : Forces 13 101 13 [1,3,0,0,8,0,5,6,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step201325 : Forces 13 101 12 [1,3,0,0,8,0,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step291847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291848⟩, step291849⟩, True.intro⟩, step291850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127194 : Forces 13 101 11 [1,3,0,0,8,0,5,6,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step201325
  decide +kernel

theorem step291852 : Forces 13 101 13 [1,3,0,0,8,0,5,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step370746 : Forces 13 101 14 [1,3,12,0,8,0,5,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step414978 : Forces 13 101 15 [1,3,12,13,8,0,5,6,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step414979 : Forces 13 101 15 [1,3,12,13,8,14,5,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step414980 : Forces 13 101 15 [1,3,12,13,8,0,5,6,14,10,7,2] [] Required := by
  refine collision 2 5 8 12 33 ?_
  decide +kernel

theorem step370747 : Forces 13 101 14 [1,3,12,13,8,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step414978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414979⟩, True.intro⟩, True.intro⟩, step414980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370748 : Forces 13 101 14 [1,3,12,0,8,13,5,6,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step370749 : Forces 13 101 14 [1,3,12,0,8,0,5,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step291853 : Forces 13 101 13 [1,3,12,0,8,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step370746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370747⟩, True.intro⟩, step370748⟩, True.intro⟩, True.intro⟩, step370749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370750 : Forces 13 101 14 [1,3,0,12,8,0,5,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370751 : Forces 13 101 14 [1,3,13,12,8,0,5,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step414981 : Forces 13 101 15 [1,3,0,12,8,13,5,6,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414982 : Forces 13 101 15 [1,3,14,12,8,13,5,6,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414983 : Forces 13 101 15 [1,3,0,12,8,13,5,6,14,10,7,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step370752 : Forces 13 101 14 [1,3,0,12,8,13,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step414981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370753 : Forces 13 101 14 [1,3,0,12,8,0,5,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step291854 : Forces 13 101 13 [1,3,0,12,8,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step370750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370751⟩, True.intro⟩, True.intro⟩, step370752⟩, True.intro⟩, True.intro⟩, step370753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291855 : Forces 13 101 13 [1,3,0,0,8,12,5,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step370754 : Forces 13 101 14 [1,3,0,0,8,0,5,6,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step370755 : Forces 13 101 14 [1,3,13,0,8,0,5,6,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370756 : Forces 13 101 14 [1,3,0,13,8,0,5,6,12,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step370757 : Forces 13 101 14 [1,3,0,0,8,13,5,6,12,10,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step291856 : Forces 13 101 13 [1,3,0,0,8,0,5,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step370754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370755⟩, step370756⟩, True.intro⟩, step370757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201326 : Forces 13 101 12 [1,3,0,0,8,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step291852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291853⟩, step291854⟩, True.intro⟩, step291855⟩, True.intro⟩, True.intro⟩, step291856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127195 : Forces 13 101 11 [1,3,0,0,8,0,5,6,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step201326
  decide +kernel

theorem step69927 : Forces 13 101 10 [1,3,0,0,8,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step127190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127191⟩, step127192⟩, True.intro⟩, step127193⟩, True.intro⟩, True.intro⟩, step127194⟩, step127195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32668 : Forces 13 101 9 [1,3,0,0,8,0,5,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69927
  decide +kernel

theorem step127196 : Forces 13 101 11 [1,3,0,0,0,8,5,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step127197 : Forces 13 101 11 [1,3,10,0,0,8,5,6,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step291857 : Forces 13 101 13 [1,3,0,10,0,8,5,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step291858 : Forces 13 101 13 [1,3,12,10,0,8,5,6,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step414984 : Forces 13 101 15 [1,3,0,10,12,8,5,6,0,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step414985 : Forces 13 101 15 [1,3,14,10,12,8,5,6,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x195494a04a4e)] ?_
  decide +kernel

theorem step414986 : Forces 13 101 15 [1,3,0,10,12,8,5,6,14,0,7,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step436707 : Forces 13 101 16 [1,3,0,10,12,8,5,6,0,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436708 : Forces 13 101 16 [1,3,15,10,12,8,5,6,0,14,7,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step436709 : Forces 13 101 16 [1,3,0,10,12,8,5,6,15,14,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step414987 : Forces 13 101 15 [1,3,0,10,12,8,5,6,0,14,7,2] [] Required := by
  refine splitGap ?_ step436707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370758 : Forces 13 101 14 [1,3,0,10,12,8,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step414984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414986⟩, step414987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291859 : Forces 13 101 13 [1,3,0,10,12,8,5,6,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step370758
  decide +kernel

theorem step414988 : Forces 13 101 15 [1,3,0,10,0,8,5,6,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step414989 : Forces 13 101 15 [1,3,14,10,0,8,5,6,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step436710 : Forces 13 101 16 [1,3,0,10,14,8,5,6,12,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436711 : Forces 13 101 16 [1,3,15,10,14,8,5,6,12,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step436712 : Forces 13 101 16 [1,3,0,10,14,8,5,6,12,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step414990 : Forces 13 101 15 [1,3,0,10,14,8,5,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step436710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414991 : Forces 13 101 15 [1,3,0,10,0,8,5,6,12,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step370759 : Forces 13 101 14 [1,3,0,10,0,8,5,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step414988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414989⟩, True.intro⟩, step414990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291860 : Forces 13 101 13 [1,3,0,10,0,8,5,6,12,0,7,2] [] Required := by
  refine advance 5 7 ?_ step370759
  decide +kernel

theorem step291861 : Forces 13 101 13 [1,3,0,10,0,8,5,6,0,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step201327 : Forces 13 101 12 [1,3,0,10,0,8,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step291857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291858⟩, True.intro⟩, step291859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291860⟩, step291861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127198 : Forces 13 101 11 [1,3,0,10,0,8,5,6,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step201327
  decide +kernel

theorem step291862 : Forces 13 101 13 [1,3,0,0,10,8,5,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step291863 : Forces 13 101 13 [1,3,12,0,10,8,5,6,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a02908),(1,p 0x5494a42908)] ?_
  decide +kernel

theorem step414992 : Forces 13 101 15 [1,3,0,12,10,8,5,6,0,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step414993 : Forces 13 101 15 [1,3,14,12,10,8,5,6,0,0,7,2] [] Required := by
  refine collision 1 4 4 8 29 ?_
  decide +kernel

theorem step436713 : Forces 13 101 16 [1,3,0,12,10,8,5,6,14,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436714 : Forces 13 101 16 [1,3,15,12,10,8,5,6,14,0,7,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step436715 : Forces 13 101 16 [1,3,0,12,10,8,5,6,14,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step414994 : Forces 13 101 15 [1,3,0,12,10,8,5,6,14,0,7,2] [] Required := by
  refine splitGap ?_ step436713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414995 : Forces 13 101 15 [1,3,0,12,10,8,5,6,0,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step370760 : Forces 13 101 14 [1,3,0,12,10,8,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step414992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414994⟩, step414995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291864 : Forces 13 101 13 [1,3,0,12,10,8,5,6,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step370760
  decide +kernel

theorem step291865 : Forces 13 101 13 [1,3,0,0,10,8,5,6,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step291866 : Forces 13 101 13 [1,3,0,0,10,8,5,6,0,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step201328 : Forces 13 101 12 [1,3,0,0,10,8,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step291862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291863⟩, step291864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291865⟩, step291866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127199 : Forces 13 101 11 [1,3,0,0,10,8,5,6,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step201328
  decide +kernel

theorem step291867 : Forces 13 101 13 [1,3,0,0,0,8,5,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step291868 : Forces 13 101 13 [1,3,12,0,0,8,5,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step414996 : Forces 13 101 15 [1,3,0,12,0,8,5,6,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step414997 : Forces 13 101 15 [1,3,14,12,0,8,5,6,10,0,7,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step436716 : Forces 13 101 16 [1,3,0,12,14,8,5,6,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436717 : Forces 13 101 16 [1,3,15,12,14,8,5,6,10,0,7,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step436718 : Forces 13 101 16 [1,3,0,12,14,8,5,6,10,15,7,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step414998 : Forces 13 101 15 [1,3,0,12,14,8,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step436716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414999 : Forces 13 101 15 [1,3,0,12,0,8,5,6,10,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step370761 : Forces 13 101 14 [1,3,0,12,0,8,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step414996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414997⟩, True.intro⟩, step414998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291869 : Forces 13 101 13 [1,3,0,12,0,8,5,6,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step370761
  decide +kernel

theorem step291870 : Forces 13 101 13 [1,3,0,0,12,8,5,6,10,0,7,2] [] Required := by
  refine priced 10000 [(2222,p 0xc94a48b1c318818c2),(1111,p 0x14a5091c318818c2),(4445,p 0x2108)] ?_
  decide +kernel

theorem step291871 : Forces 13 101 13 [1,3,0,0,0,8,5,6,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step201329 : Forces 13 101 12 [1,3,0,0,0,8,5,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step291867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291868⟩, step291869⟩, step291870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127200 : Forces 13 101 11 [1,3,0,0,0,8,5,6,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step201329
  decide +kernel

theorem step127201 : Forces 13 101 11 [1,3,0,0,0,8,5,6,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step69928 : Forces 13 101 10 [1,3,0,0,0,8,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step127196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127197⟩, step127198⟩, step127199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127200⟩, step127201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32669 : Forces 13 101 9 [1,3,0,0,0,8,5,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69928
  decide +kernel

theorem step127202 : Forces 13 101 11 [1,3,0,0,0,0,5,6,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step127203 : Forces 13 101 11 [1,3,10,0,0,0,5,6,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step291872 : Forces 13 101 13 [1,3,0,10,0,0,5,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step291873 : Forces 13 101 13 [1,3,12,10,0,0,5,6,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step370762 : Forces 13 101 14 [1,3,0,10,12,0,5,6,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step436719 : Forces 13 101 16 [1,3,13,10,12,0,5,6,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step436720 : Forces 13 101 16 [1,3,13,10,12,15,5,6,8,0,7,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step436721 : Forces 13 101 16 [1,3,13,10,12,0,5,6,8,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step415000 : Forces 13 101 15 [1,3,13,10,12,0,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step436719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370763 : Forces 13 101 14 [1,3,13,10,12,0,5,6,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step415000
  decide +kernel

theorem step436722 : Forces 13 101 16 [1,3,0,10,12,13,5,6,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436723 : Forces 13 101 16 [1,3,15,10,12,13,5,6,8,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step436724 : Forces 13 101 16 [1,3,0,10,12,13,5,6,8,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step415001 : Forces 13 101 15 [1,3,0,10,12,13,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step436722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370764 : Forces 13 101 14 [1,3,0,10,12,13,5,6,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step415001
  decide +kernel

theorem step370765 : Forces 13 101 14 [1,3,0,10,12,0,5,6,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step291874 : Forces 13 101 13 [1,3,0,10,12,0,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step370762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370763⟩, True.intro⟩, True.intro⟩, step370764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370766 : Forces 13 101 14 [1,3,0,10,0,12,5,6,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370767 : Forces 13 101 14 [1,3,13,10,0,12,5,6,8,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step370768 : Forces 13 101 14 [1,3,0,10,13,12,5,6,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step370769 : Forces 13 101 14 [1,3,0,10,0,12,5,6,8,13,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step291875 : Forces 13 101 13 [1,3,0,10,0,12,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step370766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370767⟩, True.intro⟩, step370768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291876 : Forces 13 101 13 [1,3,0,10,0,0,5,6,8,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step201330 : Forces 13 101 12 [1,3,0,10,0,0,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step291872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291873⟩, True.intro⟩, step291874⟩, step291875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127204 : Forces 13 101 11 [1,3,0,10,0,0,5,6,8,0,7,2] [] Required := by
  refine advance 6 8 ?_ step201330
  decide +kernel

theorem step291877 : Forces 13 101 13 [1,3,0,0,10,0,5,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step291878 : Forces 13 101 13 [1,3,12,0,10,0,5,6,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step370770 : Forces 13 101 14 [1,3,0,12,10,0,5,6,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step436725 : Forces 13 101 16 [1,3,13,12,10,0,5,6,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step436726 : Forces 13 101 16 [1,3,13,12,10,15,5,6,8,0,7,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step436727 : Forces 13 101 16 [1,3,13,12,10,0,5,6,8,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step415002 : Forces 13 101 15 [1,3,13,12,10,0,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step436725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370771 : Forces 13 101 14 [1,3,13,12,10,0,5,6,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step415002
  decide +kernel

theorem step436728 : Forces 13 101 16 [1,3,0,12,10,13,5,6,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436729 : Forces 13 101 16 [1,3,15,12,10,13,5,6,8,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step436730 : Forces 13 101 16 [1,3,0,12,10,13,5,6,8,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step415003 : Forces 13 101 15 [1,3,0,12,10,13,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step436728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370772 : Forces 13 101 14 [1,3,0,12,10,13,5,6,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step415003
  decide +kernel

theorem step370773 : Forces 13 101 14 [1,3,0,12,10,0,5,6,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step291879 : Forces 13 101 13 [1,3,0,12,10,0,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step370770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370771⟩, True.intro⟩, True.intro⟩, step370772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370774 : Forces 13 101 14 [1,3,0,0,10,12,5,6,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step370775 : Forces 13 101 14 [1,3,13,0,10,12,5,6,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step370776 : Forces 13 101 14 [1,3,0,13,10,12,5,6,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step370777 : Forces 13 101 14 [1,3,0,0,10,12,5,6,8,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step291880 : Forces 13 101 13 [1,3,0,0,10,12,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step370774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370775⟩, step370776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291881 : Forces 13 101 13 [1,3,0,0,10,0,5,6,8,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step201331 : Forces 13 101 12 [1,3,0,0,10,0,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step291877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291878⟩, step291879⟩, True.intro⟩, step291880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127205 : Forces 13 101 11 [1,3,0,0,10,0,5,6,8,0,7,2] [] Required := by
  refine advance 6 8 ?_ step201331
  decide +kernel

theorem step291882 : Forces 13 101 13 [1,3,0,0,0,10,5,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step291883 : Forces 13 101 13 [1,3,12,0,0,10,5,6,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step370778 : Forces 13 101 14 [1,3,0,12,0,10,5,6,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370779 : Forces 13 101 14 [1,3,13,12,0,10,5,6,8,0,7,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step370780 : Forces 13 101 14 [1,3,0,12,13,10,5,6,8,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c528c2c518828c2),(3077,p 0x18c6)] ?_
  decide +kernel

theorem step370781 : Forces 13 101 14 [1,3,0,12,0,10,5,6,8,13,7,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step291884 : Forces 13 101 13 [1,3,0,12,0,10,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step370778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370779⟩, True.intro⟩, step370780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291885 : Forces 13 101 13 [1,3,0,0,12,10,5,6,8,0,7,2] [] Required := by
  refine priced 9999 [(714,p 0x64c5246290314714a3112c518828c2),(715,p 0x14a5091c318818c2),(1428,p 0x1218c6)] ?_
  decide +kernel

theorem step291886 : Forces 13 101 13 [1,3,0,0,0,10,5,6,8,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step201332 : Forces 13 101 12 [1,3,0,0,0,10,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step291882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291883⟩, step291884⟩, step291885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127206 : Forces 13 101 11 [1,3,0,0,0,10,5,6,8,0,7,2] [] Required := by
  refine advance 6 8 ?_ step201332
  decide +kernel

theorem step127207 : Forces 13 101 11 [1,3,0,0,0,0,5,6,8,10,7,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step69929 : Forces 13 101 10 [1,3,0,0,0,0,5,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step127202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127203⟩, step127204⟩, step127205⟩, step127206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32670 : Forces 13 101 9 [1,3,0,0,0,0,5,6,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69929
  decide +kernel

theorem step127208 : Forces 13 101 11 [1,3,0,0,0,0,5,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step127209 : Forces 13 101 11 [1,3,10,0,0,0,5,6,0,8,7,2] [] Required := by
  refine priced 9999 [(769,p 0xc98940a49c8a268a41852082902),(2308,p 0x94a47962108)] ?_
  decide +kernel

theorem step291887 : Forces 13 101 13 [1,3,0,10,0,0,5,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step291888 : Forces 13 101 13 [1,3,12,10,0,0,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370782 : Forces 13 101 14 [1,3,0,10,12,0,5,6,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370783 : Forces 13 101 14 [1,3,13,10,12,0,5,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415004 : Forces 13 101 15 [1,3,0,10,12,13,5,6,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415005 : Forces 13 101 15 [1,3,14,10,12,13,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415006 : Forces 13 101 15 [1,3,0,10,12,13,5,6,14,8,7,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step370784 : Forces 13 101 14 [1,3,0,10,12,13,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step415004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370785 : Forces 13 101 14 [1,3,0,10,12,0,5,6,13,8,7,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step291889 : Forces 13 101 13 [1,3,0,10,12,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step370782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370783⟩, True.intro⟩, True.intro⟩, step370784⟩, True.intro⟩, True.intro⟩, step370785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291890 : Forces 13 101 13 [1,3,0,10,0,12,5,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step291891 : Forces 13 101 13 [1,3,0,10,0,0,5,6,12,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step201333 : Forces 13 101 12 [1,3,0,10,0,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step291887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291888⟩, True.intro⟩, step291889⟩, step291890⟩, True.intro⟩, True.intro⟩, step291891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127210 : Forces 13 101 11 [1,3,0,10,0,0,5,6,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step201333
  decide +kernel

theorem step291892 : Forces 13 101 13 [1,3,0,0,10,0,5,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step291893 : Forces 13 101 13 [1,3,12,0,10,0,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370786 : Forces 13 101 14 [1,3,0,12,10,0,5,6,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370787 : Forces 13 101 14 [1,3,13,12,10,0,5,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415007 : Forces 13 101 15 [1,3,0,12,10,13,5,6,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415008 : Forces 13 101 15 [1,3,14,12,10,13,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415009 : Forces 13 101 15 [1,3,0,12,10,13,5,6,14,8,7,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step370788 : Forces 13 101 14 [1,3,0,12,10,13,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step415007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370789 : Forces 13 101 14 [1,3,0,12,10,0,5,6,13,8,7,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step291894 : Forces 13 101 13 [1,3,0,12,10,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step370786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370787⟩, True.intro⟩, True.intro⟩, step370788⟩, True.intro⟩, True.intro⟩, step370789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291895 : Forces 13 101 13 [1,3,0,0,10,12,5,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step291896 : Forces 13 101 13 [1,3,0,0,10,0,5,6,12,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step201334 : Forces 13 101 12 [1,3,0,0,10,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step291892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291893⟩, step291894⟩, True.intro⟩, step291895⟩, True.intro⟩, True.intro⟩, step291896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127211 : Forces 13 101 11 [1,3,0,0,10,0,5,6,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step201334
  decide +kernel

theorem step127212 : Forces 13 101 11 [1,3,0,0,0,10,5,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step127213 : Forces 13 101 11 [1,3,0,0,0,0,5,6,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step69930 : Forces 13 101 10 [1,3,0,0,0,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step127208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127209⟩, step127210⟩, step127211⟩, step127212⟩, True.intro⟩, True.intro⟩, step127213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32671 : Forces 13 101 9 [1,3,0,0,0,0,5,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step69930
  decide +kernel

theorem step14546 : Forces 13 101 8 [1,3,0,0,0,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step32665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32666⟩, step32667⟩, step32668⟩, step32669⟩, True.intro⟩, True.intro⟩, step32670⟩, step32671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14547 : Forces 13 101 8 [1,3,0,0,0,0,5,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
