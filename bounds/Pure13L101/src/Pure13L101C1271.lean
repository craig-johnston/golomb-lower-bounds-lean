import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step139728 : Forces 13 101 11 [1,4,0,6,0,0,3,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step139729 : Forces 13 101 11 [1,4,10,6,0,0,3,8,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step309958 : Forces 13 101 13 [1,4,0,6,10,0,3,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step309959 : Forces 13 101 13 [1,4,12,6,10,0,3,8,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step381636 : Forces 13 101 14 [1,4,0,6,10,12,3,8,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step381637 : Forces 13 101 14 [1,4,13,6,10,12,3,8,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step420806 : Forces 13 101 15 [1,4,0,6,10,12,3,8,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420807 : Forces 13 101 15 [1,4,14,6,10,12,3,8,13,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step420808 : Forces 13 101 15 [1,4,0,6,10,12,3,8,13,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step381638 : Forces 13 101 14 [1,4,0,6,10,12,3,8,13,0,7,2] [] Required := by
  refine splitGap ?_ step420806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381639 : Forces 13 101 14 [1,4,0,6,10,12,3,8,0,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step309960 : Forces 13 101 13 [1,4,0,6,10,12,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step381636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381638⟩, step381639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381640 : Forces 13 101 14 [1,4,0,6,10,0,3,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step381641 : Forces 13 101 14 [1,4,13,6,10,0,3,8,12,0,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step381642 : Forces 13 101 14 [1,4,0,6,10,13,3,8,12,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step381643 : Forces 13 101 14 [1,4,0,6,10,0,3,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step309961 : Forces 13 101 13 [1,4,0,6,10,0,3,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step381640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381641⟩, True.intro⟩, True.intro⟩, step381642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381644 : Forces 13 101 14 [1,4,0,6,10,0,3,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381645 : Forces 13 101 14 [1,4,13,6,10,0,3,8,0,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step381646 : Forces 13 101 14 [1,4,0,6,10,13,3,8,0,12,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step381647 : Forces 13 101 14 [1,4,0,6,10,0,3,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step309962 : Forces 13 101 13 [1,4,0,6,10,0,3,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step381644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381645⟩, True.intro⟩, True.intro⟩, step381646⟩, True.intro⟩, True.intro⟩, step381647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217021 : Forces 13 101 12 [1,4,0,6,10,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step309958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309959⟩, True.intro⟩, True.intro⟩, step309960⟩, True.intro⟩, True.intro⟩, step309961⟩, step309962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139730 : Forces 13 101 11 [1,4,0,6,10,0,3,8,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step217021
  decide +kernel

theorem step309963 : Forces 13 101 13 [1,4,0,6,0,10,3,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step309964 : Forces 13 101 13 [1,4,12,6,0,10,3,8,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step420809 : Forces 13 101 15 [1,4,0,6,12,10,3,8,0,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step420810 : Forces 13 101 15 [1,4,14,6,12,10,3,8,0,0,7,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step420811 : Forces 13 101 15 [1,4,0,6,12,10,3,8,14,0,7,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step420812 : Forces 13 101 15 [1,4,0,6,12,10,3,8,0,14,7,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step381648 : Forces 13 101 14 [1,4,0,6,12,10,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step420809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420811⟩, step420812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309965 : Forces 13 101 13 [1,4,0,6,12,10,3,8,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step381648
  decide +kernel

theorem step420813 : Forces 13 101 15 [1,4,0,6,0,10,3,8,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step420814 : Forces 13 101 15 [1,4,14,6,0,10,3,8,12,0,7,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step420815 : Forces 13 101 15 [1,4,0,6,14,10,3,8,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step420816 : Forces 13 101 15 [1,4,0,6,0,10,3,8,12,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step381649 : Forces 13 101 14 [1,4,0,6,0,10,3,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step420813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420814⟩, True.intro⟩, step420815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309966 : Forces 13 101 13 [1,4,0,6,0,10,3,8,12,0,7,2] [] Required := by
  refine advance 5 7 ?_ step381649
  decide +kernel

theorem step309967 : Forces 13 101 13 [1,4,0,6,0,10,3,8,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step217022 : Forces 13 101 12 [1,4,0,6,0,10,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step309963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309964⟩, True.intro⟩, step309965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309966⟩, step309967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139731 : Forces 13 101 11 [1,4,0,6,0,10,3,8,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step217022
  decide +kernel

theorem step309968 : Forces 13 101 13 [1,4,0,6,0,0,3,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step309969 : Forces 13 101 13 [1,4,12,6,0,0,3,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step309970 : Forces 13 101 13 [1,4,0,6,12,0,3,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step381650 : Forces 13 101 14 [1,4,0,6,0,12,3,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381651 : Forces 13 101 14 [1,4,13,6,0,12,3,8,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step420817 : Forces 13 101 15 [1,4,0,6,13,12,3,8,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420818 : Forces 13 101 15 [1,4,14,6,13,12,3,8,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step420819 : Forces 13 101 15 [1,4,0,6,13,12,3,8,10,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step381652 : Forces 13 101 14 [1,4,0,6,13,12,3,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step420817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381653 : Forces 13 101 14 [1,4,0,6,0,12,3,8,10,13,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step309971 : Forces 13 101 13 [1,4,0,6,0,12,3,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step381650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381651⟩, True.intro⟩, step381652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309972 : Forces 13 101 13 [1,4,0,6,0,0,3,8,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217023 : Forces 13 101 12 [1,4,0,6,0,0,3,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step309968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309969⟩, True.intro⟩, step309970⟩, step309971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139732 : Forces 13 101 11 [1,4,0,6,0,0,3,8,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step217023
  decide +kernel

theorem step309973 : Forces 13 101 13 [1,4,0,6,0,0,3,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step309974 : Forces 13 101 13 [1,4,12,6,0,0,3,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step381654 : Forces 13 101 14 [1,4,0,6,12,0,3,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381655 : Forces 13 101 14 [1,4,13,6,12,0,3,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step420820 : Forces 13 101 15 [1,4,0,6,12,13,3,8,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420821 : Forces 13 101 15 [1,4,14,6,12,13,3,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420822 : Forces 13 101 15 [1,4,0,6,12,13,3,8,14,10,7,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step381656 : Forces 13 101 14 [1,4,0,6,12,13,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step420820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381657 : Forces 13 101 14 [1,4,0,6,12,0,3,8,13,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step309975 : Forces 13 101 13 [1,4,0,6,12,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step381654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381655⟩, True.intro⟩, True.intro⟩, step381656⟩, True.intro⟩, True.intro⟩, step381657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381658 : Forces 13 101 14 [1,4,0,6,0,12,3,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step381659 : Forces 13 101 14 [1,4,13,6,0,12,3,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step381660 : Forces 13 101 14 [1,4,0,6,13,12,3,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step381661 : Forces 13 101 14 [1,4,0,6,0,12,3,8,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step309976 : Forces 13 101 13 [1,4,0,6,0,12,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step381658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381659⟩, True.intro⟩, step381660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381662 : Forces 13 101 14 [1,4,0,6,0,0,3,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step381663 : Forces 13 101 14 [1,4,13,6,0,0,3,8,12,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step381664 : Forces 13 101 14 [1,4,0,6,13,0,3,8,12,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step420823 : Forces 13 101 15 [1,4,0,6,0,13,3,8,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420824 : Forces 13 101 15 [1,4,14,6,0,13,3,8,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420825 : Forces 13 101 15 [1,4,0,6,14,13,3,8,12,10,7,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step381665 : Forces 13 101 14 [1,4,0,6,0,13,3,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step420823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420824⟩, True.intro⟩, step420825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309977 : Forces 13 101 13 [1,4,0,6,0,0,3,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step381662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381663⟩, True.intro⟩, step381664⟩, step381665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217024 : Forces 13 101 12 [1,4,0,6,0,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step309973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309974⟩, True.intro⟩, step309975⟩, step309976⟩, True.intro⟩, True.intro⟩, step309977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139733 : Forces 13 101 11 [1,4,0,6,0,0,3,8,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step217024
  decide +kernel

theorem step79336 : Forces 13 101 10 [1,4,0,6,0,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step139728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139729⟩, True.intro⟩, step139730⟩, step139731⟩, True.intro⟩, True.intro⟩, step139732⟩, step139733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37723 : Forces 13 101 9 [1,4,0,6,0,0,3,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79336
  decide +kernel

theorem step139734 : Forces 13 101 11 [1,4,0,6,0,0,3,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step139735 : Forces 13 101 11 [1,4,10,6,0,0,3,0,8,0,7,2] [] Required := by
  refine priced 10002 [(556,p 0x193149264a0e44f1ca40a51852882942),(555,p 0x3252924c941c89a2948),(1111,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step217025 : Forces 13 101 12 [1,4,0,6,10,0,3,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217026 : Forces 13 101 12 [1,4,11,6,10,0,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step309978 : Forces 13 101 13 [1,4,0,6,10,11,3,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309979 : Forces 13 101 13 [1,4,12,6,10,11,3,0,8,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step381666 : Forces 13 101 14 [1,4,0,6,10,11,3,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step381667 : Forces 13 101 14 [1,4,13,6,10,11,3,12,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step381668 : Forces 13 101 14 [1,4,0,6,10,11,3,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step309980 : Forces 13 101 13 [1,4,0,6,10,11,3,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step381666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309981 : Forces 13 101 13 [1,4,0,6,10,11,3,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step217027 : Forces 13 101 12 [1,4,0,6,10,11,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step309978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309980⟩, True.intro⟩, step309981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309982 : Forces 13 101 13 [1,4,0,6,10,0,3,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step309983 : Forces 13 101 13 [1,4,12,6,10,0,3,11,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step309984 : Forces 13 101 13 [1,4,0,6,10,12,3,11,8,0,7,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step309985 : Forces 13 101 13 [1,4,0,6,10,0,3,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step217028 : Forces 13 101 12 [1,4,0,6,10,0,3,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step309982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309983⟩, True.intro⟩, True.intro⟩, step309984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309986 : Forces 13 101 13 [1,4,0,6,10,0,3,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step309987 : Forces 13 101 13 [1,4,12,6,10,0,3,0,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step309988 : Forces 13 101 13 [1,4,0,6,10,12,3,0,8,11,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step309989 : Forces 13 101 13 [1,4,0,6,10,0,3,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step217029 : Forces 13 101 12 [1,4,0,6,10,0,3,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step309986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309987⟩, True.intro⟩, True.intro⟩, step309988⟩, True.intro⟩, step309989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139736 : Forces 13 101 11 [1,4,0,6,10,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step217025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217026⟩, True.intro⟩, True.intro⟩, step217027⟩, True.intro⟩, step217028⟩, True.intro⟩, step217029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217030 : Forces 13 101 12 [1,4,0,6,0,10,3,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step309990 : Forces 13 101 13 [1,4,11,6,0,10,3,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step309991 : Forces 13 101 13 [1,4,11,6,12,10,3,0,8,0,7,2] [] Required := by
  refine collision 0 4 4 6 22 ?_
  decide +kernel

theorem step309992 : Forces 13 101 13 [1,4,11,6,0,10,3,12,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step309993 : Forces 13 101 13 [1,4,11,6,0,10,3,0,8,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step217031 : Forces 13 101 12 [1,4,11,6,0,10,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step309990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309991⟩, True.intro⟩, True.intro⟩, step309992⟩, True.intro⟩, step309993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309994 : Forces 13 101 13 [1,4,0,6,11,10,3,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309995 : Forces 13 101 13 [1,4,12,6,11,10,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step420826 : Forces 13 101 15 [1,4,0,6,11,10,3,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420827 : Forces 13 101 15 [1,4,14,6,11,10,3,12,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step420828 : Forces 13 101 15 [1,4,0,6,11,10,3,12,8,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step381669 : Forces 13 101 14 [1,4,0,6,11,10,3,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step420826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309996 : Forces 13 101 13 [1,4,0,6,11,10,3,12,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step381669
  decide +kernel

theorem step309997 : Forces 13 101 13 [1,4,0,6,11,10,3,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step217032 : Forces 13 101 12 [1,4,0,6,11,10,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step309994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309996⟩, True.intro⟩, step309997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309998 : Forces 13 101 13 [1,4,0,6,0,10,3,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309999 : Forces 13 101 13 [1,4,12,6,0,10,3,11,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step310000 : Forces 13 101 13 [1,4,0,6,12,10,3,11,8,0,7,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step310001 : Forces 13 101 13 [1,4,0,6,0,10,3,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step217033 : Forces 13 101 12 [1,4,0,6,0,10,3,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step309998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309999⟩, True.intro⟩, step310000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310002 : Forces 13 101 13 [1,4,0,6,0,10,3,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310003 : Forces 13 101 13 [1,4,12,6,0,10,3,0,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step310004 : Forces 13 101 13 [1,4,0,6,12,10,3,0,8,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step310005 : Forces 13 101 13 [1,4,0,6,0,10,3,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step217034 : Forces 13 101 12 [1,4,0,6,0,10,3,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step310002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310003⟩, True.intro⟩, step310004⟩, True.intro⟩, True.intro⟩, step310005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139737 : Forces 13 101 11 [1,4,0,6,0,10,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step217030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217031⟩, True.intro⟩, step217032⟩, True.intro⟩, True.intro⟩, step217033⟩, True.intro⟩, step217034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217035 : Forces 13 101 12 [1,4,0,6,0,0,3,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step217036 : Forces 13 101 12 [1,4,11,6,0,0,3,10,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step310006 : Forces 13 101 13 [1,4,0,6,11,0,3,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310007 : Forces 13 101 13 [1,4,12,6,11,0,3,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step420829 : Forces 13 101 15 [1,4,0,6,11,12,3,10,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420830 : Forces 13 101 15 [1,4,14,6,11,12,3,10,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step420831 : Forces 13 101 15 [1,4,0,6,11,12,3,10,8,14,7,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step381670 : Forces 13 101 14 [1,4,0,6,11,12,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step420829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310008 : Forces 13 101 13 [1,4,0,6,11,12,3,10,8,0,7,2] [] Required := by
  refine advance 6 8 ?_ step381670
  decide +kernel

theorem step310009 : Forces 13 101 13 [1,4,0,6,11,0,3,10,8,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217037 : Forces 13 101 12 [1,4,0,6,11,0,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step310006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310007⟩, True.intro⟩, True.intro⟩, step310008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310010 : Forces 13 101 13 [1,4,0,6,0,11,3,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step310011 : Forces 13 101 13 [1,4,12,6,0,11,3,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step310012 : Forces 13 101 13 [1,4,0,6,12,11,3,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step310013 : Forces 13 101 13 [1,4,0,6,0,11,3,10,8,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217038 : Forces 13 101 12 [1,4,0,6,0,11,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step310010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310011⟩, True.intro⟩, step310012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217039 : Forces 13 101 12 [1,4,0,6,0,0,3,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step139738 : Forces 13 101 11 [1,4,0,6,0,0,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step217035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217036⟩, True.intro⟩, step217037⟩, step217038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217040 : Forces 13 101 12 [1,4,0,6,0,0,3,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217041 : Forces 13 101 12 [1,4,11,6,0,0,3,0,8,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step217042 : Forces 13 101 12 [1,4,0,6,11,0,3,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step310014 : Forces 13 101 13 [1,4,0,6,0,11,3,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310015 : Forces 13 101 13 [1,4,12,6,0,11,3,0,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step310016 : Forces 13 101 13 [1,4,0,6,12,11,3,0,8,10,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step310017 : Forces 13 101 13 [1,4,0,6,0,11,3,12,8,10,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step217043 : Forces 13 101 12 [1,4,0,6,0,11,3,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step310014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310015⟩, True.intro⟩, step310016⟩, True.intro⟩, True.intro⟩, step310017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217044 : Forces 13 101 12 [1,4,0,6,0,0,3,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step139739 : Forces 13 101 11 [1,4,0,6,0,0,3,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step217040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217041⟩, True.intro⟩, step217042⟩, step217043⟩, True.intro⟩, step217044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79337 : Forces 13 101 10 [1,4,0,6,0,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step139734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139735⟩, True.intro⟩, step139736⟩, step139737⟩, True.intro⟩, step139738⟩, True.intro⟩, step139739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37724 : Forces 13 101 9 [1,4,0,6,0,0,3,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79337
  decide +kernel

theorem step139740 : Forces 13 101 11 [1,4,0,6,0,0,3,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step139741 : Forces 13 101 11 [1,4,10,6,0,0,3,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step217045 : Forces 13 101 12 [1,4,0,6,10,0,3,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217046 : Forces 13 101 12 [1,4,11,6,10,0,3,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step310018 : Forces 13 101 13 [1,4,0,6,10,11,3,0,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step310019 : Forces 13 101 13 [1,4,12,6,10,11,3,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310020 : Forces 13 101 13 [1,4,0,6,10,11,3,12,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step310021 : Forces 13 101 13 [1,4,0,6,10,11,3,0,12,8,7,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step217047 : Forces 13 101 12 [1,4,0,6,10,11,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step310018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310020⟩, step310021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310022 : Forces 13 101 13 [1,4,0,6,10,0,3,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step310023 : Forces 13 101 13 [1,4,12,6,10,0,3,11,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310024 : Forces 13 101 13 [1,4,0,6,10,12,3,11,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310025 : Forces 13 101 13 [1,4,0,6,10,0,3,11,12,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step217048 : Forces 13 101 12 [1,4,0,6,10,0,3,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step310022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310023⟩, True.intro⟩, True.intro⟩, step310024⟩, True.intro⟩, True.intro⟩, step310025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310026 : Forces 13 101 13 [1,4,0,6,10,0,3,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310027 : Forces 13 101 13 [1,4,12,6,10,0,3,0,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310028 : Forces 13 101 13 [1,4,0,6,10,12,3,0,11,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310029 : Forces 13 101 13 [1,4,0,6,10,0,3,12,11,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217049 : Forces 13 101 12 [1,4,0,6,10,0,3,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step310026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310027⟩, True.intro⟩, True.intro⟩, step310028⟩, True.intro⟩, step310029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139742 : Forces 13 101 11 [1,4,0,6,10,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step217045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217046⟩, True.intro⟩, True.intro⟩, step217047⟩, True.intro⟩, step217048⟩, step217049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217050 : Forces 13 101 12 [1,4,0,6,0,10,3,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step217051 : Forces 13 101 12 [1,4,11,6,0,10,3,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step217052 : Forces 13 101 12 [1,4,0,6,11,10,3,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step310030 : Forces 13 101 13 [1,4,0,6,0,10,3,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step310031 : Forces 13 101 13 [1,4,12,6,0,10,3,11,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step447303 : Forces 13 101 17 [1,4,0,6,12,10,3,11,0,8,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447304 : Forces 13 101 17 [1,4,16,6,12,10,3,11,0,8,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step447305 : Forces 13 101 17 [1,4,0,6,12,10,3,11,16,8,7,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step439581 : Forces 13 101 16 [1,4,0,6,12,10,3,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step447303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420832 : Forces 13 101 15 [1,4,0,6,12,10,3,11,0,8,7,2] [] Required := by
  refine advance 9 11 ?_ step439581
  decide +kernel

theorem step381671 : Forces 13 101 14 [1,4,0,6,12,10,3,11,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step420832
  decide +kernel

theorem step310032 : Forces 13 101 13 [1,4,0,6,12,10,3,11,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step381671
  decide +kernel

theorem step447306 : Forces 13 101 17 [1,4,0,6,0,10,3,11,12,8,7,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step447307 : Forces 13 101 17 [1,4,16,6,0,10,3,11,12,8,7,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step447308 : Forces 13 101 17 [1,4,0,6,16,10,3,11,12,8,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step439582 : Forces 13 101 16 [1,4,0,6,0,10,3,11,12,8,7,2] [] Required := by
  refine splitGap ?_ step447306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447307⟩, True.intro⟩, step447308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420833 : Forces 13 101 15 [1,4,0,6,0,10,3,11,12,8,7,2] [] Required := by
  refine advance 9 11 ?_ step439582
  decide +kernel

theorem step381672 : Forces 13 101 14 [1,4,0,6,0,10,3,11,12,8,7,2] [] Required := by
  refine advance 6 8 ?_ step420833
  decide +kernel

theorem step310033 : Forces 13 101 13 [1,4,0,6,0,10,3,11,12,8,7,2] [] Required := by
  refine advance 5 7 ?_ step381672
  decide +kernel

theorem step217053 : Forces 13 101 12 [1,4,0,6,0,10,3,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step310030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310031⟩, True.intro⟩, step310032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310034 : Forces 13 101 13 [1,4,0,6,0,10,3,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310035 : Forces 13 101 13 [1,4,12,6,0,10,3,0,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310036 : Forces 13 101 13 [1,4,0,6,12,10,3,0,11,8,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step310037 : Forces 13 101 13 [1,4,0,6,0,10,3,12,11,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217054 : Forces 13 101 12 [1,4,0,6,0,10,3,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step310034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310035⟩, True.intro⟩, step310036⟩, True.intro⟩, True.intro⟩, step310037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139743 : Forces 13 101 11 [1,4,0,6,0,10,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step217050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217051⟩, True.intro⟩, step217052⟩, True.intro⟩, True.intro⟩, step217053⟩, step217054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217055 : Forces 13 101 12 [1,4,0,6,0,0,3,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step217056 : Forces 13 101 12 [1,4,11,6,0,0,3,10,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step217057 : Forces 13 101 12 [1,4,0,6,11,0,3,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step310038 : Forces 13 101 13 [1,4,0,6,0,11,3,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step310039 : Forces 13 101 13 [1,4,12,6,0,11,3,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step447309 : Forces 13 101 17 [1,4,0,6,12,11,3,10,0,8,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447310 : Forces 13 101 17 [1,4,16,6,12,11,3,10,0,8,7,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step447311 : Forces 13 101 17 [1,4,0,6,12,11,3,10,16,8,7,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step439583 : Forces 13 101 16 [1,4,0,6,12,11,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step447309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420834 : Forces 13 101 15 [1,4,0,6,12,11,3,10,0,8,7,2] [] Required := by
  refine advance 9 11 ?_ step439583
  decide +kernel

theorem step381673 : Forces 13 101 14 [1,4,0,6,12,11,3,10,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step420834
  decide +kernel

theorem step310040 : Forces 13 101 13 [1,4,0,6,12,11,3,10,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step381673
  decide +kernel

theorem step310041 : Forces 13 101 13 [1,4,0,6,0,11,3,10,12,8,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step217058 : Forces 13 101 12 [1,4,0,6,0,11,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step310038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310039⟩, True.intro⟩, step310040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217059 : Forces 13 101 12 [1,4,0,6,0,0,3,10,11,8,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step139744 : Forces 13 101 11 [1,4,0,6,0,0,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step217055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217056⟩, True.intro⟩, step217057⟩, step217058⟩, True.intro⟩, True.intro⟩, step217059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217060 : Forces 13 101 12 [1,4,0,6,0,0,3,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217061 : Forces 13 101 12 [1,4,11,6,0,0,3,0,10,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step217062 : Forces 13 101 12 [1,4,0,6,11,0,3,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step310042 : Forces 13 101 13 [1,4,0,6,0,11,3,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310043 : Forces 13 101 13 [1,4,12,6,0,11,3,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310044 : Forces 13 101 13 [1,4,0,6,12,11,3,0,10,8,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step310045 : Forces 13 101 13 [1,4,0,6,0,11,3,12,10,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217063 : Forces 13 101 12 [1,4,0,6,0,11,3,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step310042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310043⟩, True.intro⟩, step310044⟩, True.intro⟩, True.intro⟩, step310045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217064 : Forces 13 101 12 [1,4,0,6,0,0,3,11,10,8,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step139745 : Forces 13 101 11 [1,4,0,6,0,0,3,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step217060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217061⟩, True.intro⟩, step217062⟩, step217063⟩, True.intro⟩, step217064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79338 : Forces 13 101 10 [1,4,0,6,0,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step139740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139741⟩, True.intro⟩, step139742⟩, step139743⟩, True.intro⟩, step139744⟩, step139745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37725 : Forces 13 101 9 [1,4,0,6,0,0,3,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step79338
  decide +kernel

theorem step16922 : Forces 13 101 8 [1,4,0,0,6,0,3,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step37726 : Forces 13 101 9 [1,4,7,0,6,0,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step37727 : Forces 13 101 9 [1,4,7,8,6,0,3,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step37728 : Forces 13 101 9 [1,4,7,0,6,8,3,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step37729 : Forces 13 101 9 [1,4,7,0,6,0,3,8,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step79339 : Forces 13 101 10 [1,4,7,0,6,0,3,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step79340 : Forces 13 101 10 [1,4,7,9,6,0,3,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step79341 : Forces 13 101 10 [1,4,7,0,6,9,3,0,8,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step79342 : Forces 13 101 10 [1,4,7,0,6,0,3,9,8,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step139746 : Forces 13 101 11 [1,4,7,0,6,0,3,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step139747 : Forces 13 101 11 [1,4,7,10,6,0,3,0,8,9,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step139748 : Forces 13 101 11 [1,4,7,0,6,10,3,0,8,9,0,2] [] Required := by
  refine priced 10006 [(455,p 0x19316a18b495290712830841478e41862083102),(2272,p 0x62d644841c2108),(1364,p 0x18b5884202108)] ?_
  decide +kernel

theorem step139749 : Forces 13 101 11 [1,4,7,0,6,0,3,10,8,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a862d244731458a41842082102),(1,p 0xc98b5111cc5162906)] ?_
  decide +kernel

theorem step139750 : Forces 13 101 11 [1,4,7,0,6,0,3,0,8,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step79343 : Forces 13 101 10 [1,4,7,0,6,0,3,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step139746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139747⟩, True.intro⟩, step139748⟩, True.intro⟩, step139749⟩, True.intro⟩, True.intro⟩, step139750⟩, True.intro⟩
  decide +kernel

theorem step79344 : Forces 13 101 10 [1,4,7,0,6,0,3,0,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step37730 : Forces 13 101 9 [1,4,7,0,6,0,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step79339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79340⟩, True.intro⟩, step79341⟩, True.intro⟩, step79342⟩, True.intro⟩, step79343⟩, step79344⟩, True.intro⟩
  decide +kernel

theorem step79345 : Forces 13 101 10 [1,4,7,0,6,0,3,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step79346 : Forces 13 101 10 [1,4,7,9,6,0,3,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step79347 : Forces 13 101 10 [1,4,7,0,6,9,3,0,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step79348 : Forces 13 101 10 [1,4,7,0,6,0,3,9,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step139751 : Forces 13 101 11 [1,4,7,0,6,0,3,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step139752 : Forces 13 101 11 [1,4,7,10,6,0,3,0,9,8,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step139753 : Forces 13 101 11 [1,4,7,0,6,10,3,0,9,8,0,2] [] Required := by
  refine priced 10006 [(455,p 0x19316a18b495290712830841478e41862083102),(2272,p 0x62d644841c2108),(1364,p 0x18b5884202108)] ?_
  decide +kernel

theorem step139754 : Forces 13 101 11 [1,4,7,0,6,0,3,10,9,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a862d244731458a41842082102),(1,p 0xc98b5111cc5162906)] ?_
  decide +kernel

theorem step139755 : Forces 13 101 11 [1,4,7,0,6,0,3,0,9,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step79349 : Forces 13 101 10 [1,4,7,0,6,0,3,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step139751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139752⟩, True.intro⟩, step139753⟩, True.intro⟩, step139754⟩, True.intro⟩, True.intro⟩, step139755⟩, True.intro⟩
  decide +kernel

theorem step79350 : Forces 13 101 10 [1,4,7,0,6,0,3,0,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step37731 : Forces 13 101 9 [1,4,7,0,6,0,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step79345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79346⟩, True.intro⟩, step79347⟩, True.intro⟩, step79348⟩, step79349⟩, True.intro⟩, step79350⟩, True.intro⟩
  decide +kernel

theorem step79351 : Forces 13 101 10 [1,4,7,0,6,0,3,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step79352 : Forces 13 101 10 [1,4,7,9,6,0,3,0,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step79353 : Forces 13 101 10 [1,4,7,0,6,9,3,0,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step79354 : Forces 13 101 10 [1,4,7,0,6,0,3,9,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step381674 : Forces 13 101 14 [1,4,7,0,6,0,3,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step381675 : Forces 13 101 14 [1,4,7,13,6,0,3,0,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step420835 : Forces 13 101 15 [1,4,7,0,6,13,3,0,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step420836 : Forces 13 101 15 [1,4,7,14,6,13,3,0,9,0,8,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step439584 : Forces 13 101 16 [1,4,7,0,6,13,3,14,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439585 : Forces 13 101 16 [1,4,7,15,6,13,3,14,9,0,8,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step439586 : Forces 13 101 16 [1,4,7,0,6,13,3,14,9,15,8,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step420837 : Forces 13 101 15 [1,4,7,0,6,13,3,14,9,0,8,2] [] Required := by
  refine splitGap ?_ step439584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420838 : Forces 13 101 15 [1,4,7,0,6,13,3,0,9,14,8,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step381676 : Forces 13 101 14 [1,4,7,0,6,13,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step420835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420837⟩, True.intro⟩, step420838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420839 : Forces 13 101 15 [1,4,7,0,6,0,3,13,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step420840 : Forces 13 101 15 [1,4,7,14,6,0,3,13,9,0,8,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step439587 : Forces 13 101 16 [1,4,7,0,6,14,3,13,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439588 : Forces 13 101 16 [1,4,7,15,6,14,3,13,9,0,8,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step439589 : Forces 13 101 16 [1,4,7,0,6,14,3,13,9,15,8,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step420841 : Forces 13 101 15 [1,4,7,0,6,14,3,13,9,0,8,2] [] Required := by
  refine splitGap ?_ step439587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420842 : Forces 13 101 15 [1,4,7,0,6,0,3,13,9,14,8,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step381677 : Forces 13 101 14 [1,4,7,0,6,0,3,13,9,0,8,2] [] Required := by
  refine splitGap ?_ step420839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420840⟩, True.intro⟩, step420841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420843 : Forces 13 101 15 [1,4,7,0,6,0,3,0,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step420844 : Forces 13 101 15 [1,4,7,14,6,0,3,0,9,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step420845 : Forces 13 101 15 [1,4,7,0,6,14,3,0,9,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step420846 : Forces 13 101 15 [1,4,7,0,6,0,3,14,9,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step381678 : Forces 13 101 14 [1,4,7,0,6,0,3,0,9,13,8,2] [] Required := by
  refine splitGap ?_ step420843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420844⟩, True.intro⟩, step420845⟩, True.intro⟩, step420846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310046 : Forces 13 101 13 [1,4,7,0,6,0,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step381674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381675⟩, True.intro⟩, step381676⟩, True.intro⟩, step381677⟩, True.intro⟩, step381678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217065 : Forces 13 101 12 [1,4,7,0,6,0,3,0,9,0,8,2] [] Required := by
  refine advance 0 3 ?_ step310046
  decide +kernel

theorem step139756 : Forces 13 101 11 [1,4,7,0,6,0,3,0,9,0,8,2] [] Required := by
  refine advance 1 3 ?_ step217065
  decide +kernel

theorem step79355 : Forces 13 101 10 [1,4,7,0,6,0,3,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139756
  decide +kernel

theorem step381679 : Forces 13 101 14 [1,4,7,0,6,0,3,0,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step381680 : Forces 13 101 14 [1,4,7,13,6,0,3,0,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step381681 : Forces 13 101 14 [1,4,7,0,6,13,3,0,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step420847 : Forces 13 101 15 [1,4,7,0,6,0,3,13,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step420848 : Forces 13 101 15 [1,4,7,14,6,0,3,13,0,9,8,2] [] Required := by
  refine priced 10 [(1,p 0x324a50252722398a),(1,p 0x2a4a50252722398a)] ?_
  decide +kernel

theorem step420849 : Forces 13 101 15 [1,4,7,0,6,14,3,13,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step439590 : Forces 13 101 16 [1,4,7,0,6,0,3,13,14,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step439591 : Forces 13 101 16 [1,4,7,15,6,0,3,13,14,9,8,2] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step439592 : Forces 13 101 16 [1,4,7,0,6,15,3,13,14,9,8,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step420850 : Forces 13 101 15 [1,4,7,0,6,0,3,13,14,9,8,2] [] Required := by
  refine splitGap ?_ step439590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439591⟩, True.intro⟩, step439592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381682 : Forces 13 101 14 [1,4,7,0,6,0,3,13,0,9,8,2] [] Required := by
  refine splitGap ?_ step420847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420848⟩, True.intro⟩, step420849⟩, True.intro⟩, True.intro⟩, step420850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420851 : Forces 13 101 15 [1,4,7,0,6,0,3,0,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step420852 : Forces 13 101 15 [1,4,7,14,6,0,3,0,13,9,8,2] [] Required := by
  refine collision 0 5 8 12 32 ?_
  decide +kernel

theorem step420853 : Forces 13 101 15 [1,4,7,0,6,14,3,0,13,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step420854 : Forces 13 101 15 [1,4,7,0,6,0,3,14,13,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step381683 : Forces 13 101 14 [1,4,7,0,6,0,3,0,13,9,8,2] [] Required := by
  refine splitGap ?_ step420851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420852⟩, True.intro⟩, step420853⟩, True.intro⟩, step420854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310047 : Forces 13 101 13 [1,4,7,0,6,0,3,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step381679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381680⟩, True.intro⟩, step381681⟩, True.intro⟩, step381682⟩, step381683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217066 : Forces 13 101 12 [1,4,7,0,6,0,3,0,0,9,8,2] [] Required := by
  refine advance 0 3 ?_ step310047
  decide +kernel

theorem step139757 : Forces 13 101 11 [1,4,7,0,6,0,3,0,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step217066
  decide +kernel

theorem step79356 : Forces 13 101 10 [1,4,7,0,6,0,3,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step139757
  decide +kernel

theorem step37732 : Forces 13 101 9 [1,4,7,0,6,0,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step79351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79352⟩, True.intro⟩, step79353⟩, True.intro⟩, step79354⟩, step79355⟩, step79356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16923 : Forces 13 101 8 [1,4,7,0,6,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step37726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37727⟩, True.intro⟩, step37728⟩, True.intro⟩, step37729⟩, step37730⟩, step37731⟩, step37732⟩, True.intro⟩
  decide +kernel

end Pure13L101
