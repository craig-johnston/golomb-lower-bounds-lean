import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96955 : Forces 13 101 10 [3,1,0,0,0,6,8,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step96956 : Forces 13 101 10 [3,1,9,0,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step162264 : Forces 13 101 11 [3,1,0,9,0,6,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step162265 : Forces 13 101 11 [3,1,10,9,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step247882 : Forces 13 101 12 [3,1,0,9,10,6,8,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247883 : Forces 13 101 12 [3,1,11,9,10,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step247884 : Forces 13 101 12 [3,1,0,9,10,6,8,11,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step344531 : Forces 13 101 13 [3,1,0,9,10,6,8,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344532 : Forces 13 101 13 [3,1,12,9,10,6,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step401791 : Forces 13 101 14 [3,1,0,9,10,6,8,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401792 : Forces 13 101 14 [3,1,13,9,10,6,8,12,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step401793 : Forces 13 101 14 [3,1,0,9,10,6,8,12,11,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344533 : Forces 13 101 13 [3,1,0,9,10,6,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step401791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344534 : Forces 13 101 13 [3,1,0,9,10,6,8,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step247885 : Forces 13 101 12 [3,1,0,9,10,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step344531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344533⟩, True.intro⟩, step344534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247886 : Forces 13 101 12 [3,1,0,9,10,6,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162266 : Forces 13 101 11 [3,1,0,9,10,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247884⟩, step247885⟩, step247886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247887 : Forces 13 101 12 [3,1,0,9,0,6,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step247888 : Forces 13 101 12 [3,1,11,9,0,6,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step344535 : Forces 13 101 13 [3,1,0,9,11,6,8,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344536 : Forces 13 101 13 [3,1,12,9,11,6,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step401794 : Forces 13 101 14 [3,1,0,9,11,6,8,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401795 : Forces 13 101 14 [3,1,13,9,11,6,8,10,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step401796 : Forces 13 101 14 [3,1,0,9,11,6,8,10,12,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step344537 : Forces 13 101 13 [3,1,0,9,11,6,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step401794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344538 : Forces 13 101 13 [3,1,0,9,11,6,8,10,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step247889 : Forces 13 101 12 [3,1,0,9,11,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step344535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344537⟩, step344538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344539 : Forces 13 101 13 [3,1,0,9,0,6,8,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344540 : Forces 13 101 13 [3,1,12,9,0,6,8,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step344541 : Forces 13 101 13 [3,1,0,9,12,6,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step401797 : Forces 13 101 14 [3,1,0,9,0,6,8,10,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401798 : Forces 13 101 14 [3,1,13,9,0,6,8,10,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401799 : Forces 13 101 14 [3,1,0,9,13,6,8,10,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step344542 : Forces 13 101 13 [3,1,0,9,0,6,8,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step401797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401798⟩, True.intro⟩, step401799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247890 : Forces 13 101 12 [3,1,0,9,0,6,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step344539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344540⟩, True.intro⟩, step344541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247891 : Forces 13 101 12 [3,1,0,9,0,6,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162267 : Forces 13 101 11 [3,1,0,9,0,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247888⟩, True.intro⟩, step247889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247890⟩, step247891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247892 : Forces 13 101 12 [3,1,0,9,0,6,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step247893 : Forces 13 101 12 [3,1,11,9,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step344543 : Forces 13 101 13 [3,1,0,9,11,6,8,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344544 : Forces 13 101 13 [3,1,12,9,11,6,8,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step344545 : Forces 13 101 13 [3,1,0,9,11,6,8,12,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step344546 : Forces 13 101 13 [3,1,0,9,11,6,8,0,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step247894 : Forces 13 101 12 [3,1,0,9,11,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step344543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344545⟩, True.intro⟩, step344546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344547 : Forces 13 101 13 [3,1,0,9,0,6,8,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344548 : Forces 13 101 13 [3,1,12,9,0,6,8,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step344549 : Forces 13 101 13 [3,1,0,9,12,6,8,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step344550 : Forces 13 101 13 [3,1,0,9,0,6,8,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247895 : Forces 13 101 12 [3,1,0,9,0,6,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step344547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344548⟩, True.intro⟩, step344549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344551 : Forces 13 101 13 [3,1,0,9,0,6,8,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step344552 : Forces 13 101 13 [3,1,12,9,0,6,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344553 : Forces 13 101 13 [3,1,0,9,12,6,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step344554 : Forces 13 101 13 [3,1,0,9,0,6,8,12,10,11,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step247896 : Forces 13 101 12 [3,1,0,9,0,6,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step344551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344552⟩, True.intro⟩, step344553⟩, True.intro⟩, True.intro⟩, step344554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162268 : Forces 13 101 11 [3,1,0,9,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247893⟩, True.intro⟩, step247894⟩, True.intro⟩, True.intro⟩, step247895⟩, True.intro⟩, step247896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247897 : Forces 13 101 12 [3,1,0,9,0,6,8,0,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step247898 : Forces 13 101 12 [3,1,11,9,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step247899 : Forces 13 101 12 [3,1,0,9,11,6,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step344555 : Forces 13 101 13 [3,1,0,9,0,6,8,11,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step344556 : Forces 13 101 13 [3,1,12,9,0,6,8,11,0,10,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step401800 : Forces 13 101 14 [3,1,0,9,12,6,8,11,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401801 : Forces 13 101 14 [3,1,13,9,12,6,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step449092 : Forces 13 101 17 [3,1,0,9,12,6,8,11,13,10,5,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449093 : Forces 13 101 17 [3,1,16,9,12,6,8,11,13,10,5,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step444062 : Forces 13 101 16 [3,1,0,9,12,6,8,11,13,10,5,2] [] Required := by
  refine splitGap ?_ step449092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431175 : Forces 13 101 15 [3,1,0,9,12,6,8,11,13,10,5,2] [] Required := by
  refine advance 9 11 ?_ step444062
  decide +kernel

theorem step401802 : Forces 13 101 14 [3,1,0,9,12,6,8,11,13,10,5,2] [] Required := by
  refine advance 5 7 ?_ step431175
  decide +kernel

theorem step344557 : Forces 13 101 13 [3,1,0,9,12,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step401800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401803 : Forces 13 101 14 [3,1,0,9,0,6,8,11,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401804 : Forces 13 101 14 [3,1,13,9,0,6,8,11,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401805 : Forces 13 101 14 [3,1,0,9,13,6,8,11,12,10,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step344558 : Forces 13 101 13 [3,1,0,9,0,6,8,11,12,10,5,2] [] Required := by
  refine splitGap ?_ step401803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401804⟩, True.intro⟩, step401805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247900 : Forces 13 101 12 [3,1,0,9,0,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step344555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344556⟩, True.intro⟩, step344557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344559 : Forces 13 101 13 [3,1,0,9,0,6,8,0,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step344560 : Forces 13 101 13 [3,1,12,9,0,6,8,0,11,10,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step344561 : Forces 13 101 13 [3,1,0,9,12,6,8,0,11,10,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step344562 : Forces 13 101 13 [3,1,0,9,0,6,8,12,11,10,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step247901 : Forces 13 101 12 [3,1,0,9,0,6,8,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step344559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344560⟩, True.intro⟩, step344561⟩, True.intro⟩, True.intro⟩, step344562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162269 : Forces 13 101 11 [3,1,0,9,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step247897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247898⟩, True.intro⟩, step247899⟩, True.intro⟩, True.intro⟩, step247900⟩, step247901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96957 : Forces 13 101 10 [3,1,0,9,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162265⟩, True.intro⟩, step162266⟩, True.intro⟩, True.intro⟩, step162267⟩, step162268⟩, step162269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162270 : Forces 13 101 11 [3,1,0,0,9,6,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step162271 : Forces 13 101 11 [3,1,10,0,9,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step247902 : Forces 13 101 12 [3,1,0,10,9,6,8,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247903 : Forces 13 101 12 [3,1,11,10,9,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step247904 : Forces 13 101 12 [3,1,0,10,9,6,8,11,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step344563 : Forces 13 101 13 [3,1,0,10,9,6,8,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344564 : Forces 13 101 13 [3,1,12,10,9,6,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step344565 : Forces 13 101 13 [3,1,0,10,9,6,8,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step344566 : Forces 13 101 13 [3,1,0,10,9,6,8,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step247905 : Forces 13 101 12 [3,1,0,10,9,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step344563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344565⟩, True.intro⟩, step344566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344567 : Forces 13 101 13 [3,1,0,10,9,6,8,0,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step344568 : Forces 13 101 13 [3,1,12,10,9,6,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step401806 : Forces 13 101 14 [3,1,0,10,9,6,8,12,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401807 : Forces 13 101 14 [3,1,13,10,9,6,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step401808 : Forces 13 101 14 [3,1,0,10,9,6,8,12,13,11,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step344569 : Forces 13 101 13 [3,1,0,10,9,6,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step401806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344570 : Forces 13 101 13 [3,1,0,10,9,6,8,0,12,11,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step247906 : Forces 13 101 12 [3,1,0,10,9,6,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step344567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344569⟩, step344570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162272 : Forces 13 101 11 [3,1,0,10,9,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247904⟩, step247905⟩, step247906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247907 : Forces 13 101 12 [3,1,0,0,9,6,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step247908 : Forces 13 101 12 [3,1,11,0,9,6,8,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344571 : Forces 13 101 13 [3,1,0,11,9,6,8,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344572 : Forces 13 101 13 [3,1,12,11,9,6,8,10,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step401809 : Forces 13 101 14 [3,1,0,11,9,6,8,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401810 : Forces 13 101 14 [3,1,13,11,9,6,8,10,12,0,5,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step401811 : Forces 13 101 14 [3,1,0,11,9,6,8,10,12,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step344573 : Forces 13 101 13 [3,1,0,11,9,6,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step401809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401812 : Forces 13 101 14 [3,1,0,11,9,6,8,10,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401813 : Forces 13 101 14 [3,1,13,11,9,6,8,10,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401814 : Forces 13 101 14 [3,1,0,11,9,6,8,10,13,12,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step344574 : Forces 13 101 13 [3,1,0,11,9,6,8,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step401812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247909 : Forces 13 101 12 [3,1,0,11,9,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step344571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344573⟩, step344574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344575 : Forces 13 101 13 [3,1,0,0,9,6,8,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344576 : Forces 13 101 13 [3,1,12,0,9,6,8,10,11,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step344577 : Forces 13 101 13 [3,1,0,12,9,6,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step344578 : Forces 13 101 13 [3,1,0,0,9,6,8,10,11,12,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step247910 : Forces 13 101 12 [3,1,0,0,9,6,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step344575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344576⟩, step344577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247911 : Forces 13 101 12 [3,1,0,0,9,6,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162273 : Forces 13 101 11 [3,1,0,0,9,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247908⟩, step247909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247910⟩, step247911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247912 : Forces 13 101 12 [3,1,0,0,9,6,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step247913 : Forces 13 101 12 [3,1,11,0,9,6,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344579 : Forces 13 101 13 [3,1,0,11,9,6,8,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344580 : Forces 13 101 13 [3,1,12,11,9,6,8,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step344581 : Forces 13 101 13 [3,1,0,11,9,6,8,12,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step401815 : Forces 13 101 14 [3,1,0,11,9,6,8,0,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step401816 : Forces 13 101 14 [3,1,13,11,9,6,8,0,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401817 : Forces 13 101 14 [3,1,0,11,9,6,8,13,10,12,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step344582 : Forces 13 101 13 [3,1,0,11,9,6,8,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step401815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247914 : Forces 13 101 12 [3,1,0,11,9,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step344579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344581⟩, True.intro⟩, step344582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344583 : Forces 13 101 13 [3,1,0,0,9,6,8,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344584 : Forces 13 101 13 [3,1,12,0,9,6,8,11,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step344585 : Forces 13 101 13 [3,1,0,12,9,6,8,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step344586 : Forces 13 101 13 [3,1,0,0,9,6,8,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247915 : Forces 13 101 12 [3,1,0,0,9,6,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step344583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344584⟩, step344585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344587 : Forces 13 101 13 [3,1,0,0,9,6,8,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step344588 : Forces 13 101 13 [3,1,12,0,9,6,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344589 : Forces 13 101 13 [3,1,0,12,9,6,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step344590 : Forces 13 101 13 [3,1,0,0,9,6,8,12,10,11,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step247916 : Forces 13 101 12 [3,1,0,0,9,6,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step344587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344588⟩, step344589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162274 : Forces 13 101 11 [3,1,0,0,9,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247913⟩, step247914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247915⟩, True.intro⟩, step247916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162275 : Forces 13 101 11 [3,1,0,0,9,6,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step96958 : Forces 13 101 10 [3,1,0,0,9,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162271⟩, step162272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162273⟩, step162274⟩, step162275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162276 : Forces 13 101 11 [3,1,0,0,0,6,8,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step162277 : Forces 13 101 11 [3,1,10,0,0,6,8,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step247917 : Forces 13 101 12 [3,1,0,10,0,6,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step247918 : Forces 13 101 12 [3,1,11,10,0,6,8,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step247919 : Forces 13 101 12 [3,1,0,10,11,6,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step344591 : Forces 13 101 13 [3,1,0,10,0,6,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344592 : Forces 13 101 13 [3,1,12,10,0,6,8,9,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step344593 : Forces 13 101 13 [3,1,0,10,12,6,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344594 : Forces 13 101 13 [3,1,0,10,0,6,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247920 : Forces 13 101 12 [3,1,0,10,0,6,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step344591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344592⟩, True.intro⟩, step344593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344595 : Forces 13 101 13 [3,1,0,10,0,6,8,9,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step344596 : Forces 13 101 13 [3,1,12,10,0,6,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344597 : Forces 13 101 13 [3,1,0,10,12,6,8,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step344598 : Forces 13 101 13 [3,1,0,10,0,6,8,9,12,11,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step247921 : Forces 13 101 12 [3,1,0,10,0,6,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step344595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344596⟩, True.intro⟩, step344597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162278 : Forces 13 101 11 [3,1,0,10,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247918⟩, True.intro⟩, step247919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247920⟩, step247921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247922 : Forces 13 101 12 [3,1,0,0,10,6,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step247923 : Forces 13 101 12 [3,1,11,0,10,6,8,9,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32a92940949c68a41852082102),(4,p 0x194c94a02908),(4,p 0x154c94a02108)] ?_
  decide +kernel

theorem step344599 : Forces 13 101 13 [3,1,0,11,10,6,8,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344600 : Forces 13 101 13 [3,1,12,11,10,6,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step344601 : Forces 13 101 13 [3,1,0,11,10,6,8,9,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step344602 : Forces 13 101 13 [3,1,0,11,10,6,8,9,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247924 : Forces 13 101 12 [3,1,0,11,10,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step344599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344601⟩, step344602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344603 : Forces 13 101 13 [3,1,0,0,10,6,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344604 : Forces 13 101 13 [3,1,12,0,10,6,8,9,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step344605 : Forces 13 101 13 [3,1,0,12,10,6,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344606 : Forces 13 101 13 [3,1,0,0,10,6,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247925 : Forces 13 101 12 [3,1,0,0,10,6,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step344603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344604⟩, step344605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247926 : Forces 13 101 12 [3,1,0,0,10,6,8,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162279 : Forces 13 101 11 [3,1,0,0,10,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247923⟩, step247924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247925⟩, step247926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247927 : Forces 13 101 12 [3,1,0,0,0,6,8,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step247928 : Forces 13 101 12 [3,1,11,0,0,6,8,9,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step344607 : Forces 13 101 13 [3,1,0,11,0,6,8,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344608 : Forces 13 101 13 [3,1,12,11,0,6,8,9,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step344609 : Forces 13 101 13 [3,1,0,11,12,6,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step344610 : Forces 13 101 13 [3,1,0,11,0,6,8,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247929 : Forces 13 101 12 [3,1,0,11,0,6,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step344607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344608⟩, True.intro⟩, step344609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247930 : Forces 13 101 12 [3,1,0,0,11,6,8,9,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step247931 : Forces 13 101 12 [3,1,0,0,0,6,8,9,10,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0x44f24418820c2),(666,p 0x3cd24418820c2),(667,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step162280 : Forces 13 101 11 [3,1,0,0,0,6,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step247927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247928⟩, step247929⟩, step247930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162281 : Forces 13 101 11 [3,1,0,0,0,6,8,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step96959 : Forces 13 101 10 [3,1,0,0,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step162276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162277⟩, step162278⟩, step162279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162280⟩, step162281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162282 : Forces 13 101 11 [3,1,0,0,0,6,8,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step162283 : Forces 13 101 11 [3,1,10,0,0,6,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step247932 : Forces 13 101 12 [3,1,0,10,0,6,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step247933 : Forces 13 101 12 [3,1,11,10,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step344611 : Forces 13 101 13 [3,1,0,10,11,6,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344612 : Forces 13 101 13 [3,1,12,10,11,6,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step344613 : Forces 13 101 13 [3,1,0,10,11,6,8,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step344614 : Forces 13 101 13 [3,1,0,10,11,6,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step247934 : Forces 13 101 12 [3,1,0,10,11,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step344611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344613⟩, True.intro⟩, step344614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344615 : Forces 13 101 13 [3,1,0,10,0,6,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step444063 : Forces 13 101 16 [3,1,12,10,0,6,8,11,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step444064 : Forces 13 101 16 [3,1,12,10,15,6,8,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step444065 : Forces 13 101 16 [3,1,12,10,0,6,8,11,9,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431176 : Forces 13 101 15 [3,1,12,10,0,6,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step444063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401818 : Forces 13 101 14 [3,1,12,10,0,6,8,11,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step431176
  decide +kernel

theorem step344616 : Forces 13 101 13 [3,1,12,10,0,6,8,11,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401818
  decide +kernel

theorem step344617 : Forces 13 101 13 [3,1,0,10,12,6,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344618 : Forces 13 101 13 [3,1,0,10,0,6,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247935 : Forces 13 101 12 [3,1,0,10,0,6,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step344615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344616⟩, True.intro⟩, step344617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344619 : Forces 13 101 13 [3,1,0,10,0,6,8,0,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step344620 : Forces 13 101 13 [3,1,12,10,0,6,8,0,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344621 : Forces 13 101 13 [3,1,0,10,12,6,8,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step344622 : Forces 13 101 13 [3,1,0,10,0,6,8,12,9,11,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step247936 : Forces 13 101 12 [3,1,0,10,0,6,8,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step344619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344620⟩, True.intro⟩, step344621⟩, True.intro⟩, True.intro⟩, step344622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162284 : Forces 13 101 11 [3,1,0,10,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247933⟩, True.intro⟩, step247934⟩, True.intro⟩, True.intro⟩, step247935⟩, True.intro⟩, step247936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247937 : Forces 13 101 12 [3,1,0,0,10,6,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step247938 : Forces 13 101 12 [3,1,11,0,10,6,8,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step344623 : Forces 13 101 13 [3,1,0,11,10,6,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344624 : Forces 13 101 13 [3,1,12,11,10,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step344625 : Forces 13 101 13 [3,1,0,11,10,6,8,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step344626 : Forces 13 101 13 [3,1,0,11,10,6,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step247939 : Forces 13 101 12 [3,1,0,11,10,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step344623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344625⟩, True.intro⟩, step344626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344627 : Forces 13 101 13 [3,1,0,0,10,6,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344628 : Forces 13 101 13 [3,1,12,0,10,6,8,11,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step344629 : Forces 13 101 13 [3,1,0,12,10,6,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344630 : Forces 13 101 13 [3,1,0,0,10,6,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247940 : Forces 13 101 12 [3,1,0,0,10,6,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step344627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344628⟩, step344629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247941 : Forces 13 101 12 [3,1,0,0,10,6,8,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162285 : Forces 13 101 11 [3,1,0,0,10,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247938⟩, step247939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247940⟩, True.intro⟩, step247941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247942 : Forces 13 101 12 [3,1,0,0,0,6,8,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step247943 : Forces 13 101 12 [3,1,11,0,0,6,8,10,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step344631 : Forces 13 101 13 [3,1,0,11,0,6,8,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344632 : Forces 13 101 13 [3,1,12,11,0,6,8,10,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step344633 : Forces 13 101 13 [3,1,0,11,12,6,8,10,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step344634 : Forces 13 101 13 [3,1,0,11,0,6,8,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247944 : Forces 13 101 12 [3,1,0,11,0,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step344631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344632⟩, True.intro⟩, step344633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344635 : Forces 13 101 13 [3,1,0,0,11,6,8,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344636 : Forces 13 101 13 [3,1,12,0,11,6,8,10,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step401819 : Forces 13 101 14 [3,1,0,12,11,6,8,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401820 : Forces 13 101 14 [3,1,13,12,11,6,8,10,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step401821 : Forces 13 101 14 [3,1,0,12,11,6,8,10,9,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step344637 : Forces 13 101 13 [3,1,0,12,11,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step401819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344638 : Forces 13 101 13 [3,1,0,0,11,6,8,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247945 : Forces 13 101 12 [3,1,0,0,11,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step344635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344636⟩, step344637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247946 : Forces 13 101 12 [3,1,0,0,0,6,8,10,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162286 : Forces 13 101 11 [3,1,0,0,0,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step247942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247943⟩, step247944⟩, step247945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247947 : Forces 13 101 12 [3,1,0,0,0,6,8,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step247948 : Forces 13 101 12 [3,1,11,0,0,6,8,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step344639 : Forces 13 101 13 [3,1,0,11,0,6,8,0,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step344640 : Forces 13 101 13 [3,1,12,11,0,6,8,0,9,10,5,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step344641 : Forces 13 101 13 [3,1,0,11,12,6,8,0,9,10,5,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step344642 : Forces 13 101 13 [3,1,0,11,0,6,8,12,9,10,5,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step247949 : Forces 13 101 12 [3,1,0,11,0,6,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step344639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344640⟩, True.intro⟩, step344641⟩, True.intro⟩, True.intro⟩, step344642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247950 : Forces 13 101 12 [3,1,0,0,11,6,8,0,9,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step247951 : Forces 13 101 12 [3,1,0,0,0,6,8,11,9,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162287 : Forces 13 101 11 [3,1,0,0,0,6,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step247947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247948⟩, step247949⟩, step247950⟩, True.intro⟩, True.intro⟩, step247951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96960 : Forces 13 101 10 [3,1,0,0,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step162282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162283⟩, step162284⟩, step162285⟩, True.intro⟩, True.intro⟩, step162286⟩, True.intro⟩, step162287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96961 : Forces 13 101 10 [3,1,0,0,0,6,8,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step47211 : Forces 13 101 9 [3,1,0,0,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96956⟩, step96957⟩, step96958⟩, True.intro⟩, True.intro⟩, step96959⟩, step96960⟩, step96961⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
