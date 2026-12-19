import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24545 : Forces 13 101 9 [1,2,0,7,0,6,0,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step24546 : Forces 13 101 9 [1,2,8,7,0,6,0,0,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step106395 : Forces 13 101 11 [1,2,0,7,8,6,0,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step106396 : Forces 13 101 11 [1,2,10,7,8,6,0,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step172024 : Forces 13 101 12 [1,2,0,7,8,6,10,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step172025 : Forces 13 101 12 [1,2,11,7,8,6,10,0,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step172026 : Forces 13 101 12 [1,2,0,7,8,6,10,11,0,0,5,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step259900 : Forces 13 101 13 [1,2,0,7,8,6,10,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259901 : Forces 13 101 13 [1,2,12,7,8,6,10,0,11,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step351973 : Forces 13 101 14 [1,2,0,7,8,6,10,12,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351974 : Forces 13 101 14 [1,2,13,7,8,6,10,12,11,0,5,4] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step351975 : Forces 13 101 14 [1,2,0,7,8,6,10,12,11,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step259902 : Forces 13 101 13 [1,2,0,7,8,6,10,12,11,0,5,4] [] Required := by
  refine splitGap ?_ step351973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259903 : Forces 13 101 13 [1,2,0,7,8,6,10,0,11,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step172027 : Forces 13 101 12 [1,2,0,7,8,6,10,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step259900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259902⟩, True.intro⟩, step259903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172028 : Forces 13 101 12 [1,2,0,7,8,6,10,0,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106397 : Forces 13 101 11 [1,2,0,7,8,6,10,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step172024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172026⟩, step172027⟩, step172028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172029 : Forces 13 101 12 [1,2,0,7,8,6,0,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step172030 : Forces 13 101 12 [1,2,11,7,8,6,0,10,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step172031 : Forces 13 101 12 [1,2,0,7,8,6,11,10,0,0,5,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step172032 : Forces 13 101 12 [1,2,0,7,8,6,0,10,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step259904 : Forces 13 101 13 [1,2,0,7,8,6,0,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step259905 : Forces 13 101 13 [1,2,12,7,8,6,0,10,0,11,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step351976 : Forces 13 101 14 [1,2,0,7,8,6,12,10,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step351977 : Forces 13 101 14 [1,2,13,7,8,6,12,10,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step351978 : Forces 13 101 14 [1,2,0,7,8,6,12,10,13,11,5,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step259906 : Forces 13 101 13 [1,2,0,7,8,6,12,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step351976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351979 : Forces 13 101 14 [1,2,0,7,8,6,0,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step351980 : Forces 13 101 14 [1,2,13,7,8,6,0,10,12,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step351981 : Forces 13 101 14 [1,2,0,7,8,6,13,10,12,11,5,4] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step259907 : Forces 13 101 13 [1,2,0,7,8,6,0,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step351979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172033 : Forces 13 101 12 [1,2,0,7,8,6,0,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step259904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259906⟩, True.intro⟩, step259907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106398 : Forces 13 101 11 [1,2,0,7,8,6,0,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step172029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172031⟩, True.intro⟩, step172032⟩, step172033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172034 : Forces 13 101 12 [1,2,0,7,8,6,0,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step172035 : Forces 13 101 12 [1,2,11,7,8,6,0,0,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step259908 : Forces 13 101 13 [1,2,0,7,8,6,11,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259909 : Forces 13 101 13 [1,2,12,7,8,6,11,0,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step351982 : Forces 13 101 14 [1,2,0,7,8,6,11,12,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351983 : Forces 13 101 14 [1,2,13,7,8,6,11,12,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step351984 : Forces 13 101 14 [1,2,0,7,8,6,11,12,10,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step259910 : Forces 13 101 13 [1,2,0,7,8,6,11,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step351982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259911 : Forces 13 101 13 [1,2,0,7,8,6,11,0,10,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step172036 : Forces 13 101 12 [1,2,0,7,8,6,11,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step259908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259910⟩, True.intro⟩, step259911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172037 : Forces 13 101 12 [1,2,0,7,8,6,0,11,10,0,5,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step172038 : Forces 13 101 12 [1,2,0,7,8,6,0,0,10,11,5,4] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step106399 : Forces 13 101 11 [1,2,0,7,8,6,0,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step172034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172036⟩, step172037⟩, True.intro⟩, step172038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106400 : Forces 13 101 11 [1,2,0,7,8,6,0,0,0,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step54983 : Forces 13 101 10 [1,2,0,7,8,6,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106397⟩, step106398⟩, step106399⟩, step106400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24547 : Forces 13 101 9 [1,2,0,7,8,6,0,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54983
  decide +kernel

theorem step106401 : Forces 13 101 11 [1,2,0,7,0,6,8,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step106402 : Forces 13 101 11 [1,2,10,7,0,6,8,0,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step172039 : Forces 13 101 12 [1,2,0,7,10,6,8,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step172040 : Forces 13 101 12 [1,2,11,7,10,6,8,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step259912 : Forces 13 101 13 [1,2,0,7,10,6,8,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259913 : Forces 13 101 13 [1,2,12,7,10,6,8,11,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step259914 : Forces 13 101 13 [1,2,0,7,10,6,8,11,12,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step259915 : Forces 13 101 13 [1,2,0,7,10,6,8,11,0,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step172041 : Forces 13 101 12 [1,2,0,7,10,6,8,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step259912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259914⟩, step259915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259916 : Forces 13 101 13 [1,2,0,7,10,6,8,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259917 : Forces 13 101 13 [1,2,12,7,10,6,8,0,11,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step259918 : Forces 13 101 13 [1,2,0,7,10,6,8,12,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step259919 : Forces 13 101 13 [1,2,0,7,10,6,8,0,11,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step172042 : Forces 13 101 12 [1,2,0,7,10,6,8,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step259916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259918⟩, True.intro⟩, step259919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172043 : Forces 13 101 12 [1,2,0,7,10,6,8,0,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106403 : Forces 13 101 11 [1,2,0,7,10,6,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step172039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172041⟩, step172042⟩, step172043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172044 : Forces 13 101 12 [1,2,0,7,0,6,8,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172045 : Forces 13 101 12 [1,2,11,7,0,6,8,10,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step172046 : Forces 13 101 12 [1,2,0,7,11,6,8,10,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259920 : Forces 13 101 13 [1,2,0,7,0,6,8,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259921 : Forces 13 101 13 [1,2,12,7,0,6,8,10,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step259922 : Forces 13 101 13 [1,2,0,7,12,6,8,10,11,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259923 : Forces 13 101 13 [1,2,0,7,0,6,8,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step172047 : Forces 13 101 12 [1,2,0,7,0,6,8,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step259920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259921⟩, True.intro⟩, step259922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259924 : Forces 13 101 13 [1,2,0,7,0,6,8,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step259925 : Forces 13 101 13 [1,2,12,7,0,6,8,10,0,11,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step259926 : Forces 13 101 13 [1,2,0,7,12,6,8,10,0,11,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step351985 : Forces 13 101 14 [1,2,0,7,0,6,8,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step351986 : Forces 13 101 14 [1,2,13,7,0,6,8,10,12,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step351987 : Forces 13 101 14 [1,2,0,7,13,6,8,10,12,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step259927 : Forces 13 101 13 [1,2,0,7,0,6,8,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step351985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351986⟩, True.intro⟩, step351987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172048 : Forces 13 101 12 [1,2,0,7,0,6,8,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step259924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259925⟩, True.intro⟩, step259926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106404 : Forces 13 101 11 [1,2,0,7,0,6,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step172044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172045⟩, True.intro⟩, step172046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172047⟩, step172048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172049 : Forces 13 101 12 [1,2,0,7,0,6,8,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step172050 : Forces 13 101 12 [1,2,11,7,0,6,8,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step259928 : Forces 13 101 13 [1,2,0,7,11,6,8,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259929 : Forces 13 101 13 [1,2,12,7,11,6,8,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step351988 : Forces 13 101 14 [1,2,0,7,11,6,8,12,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351989 : Forces 13 101 14 [1,2,13,7,11,6,8,12,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step351990 : Forces 13 101 14 [1,2,0,7,11,6,8,12,10,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step259930 : Forces 13 101 13 [1,2,0,7,11,6,8,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step351988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259931 : Forces 13 101 13 [1,2,0,7,11,6,8,0,10,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step172051 : Forces 13 101 12 [1,2,0,7,11,6,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step259928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259930⟩, True.intro⟩, step259931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259932 : Forces 13 101 13 [1,2,0,7,0,6,8,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259933 : Forces 13 101 13 [1,2,12,7,0,6,8,11,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step259934 : Forces 13 101 13 [1,2,0,7,12,6,8,11,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step259935 : Forces 13 101 13 [1,2,0,7,0,6,8,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step172052 : Forces 13 101 12 [1,2,0,7,0,6,8,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step259932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259933⟩, True.intro⟩, step259934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259936 : Forces 13 101 13 [1,2,0,7,0,6,8,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step259937 : Forces 13 101 13 [1,2,12,7,0,6,8,0,10,11,5,4] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step259938 : Forces 13 101 13 [1,2,0,7,12,6,8,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step259939 : Forces 13 101 13 [1,2,0,7,0,6,8,12,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step172053 : Forces 13 101 12 [1,2,0,7,0,6,8,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step259936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259937⟩, True.intro⟩, step259938⟩, True.intro⟩, True.intro⟩, step259939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106405 : Forces 13 101 11 [1,2,0,7,0,6,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step172049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172050⟩, True.intro⟩, step172051⟩, True.intro⟩, True.intro⟩, step172052⟩, True.intro⟩, step172053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172054 : Forces 13 101 12 [1,2,0,7,0,6,8,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step172055 : Forces 13 101 12 [1,2,11,7,0,6,8,0,0,10,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step259940 : Forces 13 101 13 [1,2,0,7,11,6,8,0,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step259941 : Forces 13 101 13 [1,2,12,7,11,6,8,0,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step351991 : Forces 13 101 14 [1,2,0,7,11,6,8,12,0,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step351992 : Forces 13 101 14 [1,2,13,7,11,6,8,12,0,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step351993 : Forces 13 101 14 [1,2,0,7,11,6,8,12,13,10,5,4] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step259942 : Forces 13 101 13 [1,2,0,7,11,6,8,12,0,10,5,4] [] Required := by
  refine splitGap ?_ step351991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351994 : Forces 13 101 14 [1,2,0,7,11,6,8,0,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step351995 : Forces 13 101 14 [1,2,13,7,11,6,8,0,12,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step351996 : Forces 13 101 14 [1,2,0,7,11,6,8,13,12,10,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step259943 : Forces 13 101 13 [1,2,0,7,11,6,8,0,12,10,5,4] [] Required := by
  refine splitGap ?_ step351994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172056 : Forces 13 101 12 [1,2,0,7,11,6,8,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step259940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259942⟩, step259943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172057 : Forces 13 101 12 [1,2,0,7,0,6,8,11,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step259944 : Forces 13 101 13 [1,2,0,7,0,6,8,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step259945 : Forces 13 101 13 [1,2,12,7,0,6,8,0,11,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step259946 : Forces 13 101 13 [1,2,0,7,12,6,8,0,11,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step259947 : Forces 13 101 13 [1,2,0,7,0,6,8,12,11,10,5,4] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step172058 : Forces 13 101 12 [1,2,0,7,0,6,8,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step259944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259945⟩, True.intro⟩, step259946⟩, True.intro⟩, True.intro⟩, step259947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106406 : Forces 13 101 11 [1,2,0,7,0,6,8,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step172054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172055⟩, True.intro⟩, step172056⟩, True.intro⟩, True.intro⟩, step172057⟩, step172058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54984 : Forces 13 101 10 [1,2,0,7,0,6,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106402⟩, True.intro⟩, step106403⟩, True.intro⟩, True.intro⟩, step106404⟩, step106405⟩, step106406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24548 : Forces 13 101 9 [1,2,0,7,0,6,8,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54984
  decide +kernel

theorem step106407 : Forces 13 101 11 [1,2,0,7,0,6,0,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106408 : Forces 13 101 11 [1,2,10,7,0,6,0,8,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step172059 : Forces 13 101 12 [1,2,0,7,10,6,0,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step172060 : Forces 13 101 12 [1,2,11,7,10,6,0,8,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step172061 : Forces 13 101 12 [1,2,0,7,10,6,11,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step259948 : Forces 13 101 13 [1,2,0,7,10,6,0,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259949 : Forces 13 101 13 [1,2,12,7,10,6,0,8,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step351997 : Forces 13 101 14 [1,2,0,7,10,6,12,8,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351998 : Forces 13 101 14 [1,2,13,7,10,6,12,8,11,0,5,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step351999 : Forces 13 101 14 [1,2,0,7,10,6,12,8,11,13,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step259950 : Forces 13 101 13 [1,2,0,7,10,6,12,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step351997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259951 : Forces 13 101 13 [1,2,0,7,10,6,0,8,11,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step172062 : Forces 13 101 12 [1,2,0,7,10,6,0,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step259948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259950⟩, True.intro⟩, True.intro⟩, step259951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172063 : Forces 13 101 12 [1,2,0,7,10,6,0,8,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106409 : Forces 13 101 11 [1,2,0,7,10,6,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step172059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172061⟩, True.intro⟩, step172062⟩, step172063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172064 : Forces 13 101 12 [1,2,0,7,0,6,10,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step172065 : Forces 13 101 12 [1,2,11,7,0,6,10,8,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step172066 : Forces 13 101 12 [1,2,0,7,11,6,10,8,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259952 : Forces 13 101 13 [1,2,0,7,0,6,10,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259953 : Forces 13 101 13 [1,2,12,7,0,6,10,8,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step259954 : Forces 13 101 13 [1,2,0,7,12,6,10,8,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step352000 : Forces 13 101 14 [1,2,0,7,0,6,10,8,11,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step352001 : Forces 13 101 14 [1,2,13,7,0,6,10,8,11,12,5,4] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step352002 : Forces 13 101 14 [1,2,0,7,13,6,10,8,11,12,5,4] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step259955 : Forces 13 101 13 [1,2,0,7,0,6,10,8,11,12,5,4] [] Required := by
  refine splitGap ?_ step352000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352001⟩, True.intro⟩, step352002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172067 : Forces 13 101 12 [1,2,0,7,0,6,10,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step259952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259953⟩, True.intro⟩, step259954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172068 : Forces 13 101 12 [1,2,0,7,0,6,10,8,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106410 : Forces 13 101 11 [1,2,0,7,0,6,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step172064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172065⟩, True.intro⟩, step172066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172067⟩, step172068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172069 : Forces 13 101 12 [1,2,0,7,0,6,0,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172070 : Forces 13 101 12 [1,2,11,7,0,6,0,8,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step172071 : Forces 13 101 12 [1,2,0,7,11,6,0,8,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step259956 : Forces 13 101 13 [1,2,0,7,0,6,11,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259957 : Forces 13 101 13 [1,2,12,7,0,6,11,8,10,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step259958 : Forces 13 101 13 [1,2,0,7,12,6,11,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259959 : Forces 13 101 13 [1,2,0,7,0,6,11,8,10,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172072 : Forces 13 101 12 [1,2,0,7,0,6,11,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step259956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259957⟩, True.intro⟩, step259958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259960 : Forces 13 101 13 [1,2,0,7,0,6,0,8,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step259961 : Forces 13 101 13 [1,2,12,7,0,6,0,8,10,11,5,4] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step259962 : Forces 13 101 13 [1,2,0,7,12,6,0,8,10,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259963 : Forces 13 101 13 [1,2,0,7,0,6,12,8,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step172073 : Forces 13 101 12 [1,2,0,7,0,6,0,8,10,11,5,4] [] Required := by
  refine splitGap ?_ step259960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259961⟩, True.intro⟩, step259962⟩, True.intro⟩, step259963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106411 : Forces 13 101 11 [1,2,0,7,0,6,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step172069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172070⟩, True.intro⟩, step172071⟩, True.intro⟩, step172072⟩, True.intro⟩, True.intro⟩, step172073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172074 : Forces 13 101 12 [1,2,0,7,0,6,0,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172075 : Forces 13 101 12 [1,2,11,7,0,6,0,8,0,10,5,4] [] Required := by
  refine priced 10000 [(769,p 0xc9694111ce61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step259964 : Forces 13 101 13 [1,2,0,7,11,6,0,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step259965 : Forces 13 101 13 [1,2,12,7,11,6,0,8,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step259966 : Forces 13 101 13 [1,2,0,7,11,6,12,8,0,10,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step352003 : Forces 13 101 14 [1,2,0,7,11,6,0,8,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step352004 : Forces 13 101 14 [1,2,13,7,11,6,0,8,12,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step352005 : Forces 13 101 14 [1,2,0,7,11,6,13,8,12,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step259967 : Forces 13 101 13 [1,2,0,7,11,6,0,8,12,10,5,4] [] Required := by
  refine splitGap ?_ step352003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172076 : Forces 13 101 12 [1,2,0,7,11,6,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step259964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259966⟩, True.intro⟩, step259967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172077 : Forces 13 101 12 [1,2,0,7,0,6,11,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step172078 : Forces 13 101 12 [1,2,0,7,0,6,0,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106412 : Forces 13 101 11 [1,2,0,7,0,6,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step172074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172075⟩, True.intro⟩, step172076⟩, True.intro⟩, step172077⟩, True.intro⟩, step172078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54985 : Forces 13 101 10 [1,2,0,7,0,6,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step106407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106408⟩, True.intro⟩, step106409⟩, True.intro⟩, step106410⟩, True.intro⟩, step106411⟩, step106412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24549 : Forces 13 101 9 [1,2,0,7,0,6,0,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54985
  decide +kernel

theorem step106413 : Forces 13 101 11 [1,2,0,7,0,6,0,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106414 : Forces 13 101 11 [1,2,10,7,0,6,0,0,8,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step172079 : Forces 13 101 12 [1,2,0,7,10,6,0,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step172080 : Forces 13 101 12 [1,2,11,7,10,6,0,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step172081 : Forces 13 101 12 [1,2,0,7,10,6,11,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step259968 : Forces 13 101 13 [1,2,0,7,10,6,0,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259969 : Forces 13 101 13 [1,2,12,7,10,6,0,11,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step259970 : Forces 13 101 13 [1,2,0,7,10,6,12,11,8,0,5,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step259971 : Forces 13 101 13 [1,2,0,7,10,6,0,11,8,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step172082 : Forces 13 101 12 [1,2,0,7,10,6,0,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step259968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259970⟩, True.intro⟩, True.intro⟩, step259971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172083 : Forces 13 101 12 [1,2,0,7,10,6,0,0,8,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106415 : Forces 13 101 11 [1,2,0,7,10,6,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172081⟩, step172082⟩, True.intro⟩, step172083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172084 : Forces 13 101 12 [1,2,0,7,0,6,10,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step172085 : Forces 13 101 12 [1,2,11,7,0,6,10,0,8,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step259972 : Forces 13 101 13 [1,2,0,7,11,6,10,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259973 : Forces 13 101 13 [1,2,12,7,11,6,10,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step352006 : Forces 13 101 14 [1,2,0,7,11,6,10,12,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352007 : Forces 13 101 14 [1,2,13,7,11,6,10,12,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step352008 : Forces 13 101 14 [1,2,0,7,11,6,10,12,8,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step259974 : Forces 13 101 13 [1,2,0,7,11,6,10,12,8,0,5,4] [] Required := by
  refine splitGap ?_ step352006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259975 : Forces 13 101 13 [1,2,0,7,11,6,10,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step172086 : Forces 13 101 12 [1,2,0,7,11,6,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step259972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259974⟩, True.intro⟩, step259975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259976 : Forces 13 101 13 [1,2,0,7,0,6,10,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259977 : Forces 13 101 13 [1,2,12,7,0,6,10,11,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step259978 : Forces 13 101 13 [1,2,0,7,12,6,10,11,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step259979 : Forces 13 101 13 [1,2,0,7,0,6,10,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step172087 : Forces 13 101 12 [1,2,0,7,0,6,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step259976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259977⟩, True.intro⟩, step259978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172088 : Forces 13 101 12 [1,2,0,7,0,6,10,0,8,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106416 : Forces 13 101 11 [1,2,0,7,0,6,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172085⟩, True.intro⟩, step172086⟩, True.intro⟩, True.intro⟩, step172087⟩, True.intro⟩, step172088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172089 : Forces 13 101 12 [1,2,0,7,0,6,0,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172090 : Forces 13 101 12 [1,2,11,7,0,6,0,10,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step172091 : Forces 13 101 12 [1,2,0,7,11,6,0,10,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step259980 : Forces 13 101 13 [1,2,0,7,0,6,11,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259981 : Forces 13 101 13 [1,2,12,7,0,6,11,10,8,0,5,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step259982 : Forces 13 101 13 [1,2,0,7,12,6,11,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259983 : Forces 13 101 13 [1,2,0,7,0,6,11,10,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step172092 : Forces 13 101 12 [1,2,0,7,0,6,11,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step259980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259981⟩, True.intro⟩, step259982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259984 : Forces 13 101 13 [1,2,0,7,0,6,0,10,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step259985 : Forces 13 101 13 [1,2,12,7,0,6,0,10,8,11,5,4] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step259986 : Forces 13 101 13 [1,2,0,7,12,6,0,10,8,11,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step259987 : Forces 13 101 13 [1,2,0,7,0,6,12,10,8,11,5,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step172093 : Forces 13 101 12 [1,2,0,7,0,6,0,10,8,11,5,4] [] Required := by
  refine splitGap ?_ step259984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259985⟩, True.intro⟩, step259986⟩, True.intro⟩, step259987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106417 : Forces 13 101 11 [1,2,0,7,0,6,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step172089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172090⟩, True.intro⟩, step172091⟩, True.intro⟩, step172092⟩, True.intro⟩, True.intro⟩, step172093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172094 : Forces 13 101 12 [1,2,0,7,0,6,0,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172095 : Forces 13 101 12 [1,2,11,7,0,6,0,0,8,10,5,4] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step172096 : Forces 13 101 12 [1,2,0,7,11,6,0,0,8,10,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step259988 : Forces 13 101 13 [1,2,0,7,0,6,11,0,8,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step259989 : Forces 13 101 13 [1,2,12,7,0,6,11,0,8,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step259990 : Forces 13 101 13 [1,2,0,7,12,6,11,0,8,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step259991 : Forces 13 101 13 [1,2,0,7,0,6,11,12,8,10,5,4] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step172097 : Forces 13 101 12 [1,2,0,7,0,6,11,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step259988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259989⟩, True.intro⟩, step259990⟩, True.intro⟩, True.intro⟩, step259991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172098 : Forces 13 101 12 [1,2,0,7,0,6,0,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106418 : Forces 13 101 11 [1,2,0,7,0,6,0,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step172094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172095⟩, True.intro⟩, step172096⟩, True.intro⟩, step172097⟩, step172098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54986 : Forces 13 101 10 [1,2,0,7,0,6,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step106413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106414⟩, True.intro⟩, step106415⟩, True.intro⟩, step106416⟩, step106417⟩, True.intro⟩, step106418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24550 : Forces 13 101 9 [1,2,0,7,0,6,0,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54986
  decide +kernel

theorem step106419 : Forces 13 101 11 [1,2,0,7,0,6,0,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106420 : Forces 13 101 11 [1,2,10,7,0,6,0,0,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step106421 : Forces 13 101 11 [1,2,0,7,10,6,0,0,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step172099 : Forces 13 101 12 [1,2,0,7,0,6,10,0,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step172100 : Forces 13 101 12 [1,2,11,7,0,6,10,0,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step172101 : Forces 13 101 12 [1,2,0,7,11,6,10,0,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step259992 : Forces 13 101 13 [1,2,0,7,0,6,10,11,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step259993 : Forces 13 101 13 [1,2,12,7,0,6,10,11,0,8,5,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step405302 : Forces 13 101 15 [1,2,0,7,12,6,10,11,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405303 : Forces 13 101 15 [1,2,14,7,12,6,10,11,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405304 : Forces 13 101 15 [1,2,0,7,12,6,10,11,14,8,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step352009 : Forces 13 101 14 [1,2,0,7,12,6,10,11,0,8,5,4] [] Required := by
  refine splitGap ?_ step405302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259994 : Forces 13 101 13 [1,2,0,7,12,6,10,11,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step352009
  decide +kernel

theorem step405305 : Forces 13 101 15 [1,2,0,7,0,6,10,11,12,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405306 : Forces 13 101 15 [1,2,14,7,0,6,10,11,12,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405307 : Forces 13 101 15 [1,2,0,7,14,6,10,11,12,8,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step352010 : Forces 13 101 14 [1,2,0,7,0,6,10,11,12,8,5,4] [] Required := by
  refine splitGap ?_ step405305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405306⟩, True.intro⟩, step405307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259995 : Forces 13 101 13 [1,2,0,7,0,6,10,11,12,8,5,4] [] Required := by
  refine advance 9 11 ?_ step352010
  decide +kernel

theorem step172102 : Forces 13 101 12 [1,2,0,7,0,6,10,11,0,8,5,4] [] Required := by
  refine splitGap ?_ step259992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259993⟩, True.intro⟩, step259994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259996 : Forces 13 101 13 [1,2,0,7,0,6,10,0,11,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step259997 : Forces 13 101 13 [1,2,12,7,0,6,10,0,11,8,5,4] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step259998 : Forces 13 101 13 [1,2,0,7,12,6,10,0,11,8,5,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step259999 : Forces 13 101 13 [1,2,0,7,0,6,10,12,11,8,5,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step172103 : Forces 13 101 12 [1,2,0,7,0,6,10,0,11,8,5,4] [] Required := by
  refine splitGap ?_ step259996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259997⟩, True.intro⟩, step259998⟩, True.intro⟩, True.intro⟩, step259999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106422 : Forces 13 101 11 [1,2,0,7,0,6,10,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step172099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172100⟩, True.intro⟩, step172101⟩, True.intro⟩, True.intro⟩, step172102⟩, step172103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172104 : Forces 13 101 12 [1,2,0,7,0,6,0,10,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172105 : Forces 13 101 12 [1,2,11,7,0,6,0,10,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step172106 : Forces 13 101 12 [1,2,0,7,11,6,0,10,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step172107 : Forces 13 101 12 [1,2,0,7,0,6,11,10,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step260000 : Forces 13 101 13 [1,2,0,7,0,6,0,10,11,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step260001 : Forces 13 101 13 [1,2,12,7,0,6,0,10,11,8,5,4] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step260002 : Forces 13 101 13 [1,2,0,7,12,6,0,10,11,8,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step260003 : Forces 13 101 13 [1,2,0,7,0,6,12,10,11,8,5,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step172108 : Forces 13 101 12 [1,2,0,7,0,6,0,10,11,8,5,4] [] Required := by
  refine splitGap ?_ step260000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260001⟩, True.intro⟩, step260002⟩, True.intro⟩, step260003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106423 : Forces 13 101 11 [1,2,0,7,0,6,0,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step172104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172105⟩, True.intro⟩, step172106⟩, True.intro⟩, step172107⟩, True.intro⟩, step172108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172109 : Forces 13 101 12 [1,2,0,7,0,6,0,0,10,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172110 : Forces 13 101 12 [1,2,11,7,0,6,0,0,10,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step172111 : Forces 13 101 12 [1,2,0,7,11,6,0,0,10,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step172112 : Forces 13 101 12 [1,2,0,7,0,6,11,0,10,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step260004 : Forces 13 101 13 [1,2,0,7,0,6,0,11,10,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step260005 : Forces 13 101 13 [1,2,12,7,0,6,0,11,10,8,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step260006 : Forces 13 101 13 [1,2,0,7,12,6,0,11,10,8,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step260007 : Forces 13 101 13 [1,2,0,7,0,6,12,11,10,8,5,4] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step172113 : Forces 13 101 12 [1,2,0,7,0,6,0,11,10,8,5,4] [] Required := by
  refine splitGap ?_ step260004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260005⟩, True.intro⟩, step260006⟩, True.intro⟩, step260007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106424 : Forces 13 101 11 [1,2,0,7,0,6,0,0,10,8,5,4] [] Required := by
  refine splitGap ?_ step172109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172110⟩, True.intro⟩, step172111⟩, True.intro⟩, step172112⟩, step172113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54987 : Forces 13 101 10 [1,2,0,7,0,6,0,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step106419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106420⟩, True.intro⟩, step106421⟩, True.intro⟩, step106422⟩, step106423⟩, step106424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24551 : Forces 13 101 9 [1,2,0,7,0,6,0,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step54987
  decide +kernel

theorem step11055 : Forces 13 101 8 [1,2,0,7,0,6,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step24545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24546⟩, True.intro⟩, step24547⟩, True.intro⟩, step24548⟩, step24549⟩, step24550⟩, step24551⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
