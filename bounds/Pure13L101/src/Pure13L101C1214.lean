import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step138135 : Forces 13 101 11 [1,4,0,9,0,3,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215106 : Forces 13 101 12 [1,4,10,9,0,3,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step215107 : Forces 13 101 12 [1,4,10,9,11,3,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step215108 : Forces 13 101 12 [1,4,10,9,0,3,11,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step307899 : Forces 13 101 13 [1,4,10,9,0,3,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307900 : Forces 13 101 13 [1,4,10,9,12,3,0,7,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step307901 : Forces 13 101 13 [1,4,10,9,0,3,12,7,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step307902 : Forces 13 101 13 [1,4,10,9,0,3,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step215109 : Forces 13 101 12 [1,4,10,9,0,3,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step307899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307900⟩, True.intro⟩, step307901⟩, True.intro⟩, True.intro⟩, step307902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215110 : Forces 13 101 12 [1,4,10,9,0,3,0,7,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step138136 : Forces 13 101 11 [1,4,10,9,0,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step215106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215107⟩, True.intro⟩, step215108⟩, True.intro⟩, step215109⟩, step215110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215111 : Forces 13 101 12 [1,4,0,9,10,3,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step215112 : Forces 13 101 12 [1,4,11,9,10,3,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step307903 : Forces 13 101 13 [1,4,0,9,10,3,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step307904 : Forces 13 101 13 [1,4,12,9,10,3,11,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step307905 : Forces 13 101 13 [1,4,0,9,10,3,11,7,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step307906 : Forces 13 101 13 [1,4,0,9,10,3,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step215113 : Forces 13 101 12 [1,4,0,9,10,3,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step307903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307905⟩, step307906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307907 : Forces 13 101 13 [1,4,0,9,10,3,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307908 : Forces 13 101 13 [1,4,12,9,10,3,0,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step307909 : Forces 13 101 13 [1,4,0,9,10,3,12,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step307910 : Forces 13 101 13 [1,4,0,9,10,3,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step215114 : Forces 13 101 12 [1,4,0,9,10,3,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step307907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307909⟩, True.intro⟩, True.intro⟩, step307910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215115 : Forces 13 101 12 [1,4,0,9,10,3,0,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step138137 : Forces 13 101 11 [1,4,0,9,10,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step215111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215113⟩, True.intro⟩, step215114⟩, step215115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215116 : Forces 13 101 12 [1,4,0,9,0,3,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step215117 : Forces 13 101 12 [1,4,11,9,0,3,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step215118 : Forces 13 101 12 [1,4,0,9,11,3,10,7,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step307911 : Forces 13 101 13 [1,4,0,9,0,3,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307912 : Forces 13 101 13 [1,4,12,9,0,3,10,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step420054 : Forces 13 101 15 [1,4,0,9,12,3,10,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420055 : Forces 13 101 15 [1,4,14,9,12,3,10,7,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step420056 : Forces 13 101 15 [1,4,0,9,12,3,10,7,11,14,6,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step380324 : Forces 13 101 14 [1,4,0,9,12,3,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step420054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307913 : Forces 13 101 13 [1,4,0,9,12,3,10,7,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step380324
  decide +kernel

theorem step307914 : Forces 13 101 13 [1,4,0,9,0,3,10,7,11,12,6,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step215119 : Forces 13 101 12 [1,4,0,9,0,3,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step307911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307912⟩, True.intro⟩, step307913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215120 : Forces 13 101 12 [1,4,0,9,0,3,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step138138 : Forces 13 101 11 [1,4,0,9,0,3,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step215116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215117⟩, True.intro⟩, step215118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215119⟩, step215120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215121 : Forces 13 101 12 [1,4,0,9,0,3,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307915 : Forces 13 101 13 [1,4,11,9,0,3,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307916 : Forces 13 101 13 [1,4,11,9,12,3,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step307917 : Forces 13 101 13 [1,4,11,9,0,3,12,7,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step307918 : Forces 13 101 13 [1,4,11,9,0,3,0,7,10,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step215122 : Forces 13 101 12 [1,4,11,9,0,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step307915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307916⟩, True.intro⟩, step307917⟩, True.intro⟩, True.intro⟩, step307918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307919 : Forces 13 101 13 [1,4,0,9,11,3,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307920 : Forces 13 101 13 [1,4,12,9,11,3,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step380325 : Forces 13 101 14 [1,4,0,9,11,3,12,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step380326 : Forces 13 101 14 [1,4,13,9,11,3,12,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step380327 : Forces 13 101 14 [1,4,0,9,11,3,12,7,10,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step307921 : Forces 13 101 13 [1,4,0,9,11,3,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step380325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307922 : Forces 13 101 13 [1,4,0,9,11,3,0,7,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step215123 : Forces 13 101 12 [1,4,0,9,11,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step307919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307921⟩, True.intro⟩, True.intro⟩, step307922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307923 : Forces 13 101 13 [1,4,0,9,0,3,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307924 : Forces 13 101 13 [1,4,12,9,0,3,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step307925 : Forces 13 101 13 [1,4,0,9,12,3,11,7,10,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step307926 : Forces 13 101 13 [1,4,0,9,0,3,11,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step215124 : Forces 13 101 12 [1,4,0,9,0,3,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step307923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307924⟩, True.intro⟩, step307925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215125 : Forces 13 101 12 [1,4,0,9,0,3,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step138139 : Forces 13 101 11 [1,4,0,9,0,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step215121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215122⟩, True.intro⟩, step215123⟩, True.intro⟩, step215124⟩, True.intro⟩, True.intro⟩, step215125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215126 : Forces 13 101 12 [1,4,0,9,0,3,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215127 : Forces 13 101 12 [1,4,11,9,0,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step307927 : Forces 13 101 13 [1,4,0,9,11,3,0,7,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307928 : Forces 13 101 13 [1,4,12,9,11,3,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step380328 : Forces 13 101 14 [1,4,0,9,11,3,12,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step380329 : Forces 13 101 14 [1,4,13,9,11,3,12,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step380330 : Forces 13 101 14 [1,4,0,9,11,3,12,7,13,10,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step307929 : Forces 13 101 13 [1,4,0,9,11,3,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step380328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380331 : Forces 13 101 14 [1,4,0,9,11,3,0,7,12,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step380332 : Forces 13 101 14 [1,4,13,9,11,3,0,7,12,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step380333 : Forces 13 101 14 [1,4,0,9,11,3,13,7,12,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step307930 : Forces 13 101 13 [1,4,0,9,11,3,0,7,12,10,6,2] [] Required := by
  refine splitGap ?_ step380331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215128 : Forces 13 101 12 [1,4,0,9,11,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step307927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307929⟩, True.intro⟩, step307930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215129 : Forces 13 101 12 [1,4,0,9,0,3,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step215130 : Forces 13 101 12 [1,4,0,9,0,3,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step138140 : Forces 13 101 11 [1,4,0,9,0,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step215126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215127⟩, True.intro⟩, step215128⟩, True.intro⟩, step215129⟩, True.intro⟩, step215130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77875 : Forces 13 101 10 [1,4,0,9,0,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step138135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138136⟩, True.intro⟩, step138137⟩, True.intro⟩, step138138⟩, True.intro⟩, step138139⟩, step138140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138141 : Forces 13 101 11 [1,4,0,0,9,3,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step215131 : Forces 13 101 12 [1,4,10,0,9,3,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step215132 : Forces 13 101 12 [1,4,10,11,9,3,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step215133 : Forces 13 101 12 [1,4,10,0,9,3,11,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step380334 : Forces 13 101 14 [1,4,10,0,9,3,0,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380335 : Forces 13 101 14 [1,4,10,13,9,3,0,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380336 : Forces 13 101 14 [1,4,10,0,9,3,13,7,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step447075 : Forces 13 101 17 [1,4,10,0,9,3,0,7,11,13,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447076 : Forces 13 101 17 [1,4,10,16,9,3,0,7,11,13,6,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step447077 : Forces 13 101 17 [1,4,10,0,9,3,16,7,11,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step439258 : Forces 13 101 16 [1,4,10,0,9,3,0,7,11,13,6,2] [] Required := by
  refine splitGap ?_ step447075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447076⟩, True.intro⟩, True.intro⟩, step447077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420057 : Forces 13 101 15 [1,4,10,0,9,3,0,7,11,13,6,2] [] Required := by
  refine advance 0 3 ?_ step439258
  decide +kernel

theorem step380337 : Forces 13 101 14 [1,4,10,0,9,3,0,7,11,13,6,2] [] Required := by
  refine advance 1 3 ?_ step420057
  decide +kernel

theorem step307931 : Forces 13 101 13 [1,4,10,0,9,3,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step380334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380335⟩, True.intro⟩, True.intro⟩, step380336⟩, True.intro⟩, True.intro⟩, step380337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215134 : Forces 13 101 12 [1,4,10,0,9,3,0,7,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step307931
  decide +kernel

theorem step380338 : Forces 13 101 14 [1,4,10,0,9,3,0,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447078 : Forces 13 101 17 [1,4,10,13,9,3,0,7,0,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447079 : Forces 13 101 17 [1,4,10,13,9,3,16,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step447080 : Forces 13 101 17 [1,4,10,13,9,3,0,7,16,11,6,2] [] Required := by
  refine collision 2 6 8 12 35 ?_
  decide +kernel

theorem step439259 : Forces 13 101 16 [1,4,10,13,9,3,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step447078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447079⟩, True.intro⟩, step447080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420058 : Forces 13 101 15 [1,4,10,13,9,3,0,7,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step439259
  decide +kernel

theorem step380339 : Forces 13 101 14 [1,4,10,13,9,3,0,7,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step420058
  decide +kernel

theorem step380340 : Forces 13 101 14 [1,4,10,0,9,3,13,7,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x2529122106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step447081 : Forces 13 101 17 [1,4,10,0,9,3,0,7,13,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447082 : Forces 13 101 17 [1,4,10,16,9,3,0,7,13,11,6,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step447083 : Forces 13 101 17 [1,4,10,0,9,3,16,7,13,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439260 : Forces 13 101 16 [1,4,10,0,9,3,0,7,13,11,6,2] [] Required := by
  refine splitGap ?_ step447081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447082⟩, True.intro⟩, True.intro⟩, step447083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420059 : Forces 13 101 15 [1,4,10,0,9,3,0,7,13,11,6,2] [] Required := by
  refine advance 0 3 ?_ step439260
  decide +kernel

theorem step380341 : Forces 13 101 14 [1,4,10,0,9,3,0,7,13,11,6,2] [] Required := by
  refine advance 1 3 ?_ step420059
  decide +kernel

theorem step307932 : Forces 13 101 13 [1,4,10,0,9,3,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step380338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380339⟩, True.intro⟩, True.intro⟩, step380340⟩, True.intro⟩, step380341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215135 : Forces 13 101 12 [1,4,10,0,9,3,0,7,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step307932
  decide +kernel

theorem step138142 : Forces 13 101 11 [1,4,10,0,9,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step215131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215132⟩, True.intro⟩, True.intro⟩, step215133⟩, True.intro⟩, step215134⟩, step215135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215136 : Forces 13 101 12 [1,4,0,10,9,3,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step215137 : Forces 13 101 12 [1,4,11,10,9,3,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step380342 : Forces 13 101 14 [1,4,0,10,9,3,11,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step380343 : Forces 13 101 14 [1,4,13,10,9,3,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step439261 : Forces 13 101 16 [1,4,0,10,9,3,11,7,13,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439262 : Forces 13 101 16 [1,4,15,10,9,3,11,7,13,0,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step439263 : Forces 13 101 16 [1,4,0,10,9,3,11,7,13,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step420060 : Forces 13 101 15 [1,4,0,10,9,3,11,7,13,0,6,2] [] Required := by
  refine splitGap ?_ step439261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380344 : Forces 13 101 14 [1,4,0,10,9,3,11,7,13,0,6,2] [] Required := by
  refine advance 5 7 ?_ step420060
  decide +kernel

theorem step380345 : Forces 13 101 14 [1,4,0,10,9,3,11,7,0,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step307933 : Forces 13 101 13 [1,4,0,10,9,3,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step380342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380344⟩, step380345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215138 : Forces 13 101 12 [1,4,0,10,9,3,11,7,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step307933
  decide +kernel

theorem step380346 : Forces 13 101 14 [1,4,0,10,9,3,0,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380347 : Forces 13 101 14 [1,4,13,10,9,3,0,7,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step420061 : Forces 13 101 15 [1,4,0,10,9,3,13,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420062 : Forces 13 101 15 [1,4,14,10,9,3,13,7,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step420063 : Forces 13 101 15 [1,4,0,10,9,3,13,7,11,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step380348 : Forces 13 101 14 [1,4,0,10,9,3,13,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step420061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380349 : Forces 13 101 14 [1,4,0,10,9,3,0,7,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step307934 : Forces 13 101 13 [1,4,0,10,9,3,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step380346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380348⟩, True.intro⟩, True.intro⟩, step380349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215139 : Forces 13 101 12 [1,4,0,10,9,3,0,7,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step307934
  decide +kernel

theorem step215140 : Forces 13 101 12 [1,4,0,10,9,3,0,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step138143 : Forces 13 101 11 [1,4,0,10,9,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step215136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215138⟩, True.intro⟩, step215139⟩, step215140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215141 : Forces 13 101 12 [1,4,0,0,9,3,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step215142 : Forces 13 101 12 [1,4,11,0,9,3,10,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a02908),(1,p 0x154c94a02908)] ?_
  decide +kernel

theorem step215143 : Forces 13 101 12 [1,4,0,11,9,3,10,7,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step420064 : Forces 13 101 15 [1,4,0,0,9,3,10,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step420065 : Forces 13 101 15 [1,4,14,0,9,3,10,7,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step439264 : Forces 13 101 16 [1,4,0,14,9,3,10,7,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439265 : Forces 13 101 16 [1,4,15,14,9,3,10,7,11,0,6,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step439266 : Forces 13 101 16 [1,4,0,14,9,3,10,7,11,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step420066 : Forces 13 101 15 [1,4,0,14,9,3,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step439264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420067 : Forces 13 101 15 [1,4,0,0,9,3,10,7,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380350 : Forces 13 101 14 [1,4,0,0,9,3,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step420064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420065⟩, step420066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307935 : Forces 13 101 13 [1,4,0,0,9,3,10,7,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step380350
  decide +kernel

theorem step215144 : Forces 13 101 12 [1,4,0,0,9,3,10,7,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step307935
  decide +kernel

theorem step215145 : Forces 13 101 12 [1,4,0,0,9,3,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step138144 : Forces 13 101 11 [1,4,0,0,9,3,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step215141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215142⟩, step215143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215144⟩, step215145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215146 : Forces 13 101 12 [1,4,0,0,9,3,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step380351 : Forces 13 101 14 [1,4,11,0,9,3,0,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380352 : Forces 13 101 14 [1,4,11,13,9,3,0,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380353 : Forces 13 101 14 [1,4,11,0,9,3,13,7,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step420068 : Forces 13 101 15 [1,4,11,0,9,3,0,7,10,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step420069 : Forces 13 101 15 [1,4,11,14,9,3,0,7,10,13,6,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step420070 : Forces 13 101 15 [1,4,11,0,9,3,14,7,10,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step380354 : Forces 13 101 14 [1,4,11,0,9,3,0,7,10,13,6,2] [] Required := by
  refine splitGap ?_ step420068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420069⟩, True.intro⟩, True.intro⟩, step420070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307936 : Forces 13 101 13 [1,4,11,0,9,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step380351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380352⟩, True.intro⟩, True.intro⟩, step380353⟩, True.intro⟩, True.intro⟩, step380354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215147 : Forces 13 101 12 [1,4,11,0,9,3,0,7,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step307936
  decide +kernel

theorem step380355 : Forces 13 101 14 [1,4,0,11,9,3,0,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380356 : Forces 13 101 14 [1,4,13,11,9,3,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step380357 : Forces 13 101 14 [1,4,0,11,9,3,13,7,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step380358 : Forces 13 101 14 [1,4,0,11,9,3,0,7,10,13,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step307937 : Forces 13 101 13 [1,4,0,11,9,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step380355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380357⟩, True.intro⟩, True.intro⟩, step380358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215148 : Forces 13 101 12 [1,4,0,11,9,3,0,7,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step307937
  decide +kernel

theorem step380359 : Forces 13 101 14 [1,4,0,0,9,3,11,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step380360 : Forces 13 101 14 [1,4,13,0,9,3,11,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step439267 : Forces 13 101 16 [1,4,0,13,9,3,11,7,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439268 : Forces 13 101 16 [1,4,15,13,9,3,11,7,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step439269 : Forces 13 101 16 [1,4,0,13,9,3,11,7,10,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step420071 : Forces 13 101 15 [1,4,0,13,9,3,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step439267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380361 : Forces 13 101 14 [1,4,0,13,9,3,11,7,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step420071
  decide +kernel

theorem step380362 : Forces 13 101 14 [1,4,0,0,9,3,11,7,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step307938 : Forces 13 101 13 [1,4,0,0,9,3,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step380359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380360⟩, step380361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215149 : Forces 13 101 12 [1,4,0,0,9,3,11,7,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step307938
  decide +kernel

theorem step215150 : Forces 13 101 12 [1,4,0,0,9,3,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step138145 : Forces 13 101 11 [1,4,0,0,9,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step215146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215147⟩, step215148⟩, True.intro⟩, True.intro⟩, step215149⟩, True.intro⟩, True.intro⟩, step215150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215151 : Forces 13 101 12 [1,4,0,0,9,3,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step215152 : Forces 13 101 12 [1,4,11,0,9,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step380363 : Forces 13 101 14 [1,4,0,11,9,3,0,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step380364 : Forces 13 101 14 [1,4,13,11,9,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step380365 : Forces 13 101 14 [1,4,0,11,9,3,13,7,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step380366 : Forces 13 101 14 [1,4,0,11,9,3,0,7,13,10,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step307939 : Forces 13 101 13 [1,4,0,11,9,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step380363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380365⟩, True.intro⟩, step380366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215153 : Forces 13 101 12 [1,4,0,11,9,3,0,7,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step307939
  decide +kernel

theorem step215154 : Forces 13 101 12 [1,4,0,0,9,3,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step215155 : Forces 13 101 12 [1,4,0,0,9,3,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step138146 : Forces 13 101 11 [1,4,0,0,9,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step215151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215152⟩, step215153⟩, True.intro⟩, True.intro⟩, step215154⟩, True.intro⟩, step215155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77876 : Forces 13 101 10 [1,4,0,0,9,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step138141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138142⟩, step138143⟩, True.intro⟩, True.intro⟩, step138144⟩, True.intro⟩, step138145⟩, step138146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138147 : Forces 13 101 11 [1,4,0,0,0,3,9,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step138148 : Forces 13 101 11 [1,4,10,0,0,3,9,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a06922106),(1,p 0x1525291a2108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step215156 : Forces 13 101 12 [1,4,0,10,0,3,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step215157 : Forces 13 101 12 [1,4,11,10,0,3,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step380367 : Forces 13 101 14 [1,4,0,10,11,3,9,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step380368 : Forces 13 101 14 [1,4,13,10,11,3,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step439270 : Forces 13 101 16 [1,4,0,10,11,3,9,7,13,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439271 : Forces 13 101 16 [1,4,15,10,11,3,9,7,13,0,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step439272 : Forces 13 101 16 [1,4,0,10,11,3,9,7,13,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step420072 : Forces 13 101 15 [1,4,0,10,11,3,9,7,13,0,6,2] [] Required := by
  refine splitGap ?_ step439270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380369 : Forces 13 101 14 [1,4,0,10,11,3,9,7,13,0,6,2] [] Required := by
  refine advance 4 6 ?_ step420072
  decide +kernel

theorem step380370 : Forces 13 101 14 [1,4,0,10,11,3,9,7,0,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step307940 : Forces 13 101 13 [1,4,0,10,11,3,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step380367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380369⟩, step380370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215158 : Forces 13 101 12 [1,4,0,10,11,3,9,7,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step307940
  decide +kernel

theorem step380371 : Forces 13 101 14 [1,4,0,10,0,3,9,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380372 : Forces 13 101 14 [1,4,13,10,0,3,9,7,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step380373 : Forces 13 101 14 [1,4,0,10,13,3,9,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step380374 : Forces 13 101 14 [1,4,0,10,0,3,9,7,11,13,6,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step307941 : Forces 13 101 13 [1,4,0,10,0,3,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step380371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380372⟩, True.intro⟩, step380373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215159 : Forces 13 101 12 [1,4,0,10,0,3,9,7,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step307941
  decide +kernel

theorem step215160 : Forces 13 101 12 [1,4,0,10,0,3,9,7,0,11,6,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step138149 : Forces 13 101 11 [1,4,0,10,0,3,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step215156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215157⟩, True.intro⟩, step215158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215159⟩, step215160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215161 : Forces 13 101 12 [1,4,0,0,10,3,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step215162 : Forces 13 101 12 [1,4,11,0,10,3,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step215163 : Forces 13 101 12 [1,4,0,11,10,3,9,7,0,0,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xca64a501c318818c2),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step420073 : Forces 13 101 15 [1,4,0,0,10,3,9,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step420074 : Forces 13 101 15 [1,4,14,0,10,3,9,7,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step420075 : Forces 13 101 15 [1,4,0,14,10,3,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step420076 : Forces 13 101 15 [1,4,0,0,10,3,9,7,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380375 : Forces 13 101 14 [1,4,0,0,10,3,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step420073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420074⟩, step420075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307942 : Forces 13 101 13 [1,4,0,0,10,3,9,7,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step380375
  decide +kernel

theorem step215164 : Forces 13 101 12 [1,4,0,0,10,3,9,7,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step307942
  decide +kernel

theorem step215165 : Forces 13 101 12 [1,4,0,0,10,3,9,7,0,11,6,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step138150 : Forces 13 101 11 [1,4,0,0,10,3,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step215161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215162⟩, step215163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215164⟩, step215165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215166 : Forces 13 101 12 [1,4,0,0,0,3,9,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step215167 : Forces 13 101 12 [1,4,11,0,0,3,9,7,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step380376 : Forces 13 101 14 [1,4,0,11,0,3,9,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380377 : Forces 13 101 14 [1,4,13,11,0,3,9,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step380378 : Forces 13 101 14 [1,4,0,11,13,3,9,7,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step380379 : Forces 13 101 14 [1,4,0,11,0,3,9,7,10,13,6,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step307943 : Forces 13 101 13 [1,4,0,11,0,3,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step380376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380377⟩, True.intro⟩, step380378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215168 : Forces 13 101 12 [1,4,0,11,0,3,9,7,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step307943
  decide +kernel

theorem step380380 : Forces 13 101 14 [1,4,0,0,11,3,9,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step380381 : Forces 13 101 14 [1,4,13,0,11,3,9,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step439273 : Forces 13 101 16 [1,4,0,13,11,3,9,7,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439274 : Forces 13 101 16 [1,4,15,13,11,3,9,7,10,0,6,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step439275 : Forces 13 101 16 [1,4,0,13,11,3,9,7,10,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step420077 : Forces 13 101 15 [1,4,0,13,11,3,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step439273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380382 : Forces 13 101 14 [1,4,0,13,11,3,9,7,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step420077
  decide +kernel

theorem step380383 : Forces 13 101 14 [1,4,0,0,11,3,9,7,10,13,6,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step307944 : Forces 13 101 13 [1,4,0,0,11,3,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step380380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380381⟩, step380382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215169 : Forces 13 101 12 [1,4,0,0,11,3,9,7,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step307944
  decide +kernel

theorem step215170 : Forces 13 101 12 [1,4,0,0,0,3,9,7,10,11,6,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step138151 : Forces 13 101 11 [1,4,0,0,0,3,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step215166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215167⟩, step215168⟩, step215169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138152 : Forces 13 101 11 [1,4,0,0,0,3,9,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step77877 : Forces 13 101 10 [1,4,0,0,0,3,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step138147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138148⟩, step138149⟩, step138150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138151⟩, step138152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138153 : Forces 13 101 11 [1,4,0,0,0,3,0,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step215171 : Forces 13 101 12 [1,4,10,0,0,3,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step307945 : Forces 13 101 13 [1,4,10,11,0,3,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307946 : Forces 13 101 13 [1,4,10,11,12,3,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step307947 : Forces 13 101 13 [1,4,10,11,0,3,12,7,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step307948 : Forces 13 101 13 [1,4,10,11,0,3,0,7,9,12,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step215172 : Forces 13 101 12 [1,4,10,11,0,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step307945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307946⟩, True.intro⟩, step307947⟩, True.intro⟩, True.intro⟩, step307948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215173 : Forces 13 101 12 [1,4,10,0,11,3,0,7,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step215174 : Forces 13 101 12 [1,4,10,0,0,3,11,7,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step307949 : Forces 13 101 13 [1,4,10,0,0,3,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step307950 : Forces 13 101 13 [1,4,10,12,0,3,0,7,9,11,6,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step307951 : Forces 13 101 13 [1,4,10,0,12,3,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step307952 : Forces 13 101 13 [1,4,10,0,0,3,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step215175 : Forces 13 101 12 [1,4,10,0,0,3,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step307949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307950⟩, step307951⟩, True.intro⟩, step307952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138154 : Forces 13 101 11 [1,4,10,0,0,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step215171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215172⟩, step215173⟩, True.intro⟩, step215174⟩, True.intro⟩, True.intro⟩, step215175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215176 : Forces 13 101 12 [1,4,0,10,0,3,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215177 : Forces 13 101 12 [1,4,11,10,0,3,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step307953 : Forces 13 101 13 [1,4,0,10,11,3,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307954 : Forces 13 101 13 [1,4,12,10,11,3,0,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step380384 : Forces 13 101 14 [1,4,0,10,11,3,12,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step380385 : Forces 13 101 14 [1,4,13,10,11,3,12,7,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step380386 : Forces 13 101 14 [1,4,0,10,11,3,12,7,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step307955 : Forces 13 101 13 [1,4,0,10,11,3,12,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step380384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307956 : Forces 13 101 13 [1,4,0,10,11,3,0,7,9,12,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step215178 : Forces 13 101 12 [1,4,0,10,11,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step307953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307955⟩, True.intro⟩, True.intro⟩, step307956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307957 : Forces 13 101 13 [1,4,0,10,0,3,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307958 : Forces 13 101 13 [1,4,12,10,0,3,11,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step380387 : Forces 13 101 14 [1,4,0,10,12,3,11,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step380388 : Forces 13 101 14 [1,4,13,10,12,3,11,7,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step380389 : Forces 13 101 14 [1,4,0,10,12,3,11,7,9,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step307959 : Forces 13 101 13 [1,4,0,10,12,3,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step380387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307960 : Forces 13 101 13 [1,4,0,10,0,3,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step215179 : Forces 13 101 12 [1,4,0,10,0,3,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step307957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307958⟩, True.intro⟩, step307959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307961 : Forces 13 101 13 [1,4,0,10,0,3,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307962 : Forces 13 101 13 [1,4,12,10,0,3,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step380390 : Forces 13 101 14 [1,4,0,10,12,3,0,7,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step380391 : Forces 13 101 14 [1,4,13,10,12,3,0,7,9,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step380392 : Forces 13 101 14 [1,4,0,10,12,3,13,7,9,11,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step307963 : Forces 13 101 13 [1,4,0,10,12,3,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step380390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307964 : Forces 13 101 13 [1,4,0,10,0,3,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step215180 : Forces 13 101 12 [1,4,0,10,0,3,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step307961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307962⟩, True.intro⟩, step307963⟩, True.intro⟩, step307964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138155 : Forces 13 101 11 [1,4,0,10,0,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step215176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215177⟩, True.intro⟩, step215178⟩, True.intro⟩, step215179⟩, True.intro⟩, True.intro⟩, step215180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215181 : Forces 13 101 12 [1,4,0,0,10,3,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step215182 : Forces 13 101 12 [1,4,11,0,10,3,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step307965 : Forces 13 101 13 [1,4,0,11,10,3,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307966 : Forces 13 101 13 [1,4,12,11,10,3,0,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step420078 : Forces 13 101 15 [1,4,0,11,10,3,12,7,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420079 : Forces 13 101 15 [1,4,14,11,10,3,12,7,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step420080 : Forces 13 101 15 [1,4,0,11,10,3,12,7,9,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step380393 : Forces 13 101 14 [1,4,0,11,10,3,12,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step420078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307967 : Forces 13 101 13 [1,4,0,11,10,3,12,7,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step380393
  decide +kernel

theorem step307968 : Forces 13 101 13 [1,4,0,11,10,3,0,7,9,12,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step215183 : Forces 13 101 12 [1,4,0,11,10,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step307965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307967⟩, True.intro⟩, True.intro⟩, step307968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307969 : Forces 13 101 13 [1,4,0,0,10,3,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step307970 : Forces 13 101 13 [1,4,12,0,10,3,11,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step439276 : Forces 13 101 16 [1,4,0,12,10,3,11,7,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439277 : Forces 13 101 16 [1,4,15,12,10,3,11,7,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step439278 : Forces 13 101 16 [1,4,0,12,10,3,11,7,9,15,6,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step420081 : Forces 13 101 15 [1,4,0,12,10,3,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step439276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380394 : Forces 13 101 14 [1,4,0,12,10,3,11,7,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step420081
  decide +kernel

theorem step307971 : Forces 13 101 13 [1,4,0,12,10,3,11,7,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step380394
  decide +kernel

theorem step307972 : Forces 13 101 13 [1,4,0,0,10,3,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step215184 : Forces 13 101 12 [1,4,0,0,10,3,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step307969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307970⟩, step307971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307973 : Forces 13 101 13 [1,4,0,0,10,3,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step307974 : Forces 13 101 13 [1,4,12,0,10,3,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step420082 : Forces 13 101 15 [1,4,0,12,10,3,0,7,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step420083 : Forces 13 101 15 [1,4,14,12,10,3,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420084 : Forces 13 101 15 [1,4,0,12,10,3,14,7,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step380395 : Forces 13 101 14 [1,4,0,12,10,3,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step420082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307975 : Forces 13 101 13 [1,4,0,12,10,3,0,7,9,11,6,2] [] Required := by
  refine advance 4 6 ?_ step380395
  decide +kernel

theorem step307976 : Forces 13 101 13 [1,4,0,0,10,3,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step215185 : Forces 13 101 12 [1,4,0,0,10,3,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step307973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307974⟩, step307975⟩, True.intro⟩, True.intro⟩, step307976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138156 : Forces 13 101 11 [1,4,0,0,10,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step215181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215182⟩, step215183⟩, True.intro⟩, True.intro⟩, step215184⟩, True.intro⟩, True.intro⟩, step215185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215186 : Forces 13 101 12 [1,4,0,0,0,3,10,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step215187 : Forces 13 101 12 [1,4,11,0,0,3,10,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step307977 : Forces 13 101 13 [1,4,0,11,0,3,10,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307978 : Forces 13 101 13 [1,4,12,11,0,3,10,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step307979 : Forces 13 101 13 [1,4,0,11,12,3,10,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step307980 : Forces 13 101 13 [1,4,0,11,0,3,10,7,9,12,6,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step215188 : Forces 13 101 12 [1,4,0,11,0,3,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step307977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307978⟩, True.intro⟩, step307979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307981 : Forces 13 101 13 [1,4,0,0,11,3,10,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step307982 : Forces 13 101 13 [1,4,12,0,11,3,10,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step307983 : Forces 13 101 13 [1,4,0,12,11,3,10,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step307984 : Forces 13 101 13 [1,4,0,0,11,3,10,7,9,12,6,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step215189 : Forces 13 101 12 [1,4,0,0,11,3,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step307981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307982⟩, step307983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215190 : Forces 13 101 12 [1,4,0,0,0,3,10,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step138157 : Forces 13 101 11 [1,4,0,0,0,3,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step215186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215187⟩, step215188⟩, step215189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138158 : Forces 13 101 11 [1,4,0,0,0,3,0,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step77878 : Forces 13 101 10 [1,4,0,0,0,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step138153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138154⟩, step138155⟩, step138156⟩, True.intro⟩, step138157⟩, True.intro⟩, True.intro⟩, step138158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138159 : Forces 13 101 11 [1,4,0,0,0,3,0,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step138160 : Forces 13 101 11 [1,4,10,0,0,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step215191 : Forces 13 101 12 [1,4,0,10,0,3,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215192 : Forces 13 101 12 [1,4,11,10,0,3,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step307985 : Forces 13 101 13 [1,4,0,10,11,3,0,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307986 : Forces 13 101 13 [1,4,12,10,11,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307987 : Forces 13 101 13 [1,4,0,10,11,3,12,7,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step307988 : Forces 13 101 13 [1,4,0,10,11,3,0,7,12,9,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step215193 : Forces 13 101 12 [1,4,0,10,11,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step307985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307987⟩, True.intro⟩, step307988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307989 : Forces 13 101 13 [1,4,0,10,0,3,11,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307990 : Forces 13 101 13 [1,4,12,10,0,3,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307991 : Forces 13 101 13 [1,4,0,10,12,3,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307992 : Forces 13 101 13 [1,4,0,10,0,3,11,7,12,9,6,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step215194 : Forces 13 101 12 [1,4,0,10,0,3,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step307989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307990⟩, True.intro⟩, step307991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307993 : Forces 13 101 13 [1,4,0,10,0,3,0,7,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307994 : Forces 13 101 13 [1,4,12,10,0,3,0,7,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307995 : Forces 13 101 13 [1,4,0,10,12,3,0,7,11,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307996 : Forces 13 101 13 [1,4,0,10,0,3,12,7,11,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step215195 : Forces 13 101 12 [1,4,0,10,0,3,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step307993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307994⟩, True.intro⟩, step307995⟩, True.intro⟩, step307996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138161 : Forces 13 101 11 [1,4,0,10,0,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step215191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215192⟩, True.intro⟩, step215193⟩, True.intro⟩, step215194⟩, True.intro⟩, step215195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215196 : Forces 13 101 12 [1,4,0,0,10,3,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step215197 : Forces 13 101 12 [1,4,11,0,10,3,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step307997 : Forces 13 101 13 [1,4,0,11,10,3,0,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307998 : Forces 13 101 13 [1,4,12,11,10,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307999 : Forces 13 101 13 [1,4,0,11,10,3,12,7,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step308000 : Forces 13 101 13 [1,4,0,11,10,3,0,7,12,9,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step215198 : Forces 13 101 12 [1,4,0,11,10,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step307997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307999⟩, True.intro⟩, step308000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215199 : Forces 13 101 12 [1,4,0,0,10,3,11,7,0,9,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step308001 : Forces 13 101 13 [1,4,0,0,10,3,0,7,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step308002 : Forces 13 101 13 [1,4,12,0,10,3,0,7,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step420085 : Forces 13 101 15 [1,4,0,12,10,3,0,7,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step420086 : Forces 13 101 15 [1,4,14,12,10,3,0,7,11,9,6,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step420087 : Forces 13 101 15 [1,4,0,12,10,3,14,7,11,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step380396 : Forces 13 101 14 [1,4,0,12,10,3,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step420085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308003 : Forces 13 101 13 [1,4,0,12,10,3,0,7,11,9,6,2] [] Required := by
  refine advance 4 6 ?_ step380396
  decide +kernel

theorem step308004 : Forces 13 101 13 [1,4,0,0,10,3,12,7,11,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step215200 : Forces 13 101 12 [1,4,0,0,10,3,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step308001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308002⟩, step308003⟩, True.intro⟩, True.intro⟩, step308004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138162 : Forces 13 101 11 [1,4,0,0,10,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step215196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215197⟩, step215198⟩, True.intro⟩, True.intro⟩, step215199⟩, True.intro⟩, step215200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138163 : Forces 13 101 11 [1,4,0,0,0,3,10,7,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step138164 : Forces 13 101 11 [1,4,0,0,0,3,0,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step77879 : Forces 13 101 10 [1,4,0,0,0,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step138159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138160⟩, step138161⟩, step138162⟩, True.intro⟩, step138163⟩, True.intro⟩, step138164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77880 : Forces 13 101 10 [1,4,0,0,0,3,0,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
