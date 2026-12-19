import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step142050 : Forces 13 101 11 [1,4,0,0,0,6,8,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step142051 : Forces 13 101 11 [1,4,10,0,0,6,8,3,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step313209 : Forces 13 101 13 [1,4,0,10,0,6,8,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step313210 : Forces 13 101 13 [1,4,12,10,0,6,8,3,0,0,7,2] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step383850 : Forces 13 101 14 [1,4,0,10,12,6,8,3,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383851 : Forces 13 101 14 [1,4,13,10,12,6,8,3,0,0,7,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step440114 : Forces 13 101 16 [1,4,0,10,12,6,8,3,13,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440115 : Forces 13 101 16 [1,4,15,10,12,6,8,3,13,0,7,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step440116 : Forces 13 101 16 [1,4,0,10,12,6,8,3,13,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step421890 : Forces 13 101 15 [1,4,0,10,12,6,8,3,13,0,7,2] [] Required := by
  refine splitGap ?_ step440114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383852 : Forces 13 101 14 [1,4,0,10,12,6,8,3,13,0,7,2] [] Required := by
  refine advance 5 7 ?_ step421890
  decide +kernel

theorem step383853 : Forces 13 101 14 [1,4,0,10,12,6,8,3,0,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step313211 : Forces 13 101 13 [1,4,0,10,12,6,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step383850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383852⟩, step383853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383854 : Forces 13 101 14 [1,4,0,10,0,6,8,3,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383855 : Forces 13 101 14 [1,4,13,10,0,6,8,3,12,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step383856 : Forces 13 101 14 [1,4,0,10,13,6,8,3,12,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step383857 : Forces 13 101 14 [1,4,0,10,0,6,8,3,12,13,7,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step313212 : Forces 13 101 13 [1,4,0,10,0,6,8,3,12,0,7,2] [] Required := by
  refine splitGap ?_ step383854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383855⟩, True.intro⟩, step383856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383858 : Forces 13 101 14 [1,4,0,10,0,6,8,3,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step383859 : Forces 13 101 14 [1,4,13,10,0,6,8,3,0,12,7,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step383860 : Forces 13 101 14 [1,4,0,10,13,6,8,3,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step383861 : Forces 13 101 14 [1,4,0,10,0,6,8,3,13,12,7,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step313213 : Forces 13 101 13 [1,4,0,10,0,6,8,3,0,12,7,2] [] Required := by
  refine splitGap ?_ step383858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383859⟩, True.intro⟩, step383860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219989 : Forces 13 101 12 [1,4,0,10,0,6,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step313209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313210⟩, True.intro⟩, step313211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313212⟩, step313213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142052 : Forces 13 101 11 [1,4,0,10,0,6,8,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step219989
  decide +kernel

theorem step313214 : Forces 13 101 13 [1,4,0,0,10,6,8,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step313215 : Forces 13 101 13 [1,4,12,0,10,6,8,3,0,0,7,2] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step383862 : Forces 13 101 14 [1,4,0,12,10,6,8,3,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383863 : Forces 13 101 14 [1,4,13,12,10,6,8,3,0,0,7,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step383864 : Forces 13 101 14 [1,4,0,12,10,6,8,3,13,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step383865 : Forces 13 101 14 [1,4,0,12,10,6,8,3,0,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step313216 : Forces 13 101 13 [1,4,0,12,10,6,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step383862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383864⟩, step383865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313217 : Forces 13 101 13 [1,4,0,0,10,6,8,3,12,0,7,2] [] Required := by
  refine priced 9997 [(370,p 0x64c5246290294714a31134618830c2),(1111,p 0x19294914a40d24318818c2),(371,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step313218 : Forces 13 101 13 [1,4,0,0,10,6,8,3,0,12,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(1667,p 0x4c94a02108)] ?_
  decide +kernel

theorem step219990 : Forces 13 101 12 [1,4,0,0,10,6,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step313214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313215⟩, step313216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313217⟩, step313218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142053 : Forces 13 101 11 [1,4,0,0,10,6,8,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step219990
  decide +kernel

theorem step142054 : Forces 13 101 11 [1,4,0,0,0,6,8,3,10,0,7,2] [] Required := by
  refine priced 10002 [(333,p 0xc98a48c520528e44d24418820c2),(1334,p 0x64a524529044d24418820c2)] ?_
  decide +kernel

theorem step142055 : Forces 13 101 11 [1,4,0,0,0,6,8,3,0,10,7,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step81416 : Forces 13 101 10 [1,4,0,0,0,6,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step142050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142051⟩, step142052⟩, step142053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142054⟩, step142055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38859 : Forces 13 101 9 [1,4,0,0,0,6,8,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81416
  decide +kernel

theorem step142056 : Forces 13 101 11 [1,4,0,0,0,6,0,3,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step313219 : Forces 13 101 13 [1,4,10,0,0,6,0,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step383866 : Forces 13 101 14 [1,4,10,12,0,6,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step447579 : Forces 13 101 17 [1,4,10,12,13,6,0,3,8,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447580 : Forces 13 101 17 [1,4,10,12,13,6,16,3,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step447581 : Forces 13 101 17 [1,4,10,12,13,6,0,3,8,16,7,2] [] Required := by
  refine collision 3 5 9 12 25 ?_
  decide +kernel

theorem step440117 : Forces 13 101 16 [1,4,10,12,13,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step447579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447580⟩, True.intro⟩, True.intro⟩, step447581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421891 : Forces 13 101 15 [1,4,10,12,13,6,0,3,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step440117
  decide +kernel

theorem step383867 : Forces 13 101 14 [1,4,10,12,13,6,0,3,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step421891
  decide +kernel

theorem step383868 : Forces 13 101 14 [1,4,10,12,0,6,13,3,8,0,7,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step383869 : Forces 13 101 14 [1,4,10,12,0,6,0,3,8,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step313220 : Forces 13 101 13 [1,4,10,12,0,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383867⟩, True.intro⟩, step383868⟩, True.intro⟩, True.intro⟩, step383869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383870 : Forces 13 101 14 [1,4,10,0,12,6,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step447582 : Forces 13 101 17 [1,4,10,13,12,6,0,3,8,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447583 : Forces 13 101 17 [1,4,10,13,12,6,16,3,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step447584 : Forces 13 101 17 [1,4,10,13,12,6,0,3,8,16,7,2] [] Required := by
  refine collision 3 5 9 12 25 ?_
  decide +kernel

theorem step440118 : Forces 13 101 16 [1,4,10,13,12,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step447582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447583⟩, True.intro⟩, True.intro⟩, step447584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421892 : Forces 13 101 15 [1,4,10,13,12,6,0,3,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step440118
  decide +kernel

theorem step383871 : Forces 13 101 14 [1,4,10,13,12,6,0,3,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step421892
  decide +kernel

theorem step383872 : Forces 13 101 14 [1,4,10,0,12,6,13,3,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step383873 : Forces 13 101 14 [1,4,10,0,12,6,0,3,8,13,7,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41842082102),(1,p 0x2108)] ?_
  decide +kernel

theorem step313221 : Forces 13 101 13 [1,4,10,0,12,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383871⟩, True.intro⟩, True.intro⟩, step383872⟩, True.intro⟩, True.intro⟩, step383873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313222 : Forces 13 101 13 [1,4,10,0,0,6,12,3,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step313223 : Forces 13 101 13 [1,4,10,0,0,6,0,3,8,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step219991 : Forces 13 101 12 [1,4,10,0,0,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step313219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313220⟩, step313221⟩, True.intro⟩, step313222⟩, True.intro⟩, True.intro⟩, step313223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142057 : Forces 13 101 11 [1,4,10,0,0,6,0,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step219991
  decide +kernel

theorem step313224 : Forces 13 101 13 [1,4,0,10,0,6,0,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step383874 : Forces 13 101 14 [1,4,12,10,0,6,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step421893 : Forces 13 101 15 [1,4,12,10,13,6,0,3,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step421894 : Forces 13 101 15 [1,4,12,10,13,6,14,3,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step421895 : Forces 13 101 15 [1,4,12,10,13,6,0,3,8,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step383875 : Forces 13 101 14 [1,4,12,10,13,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step421893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421894⟩, True.intro⟩, True.intro⟩, step421895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383876 : Forces 13 101 14 [1,4,12,10,0,6,13,3,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step383877 : Forces 13 101 14 [1,4,12,10,0,6,0,3,8,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step313225 : Forces 13 101 13 [1,4,12,10,0,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383875⟩, True.intro⟩, step383876⟩, True.intro⟩, True.intro⟩, step383877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383878 : Forces 13 101 14 [1,4,0,10,12,6,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step383879 : Forces 13 101 14 [1,4,13,10,12,6,0,3,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step383880 : Forces 13 101 14 [1,4,0,10,12,6,13,3,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step383881 : Forces 13 101 14 [1,4,0,10,12,6,0,3,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step313226 : Forces 13 101 13 [1,4,0,10,12,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383880⟩, True.intro⟩, True.intro⟩, step383881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383882 : Forces 13 101 14 [1,4,0,10,0,6,12,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383883 : Forces 13 101 14 [1,4,13,10,0,6,12,3,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step383884 : Forces 13 101 14 [1,4,0,10,13,6,12,3,8,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step383885 : Forces 13 101 14 [1,4,0,10,0,6,12,3,8,13,7,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step313227 : Forces 13 101 13 [1,4,0,10,0,6,12,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383883⟩, True.intro⟩, step383884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313228 : Forces 13 101 13 [1,4,0,10,0,6,0,3,8,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step219992 : Forces 13 101 12 [1,4,0,10,0,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step313224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313225⟩, True.intro⟩, step313226⟩, True.intro⟩, step313227⟩, True.intro⟩, True.intro⟩, step313228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142058 : Forces 13 101 11 [1,4,0,10,0,6,0,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step219992
  decide +kernel

theorem step313229 : Forces 13 101 13 [1,4,0,0,10,6,0,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step313230 : Forces 13 101 13 [1,4,12,0,10,6,0,3,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step383886 : Forces 13 101 14 [1,4,0,12,10,6,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step421896 : Forces 13 101 15 [1,4,13,12,10,6,0,3,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step421897 : Forces 13 101 15 [1,4,13,12,10,6,14,3,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step421898 : Forces 13 101 15 [1,4,13,12,10,6,0,3,8,14,7,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step383887 : Forces 13 101 14 [1,4,13,12,10,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step421896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421897⟩, True.intro⟩, True.intro⟩, step421898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383888 : Forces 13 101 14 [1,4,0,12,10,6,13,3,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step383889 : Forces 13 101 14 [1,4,0,12,10,6,0,3,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step313231 : Forces 13 101 13 [1,4,0,12,10,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383888⟩, True.intro⟩, True.intro⟩, step383889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383890 : Forces 13 101 14 [1,4,0,0,10,6,12,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step383891 : Forces 13 101 14 [1,4,13,0,10,6,12,3,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step383892 : Forces 13 101 14 [1,4,0,13,10,6,12,3,8,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step383893 : Forces 13 101 14 [1,4,0,0,10,6,12,3,8,13,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step313232 : Forces 13 101 13 [1,4,0,0,10,6,12,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383891⟩, step383892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313233 : Forces 13 101 13 [1,4,0,0,10,6,0,3,8,12,7,2] [] Required := by
  refine priced 7 [(1,p 0x1324e60e728d2c418820c2)] ?_
  decide +kernel

theorem step219993 : Forces 13 101 12 [1,4,0,0,10,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step313229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313230⟩, step313231⟩, True.intro⟩, True.intro⟩, step313232⟩, True.intro⟩, True.intro⟩, step313233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142059 : Forces 13 101 11 [1,4,0,0,10,6,0,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step219993
  decide +kernel

theorem step142060 : Forces 13 101 11 [1,4,0,0,0,6,10,3,8,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x64c5245a9044d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step142061 : Forces 13 101 11 [1,4,0,0,0,6,0,3,8,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step81417 : Forces 13 101 10 [1,4,0,0,0,6,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step142056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142057⟩, step142058⟩, step142059⟩, True.intro⟩, step142060⟩, True.intro⟩, True.intro⟩, step142061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38860 : Forces 13 101 9 [1,4,0,0,0,6,0,3,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81417
  decide +kernel

theorem step142062 : Forces 13 101 11 [1,4,0,0,0,6,0,3,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step142063 : Forces 13 101 11 [1,4,10,0,0,6,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step219994 : Forces 13 101 12 [1,4,0,10,0,6,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step219995 : Forces 13 101 12 [1,4,11,10,0,6,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step219996 : Forces 13 101 12 [1,4,0,10,11,6,0,3,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step219997 : Forces 13 101 12 [1,4,0,10,0,6,11,3,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step219998 : Forces 13 101 12 [1,4,0,10,0,6,0,3,11,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142064 : Forces 13 101 11 [1,4,0,10,0,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step219994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219995⟩, True.intro⟩, step219996⟩, True.intro⟩, step219997⟩, True.intro⟩, step219998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219999 : Forces 13 101 12 [1,4,0,0,10,6,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220000 : Forces 13 101 12 [1,4,11,0,10,6,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step313234 : Forces 13 101 13 [1,4,0,11,10,6,0,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step313235 : Forces 13 101 13 [1,4,12,11,10,6,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step313236 : Forces 13 101 13 [1,4,0,11,10,6,12,3,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step313237 : Forces 13 101 13 [1,4,0,11,10,6,0,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220001 : Forces 13 101 12 [1,4,0,11,10,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step313234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313236⟩, True.intro⟩, step313237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220002 : Forces 13 101 12 [1,4,0,0,10,6,11,3,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step220003 : Forces 13 101 12 [1,4,0,0,10,6,0,3,11,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step142065 : Forces 13 101 11 [1,4,0,0,10,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step219999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220000⟩, step220001⟩, True.intro⟩, True.intro⟩, step220002⟩, True.intro⟩, step220003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220004 : Forces 13 101 12 [1,4,0,0,0,6,10,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step220005 : Forces 13 101 12 [1,4,11,0,0,6,10,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step313238 : Forces 13 101 13 [1,4,0,11,0,6,10,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313239 : Forces 13 101 13 [1,4,12,11,0,6,10,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step421899 : Forces 13 101 15 [1,4,0,11,12,6,10,3,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421900 : Forces 13 101 15 [1,4,14,11,12,6,10,3,0,8,7,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step421901 : Forces 13 101 15 [1,4,0,11,12,6,10,3,14,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step383894 : Forces 13 101 14 [1,4,0,11,12,6,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step421899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313240 : Forces 13 101 13 [1,4,0,11,12,6,10,3,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step383894
  decide +kernel

theorem step313241 : Forces 13 101 13 [1,4,0,11,0,6,10,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220006 : Forces 13 101 12 [1,4,0,11,0,6,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step313238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313239⟩, True.intro⟩, step313240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220007 : Forces 13 101 12 [1,4,0,0,11,6,10,3,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step220008 : Forces 13 101 12 [1,4,0,0,0,6,10,3,11,8,7,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step142066 : Forces 13 101 11 [1,4,0,0,0,6,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step220004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220005⟩, step220006⟩, step220007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142067 : Forces 13 101 11 [1,4,0,0,0,6,0,3,10,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step81418 : Forces 13 101 10 [1,4,0,0,0,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step142062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142063⟩, step142064⟩, step142065⟩, True.intro⟩, step142066⟩, True.intro⟩, step142067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38861 : Forces 13 101 9 [1,4,0,0,0,6,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step81418
  decide +kernel

theorem step17434 : Forces 13 101 8 [1,4,0,0,0,0,6,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step17435 : Forces 13 101 8 [1,4,7,0,0,0,6,3,0,0,0,2] [] Required := by
  refine priced 10002 [(278,p 0xcb2c94940a49c9a258a41852082902),(555,p 0xcb2a94940949c89e58a41842082102),(278,p 0xcb2a94940949c89e58841842082102),(556,p 0xcb2a92940949c89e58841842082102),(277,p 0x195494a46962108),(834,p 0x65525291a294a),(278,p 0x64a528294a)] ?_
  decide +kernel

theorem step38862 : Forces 13 101 9 [1,4,0,7,0,0,6,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step38863 : Forces 13 101 9 [1,4,8,7,0,0,6,3,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x1965529281493914452902946),(2,p 0x65525291a294a)] ?_
  decide +kernel

theorem step38864 : Forces 13 101 9 [1,4,0,7,8,0,6,3,0,0,0,2] [] Required := by
  refine priced 10001 [(741,p 0x65964c4a0524e4c831441882c518828c2),(370,p 0x65954a4a04a4e44831431882c518828c2),(741,p 0x325294)] ?_
  decide +kernel

theorem step142068 : Forces 13 101 11 [1,4,0,7,0,8,6,3,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step142069 : Forces 13 101 11 [1,4,10,7,0,8,6,3,0,0,0,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step142070 : Forces 13 101 11 [1,4,0,7,10,8,6,3,0,0,0,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step142071 : Forces 13 101 11 [1,4,0,7,0,8,6,3,10,0,0,2] [] Required := by
  refine priced 10007 [(36,p 0x32c98a48c520628e314626494844818840c2),(250,p 0x32c98a48c520628e314626494834518828c2),(1143,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step142072 : Forces 13 101 11 [1,4,0,7,0,8,6,3,0,10,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d454a4a0524e252622314824418820c2),(834,p 0x19316a2a5250252722314824418820c2)] ?_
  decide +kernel

theorem step220009 : Forces 13 101 12 [1,4,0,7,0,8,6,3,0,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step220010 : Forces 13 101 12 [1,4,11,7,0,8,6,3,0,0,10,2] [] Required := by
  refine priced 9999 [(1667,p 0xca64a5025271e2948),(1666,p 0x32992940949c294a)] ?_
  decide +kernel

theorem step220011 : Forces 13 101 12 [1,4,0,7,11,8,6,3,0,0,10,2] [] Required := by
  refine priced 10005 [(435,p 0xcb2625031271693094944a4844718838c2),(435,p 0x196494a04a4e2c418820c2),(1304,p 0x5294)] ?_
  decide +kernel

theorem step220012 : Forces 13 101 12 [1,4,0,7,0,8,6,3,11,0,10,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step383895 : Forces 13 101 14 [1,4,0,7,0,8,6,3,0,11,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step383896 : Forces 13 101 14 [1,4,13,7,0,8,6,3,0,11,10,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step383897 : Forces 13 101 14 [1,4,0,7,13,8,6,3,0,11,10,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step383898 : Forces 13 101 14 [1,4,0,7,0,8,6,3,13,11,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step313242 : Forces 13 101 13 [1,4,0,7,0,8,6,3,0,11,10,2] [] Required := by
  refine splitGap ?_ step383895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383896⟩, True.intro⟩, step383897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220013 : Forces 13 101 12 [1,4,0,7,0,8,6,3,0,11,10,2] [] Required := by
  refine advance 10 12 ?_ step313242
  decide +kernel

theorem step142073 : Forces 13 101 11 [1,4,0,7,0,8,6,3,0,0,10,2] [] Required := by
  refine splitGap ?_ step220009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220010⟩, True.intro⟩, step220011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220012⟩, step220013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81419 : Forces 13 101 10 [1,4,0,7,0,8,6,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step142068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142069⟩, True.intro⟩, step142070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142071⟩, step142072⟩, step142073⟩, True.intro⟩
  decide +kernel

theorem step38865 : Forces 13 101 9 [1,4,0,7,0,8,6,3,0,0,0,2] [] Required := by
  refine advance 6 8 ?_ step81419
  decide +kernel

theorem step38866 : Forces 13 101 9 [1,4,0,7,0,0,6,3,8,0,0,2] [] Required := by
  refine priced 25 [(1,p 0x659314918a40c51caa6414834518828c2),(1,p 0x659314914a40a51c9a239482c518828c2),(1,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step142074 : Forces 13 101 11 [1,4,0,7,0,0,6,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step142075 : Forces 13 101 11 [1,4,10,7,0,0,6,3,0,8,0,2] [] Required := by
  refine priced 5 [(1,p 0xc98b51529281293913c52902946)] ?_
  decide +kernel

theorem step220014 : Forces 13 101 12 [1,4,0,7,10,0,6,3,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step220015 : Forces 13 101 12 [1,4,11,7,10,0,6,3,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step220016 : Forces 13 101 12 [1,4,0,7,10,11,6,3,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step220017 : Forces 13 101 12 [1,4,0,7,10,0,6,3,11,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step313243 : Forces 13 101 13 [1,4,0,7,10,0,6,3,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313244 : Forces 13 101 13 [1,4,12,7,10,0,6,3,0,8,11,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step313245 : Forces 13 101 13 [1,4,0,7,10,12,6,3,0,8,11,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step313246 : Forces 13 101 13 [1,4,0,7,10,0,6,3,12,8,11,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step220018 : Forces 13 101 12 [1,4,0,7,10,0,6,3,0,8,11,2] [] Required := by
  refine splitGap ?_ step313243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313244⟩, True.intro⟩, True.intro⟩, step313245⟩, True.intro⟩, True.intro⟩, step313246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142076 : Forces 13 101 11 [1,4,0,7,10,0,6,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step220014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220015⟩, True.intro⟩, True.intro⟩, step220016⟩, True.intro⟩, True.intro⟩, step220017⟩, True.intro⟩, step220018⟩, True.intro⟩
  decide +kernel

theorem step220019 : Forces 13 101 12 [1,4,0,7,0,10,6,3,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step220020 : Forces 13 101 12 [1,4,11,7,0,10,6,3,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step220021 : Forces 13 101 12 [1,4,0,7,11,10,6,3,0,8,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step220022 : Forces 13 101 12 [1,4,0,7,0,10,6,3,11,8,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step220023 : Forces 13 101 12 [1,4,0,7,0,10,6,3,0,8,11,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step142077 : Forces 13 101 11 [1,4,0,7,0,10,6,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step220019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220020⟩, True.intro⟩, step220021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220022⟩, True.intro⟩, step220023⟩, True.intro⟩
  decide +kernel

theorem step142078 : Forces 13 101 11 [1,4,0,7,0,0,6,3,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step220024 : Forces 13 101 12 [1,4,0,7,0,0,6,3,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step220025 : Forces 13 101 12 [1,4,11,7,0,0,6,3,0,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step220026 : Forces 13 101 12 [1,4,0,7,11,0,6,3,0,8,10,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step220027 : Forces 13 101 12 [1,4,0,7,0,11,6,3,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step220028 : Forces 13 101 12 [1,4,0,7,0,0,6,3,11,8,10,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step142079 : Forces 13 101 11 [1,4,0,7,0,0,6,3,0,8,10,2] [] Required := by
  refine splitGap ?_ step220024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220025⟩, True.intro⟩, step220026⟩, step220027⟩, True.intro⟩, True.intro⟩, step220028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81420 : Forces 13 101 10 [1,4,0,7,0,0,6,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step142074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142075⟩, True.intro⟩, step142076⟩, step142077⟩, True.intro⟩, True.intro⟩, step142078⟩, True.intro⟩, step142079⟩, True.intro⟩
  decide +kernel

theorem step38867 : Forces 13 101 9 [1,4,0,7,0,0,6,3,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step81420
  decide +kernel

theorem step220029 : Forces 13 101 12 [1,4,0,7,0,0,6,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step220030 : Forces 13 101 12 [1,4,11,7,0,0,6,3,0,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x32a92940949c89e2948),(1,p 0x32a92940949c8962948),(1,p 0x32992940949c8962948)] ?_
  decide +kernel

theorem step313247 : Forces 13 101 13 [1,4,0,7,11,0,6,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383899 : Forces 13 101 14 [1,4,12,7,11,0,6,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383900 : Forces 13 101 14 [1,4,12,7,11,13,6,3,0,0,8,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step383901 : Forces 13 101 14 [1,4,12,7,11,0,6,3,13,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step383902 : Forces 13 101 14 [1,4,12,7,11,0,6,3,0,13,8,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step313248 : Forces 13 101 13 [1,4,12,7,11,0,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step383899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383900⟩, True.intro⟩, True.intro⟩, step383901⟩, step383902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313249 : Forces 13 101 13 [1,4,0,7,11,12,6,3,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step383903 : Forces 13 101 14 [1,4,0,7,11,0,6,3,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step383904 : Forces 13 101 14 [1,4,13,7,11,0,6,3,12,0,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step383905 : Forces 13 101 14 [1,4,0,7,11,13,6,3,12,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step383906 : Forces 13 101 14 [1,4,0,7,11,0,6,3,12,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step313250 : Forces 13 101 13 [1,4,0,7,11,0,6,3,12,0,8,2] [] Required := by
  refine splitGap ?_ step383903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383904⟩, True.intro⟩, True.intro⟩, step383905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383907 : Forces 13 101 14 [1,4,0,7,11,0,6,3,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383908 : Forces 13 101 14 [1,4,13,7,11,0,6,3,0,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step383909 : Forces 13 101 14 [1,4,0,7,11,13,6,3,0,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step383910 : Forces 13 101 14 [1,4,0,7,11,0,6,3,13,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step313251 : Forces 13 101 13 [1,4,0,7,11,0,6,3,0,12,8,2] [] Required := by
  refine splitGap ?_ step383907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383908⟩, True.intro⟩, True.intro⟩, step383909⟩, True.intro⟩, True.intro⟩, step383910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220031 : Forces 13 101 12 [1,4,0,7,11,0,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step313247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313248⟩, True.intro⟩, True.intro⟩, step313249⟩, True.intro⟩, True.intro⟩, step313250⟩, step313251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313252 : Forces 13 101 13 [1,4,0,7,0,11,6,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step313253 : Forces 13 101 13 [1,4,12,7,0,11,6,3,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step383911 : Forces 13 101 14 [1,4,0,7,12,11,6,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383912 : Forces 13 101 14 [1,4,13,7,12,11,6,3,0,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step383913 : Forces 13 101 14 [1,4,0,7,12,11,6,3,13,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step383914 : Forces 13 101 14 [1,4,0,7,12,11,6,3,0,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step313254 : Forces 13 101 13 [1,4,0,7,12,11,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step383911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383913⟩, step383914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383915 : Forces 13 101 14 [1,4,0,7,0,11,6,3,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383916 : Forces 13 101 14 [1,4,13,7,0,11,6,3,12,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step383917 : Forces 13 101 14 [1,4,0,7,13,11,6,3,12,0,8,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step383918 : Forces 13 101 14 [1,4,0,7,0,11,6,3,12,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step313255 : Forces 13 101 13 [1,4,0,7,0,11,6,3,12,0,8,2] [] Required := by
  refine splitGap ?_ step383915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383916⟩, True.intro⟩, step383917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313256 : Forces 13 101 13 [1,4,0,7,0,11,6,3,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step220032 : Forces 13 101 12 [1,4,0,7,0,11,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step313252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313253⟩, True.intro⟩, step313254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313255⟩, step313256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313257 : Forces 13 101 13 [1,4,0,7,0,0,6,3,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step313258 : Forces 13 101 13 [1,4,12,7,0,0,6,3,11,0,8,2] [] Required := by
  refine priced 3 [(1,p 0xc5288962948)] ?_
  decide +kernel

theorem step383919 : Forces 13 101 14 [1,4,0,7,12,0,6,3,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step383920 : Forces 13 101 14 [1,4,13,7,12,0,6,3,11,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step383921 : Forces 13 101 14 [1,4,0,7,12,13,6,3,11,0,8,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step383922 : Forces 13 101 14 [1,4,0,7,12,0,6,3,11,13,8,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step313259 : Forces 13 101 13 [1,4,0,7,12,0,6,3,11,0,8,2] [] Required := by
  refine splitGap ?_ step383919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383920⟩, True.intro⟩, True.intro⟩, step383921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383923 : Forces 13 101 14 [1,4,0,7,0,12,6,3,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383924 : Forces 13 101 14 [1,4,13,7,0,12,6,3,11,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step383925 : Forces 13 101 14 [1,4,0,7,13,12,6,3,11,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step383926 : Forces 13 101 14 [1,4,0,7,0,12,6,3,11,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step313260 : Forces 13 101 13 [1,4,0,7,0,12,6,3,11,0,8,2] [] Required := by
  refine splitGap ?_ step383923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383924⟩, True.intro⟩, step383925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313261 : Forces 13 101 13 [1,4,0,7,0,0,6,3,11,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step220033 : Forces 13 101 12 [1,4,0,7,0,0,6,3,11,0,8,2] [] Required := by
  refine splitGap ?_ step313257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313258⟩, True.intro⟩, step313259⟩, step313260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313262 : Forces 13 101 13 [1,4,0,7,0,0,6,3,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step313263 : Forces 13 101 13 [1,4,12,7,0,0,6,3,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step313264 : Forces 13 101 13 [1,4,0,7,12,0,6,3,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step313265 : Forces 13 101 13 [1,4,0,7,0,12,6,3,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step313266 : Forces 13 101 13 [1,4,0,7,0,0,6,3,12,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step220034 : Forces 13 101 12 [1,4,0,7,0,0,6,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step313262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313263⟩, True.intro⟩, step313264⟩, step313265⟩, True.intro⟩, True.intro⟩, step313266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142080 : Forces 13 101 11 [1,4,0,7,0,0,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step220029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220030⟩, True.intro⟩, step220031⟩, step220032⟩, True.intro⟩, True.intro⟩, step220033⟩, step220034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81421 : Forces 13 101 10 [1,4,0,7,0,0,6,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142080
  decide +kernel

theorem step38868 : Forces 13 101 9 [1,4,0,7,0,0,6,3,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step81421
  decide +kernel

theorem step17436 : Forces 13 101 8 [1,4,0,7,0,0,6,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38863⟩, True.intro⟩, step38864⟩, step38865⟩, True.intro⟩, True.intro⟩, step38866⟩, step38867⟩, step38868⟩, True.intro⟩
  decide +kernel

end Pure13L101
