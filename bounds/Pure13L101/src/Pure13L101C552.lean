import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62817 : Forces 13 101 10 [1,3,0,0,8,6,0,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step62818 : Forces 13 101 10 [1,3,9,0,8,6,0,0,0,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step116172 : Forces 13 101 11 [1,3,0,9,8,6,0,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step116173 : Forces 13 101 11 [1,3,10,9,8,6,0,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step184953 : Forces 13 101 12 [1,3,0,9,8,6,10,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184954 : Forces 13 101 12 [1,3,11,9,8,6,10,0,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step272970 : Forces 13 101 13 [1,3,0,9,8,6,10,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272971 : Forces 13 101 13 [1,3,12,9,8,6,10,11,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step272972 : Forces 13 101 13 [1,3,0,9,8,6,10,11,12,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step272973 : Forces 13 101 13 [1,3,0,9,8,6,10,11,0,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184955 : Forces 13 101 12 [1,3,0,9,8,6,10,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step272970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272972⟩, step272973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272974 : Forces 13 101 13 [1,3,0,9,8,6,10,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272975 : Forces 13 101 13 [1,3,12,9,8,6,10,0,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step272976 : Forces 13 101 13 [1,3,0,9,8,6,10,12,11,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step272977 : Forces 13 101 13 [1,3,0,9,8,6,10,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184956 : Forces 13 101 12 [1,3,0,9,8,6,10,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step272974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272976⟩, True.intro⟩, step272977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184957 : Forces 13 101 12 [1,3,0,9,8,6,10,0,0,11,2,5] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step116174 : Forces 13 101 11 [1,3,0,9,8,6,10,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184955⟩, step184956⟩, step184957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184958 : Forces 13 101 12 [1,3,0,9,8,6,0,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184959 : Forces 13 101 12 [1,3,11,9,8,6,0,10,0,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step184960 : Forces 13 101 12 [1,3,0,9,8,6,11,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step272978 : Forces 13 101 13 [1,3,0,9,8,6,0,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272979 : Forces 13 101 13 [1,3,12,9,8,6,0,10,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step360122 : Forces 13 101 14 [1,3,0,9,8,6,12,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360123 : Forces 13 101 14 [1,3,13,9,8,6,12,10,11,0,2,5] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step360124 : Forces 13 101 14 [1,3,0,9,8,6,12,10,11,13,2,5] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step272980 : Forces 13 101 13 [1,3,0,9,8,6,12,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step360122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272981 : Forces 13 101 13 [1,3,0,9,8,6,0,10,11,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184961 : Forces 13 101 12 [1,3,0,9,8,6,0,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step272978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272980⟩, True.intro⟩, True.intro⟩, step272981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272982 : Forces 13 101 13 [1,3,0,9,8,6,0,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step272983 : Forces 13 101 13 [1,3,12,9,8,6,0,10,0,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step272984 : Forces 13 101 13 [1,3,0,9,8,6,12,10,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step272985 : Forces 13 101 13 [1,3,0,9,8,6,0,10,12,11,2,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step184962 : Forces 13 101 12 [1,3,0,9,8,6,0,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step272982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272984⟩, True.intro⟩, step272985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116175 : Forces 13 101 11 [1,3,0,9,8,6,0,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184960⟩, True.intro⟩, step184961⟩, step184962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184963 : Forces 13 101 12 [1,3,0,9,8,6,0,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184964 : Forces 13 101 12 [1,3,11,9,8,6,0,0,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step184965 : Forces 13 101 12 [1,3,0,9,8,6,11,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step272986 : Forces 13 101 13 [1,3,0,9,8,6,0,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272987 : Forces 13 101 13 [1,3,12,9,8,6,0,11,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step272988 : Forces 13 101 13 [1,3,0,9,8,6,12,11,10,0,2,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step272989 : Forces 13 101 13 [1,3,0,9,8,6,0,11,10,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184966 : Forces 13 101 12 [1,3,0,9,8,6,0,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step272986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272988⟩, True.intro⟩, True.intro⟩, step272989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184967 : Forces 13 101 12 [1,3,0,9,8,6,0,0,10,11,2,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step116176 : Forces 13 101 11 [1,3,0,9,8,6,0,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184965⟩, step184966⟩, True.intro⟩, step184967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116177 : Forces 13 101 11 [1,3,0,9,8,6,0,0,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step62819 : Forces 13 101 10 [1,3,0,9,8,6,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116174⟩, step116175⟩, step116176⟩, step116177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116178 : Forces 13 101 11 [1,3,0,0,8,6,9,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step116179 : Forces 13 101 11 [1,3,10,0,8,6,9,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step184968 : Forces 13 101 12 [1,3,0,10,8,6,9,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184969 : Forces 13 101 12 [1,3,11,10,8,6,9,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step272990 : Forces 13 101 13 [1,3,0,10,8,6,9,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272991 : Forces 13 101 13 [1,3,12,10,8,6,9,11,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step272992 : Forces 13 101 13 [1,3,0,10,8,6,9,11,12,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step272993 : Forces 13 101 13 [1,3,0,10,8,6,9,11,0,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184970 : Forces 13 101 12 [1,3,0,10,8,6,9,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step272990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272992⟩, step272993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272994 : Forces 13 101 13 [1,3,0,10,8,6,9,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272995 : Forces 13 101 13 [1,3,12,10,8,6,9,0,11,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step272996 : Forces 13 101 13 [1,3,0,10,8,6,9,12,11,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step272997 : Forces 13 101 13 [1,3,0,10,8,6,9,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184971 : Forces 13 101 12 [1,3,0,10,8,6,9,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step272994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272996⟩, True.intro⟩, step272997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184972 : Forces 13 101 12 [1,3,0,10,8,6,9,0,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116180 : Forces 13 101 11 [1,3,0,10,8,6,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184970⟩, step184971⟩, step184972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184973 : Forces 13 101 12 [1,3,0,0,8,6,9,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step184974 : Forces 13 101 12 [1,3,11,0,8,6,9,10,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step184975 : Forces 13 101 12 [1,3,0,11,8,6,9,10,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step272998 : Forces 13 101 13 [1,3,0,0,8,6,9,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step272999 : Forces 13 101 13 [1,3,12,0,8,6,9,10,11,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step360125 : Forces 13 101 14 [1,3,0,12,8,6,9,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360126 : Forces 13 101 14 [1,3,13,12,8,6,9,10,11,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step360127 : Forces 13 101 14 [1,3,0,12,8,6,9,10,11,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step273000 : Forces 13 101 13 [1,3,0,12,8,6,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step360125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273001 : Forces 13 101 13 [1,3,0,0,8,6,9,10,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184976 : Forces 13 101 12 [1,3,0,0,8,6,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step272998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272999⟩, step273000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184977 : Forces 13 101 12 [1,3,0,0,8,6,9,10,0,11,2,5] [] Required := by
  refine priced 10001 [(1667,p 0xb92940d1c318818c2),(1666,p 0x12948b1c318818c2),(1667,p 0x94a42108)] ?_
  decide +kernel

theorem step116181 : Forces 13 101 11 [1,3,0,0,8,6,9,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184974⟩, step184975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184976⟩, step184977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184978 : Forces 13 101 12 [1,3,0,0,8,6,9,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step184979 : Forces 13 101 12 [1,3,11,0,8,6,9,0,10,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273002 : Forces 13 101 13 [1,3,0,11,8,6,9,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273003 : Forces 13 101 13 [1,3,12,11,8,6,9,0,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step360128 : Forces 13 101 14 [1,3,0,11,8,6,9,12,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360129 : Forces 13 101 14 [1,3,13,11,8,6,9,12,10,0,2,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step360130 : Forces 13 101 14 [1,3,0,11,8,6,9,12,10,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step273004 : Forces 13 101 13 [1,3,0,11,8,6,9,12,10,0,2,5] [] Required := by
  refine splitGap ?_ step360128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273005 : Forces 13 101 13 [1,3,0,11,8,6,9,0,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step184980 : Forces 13 101 12 [1,3,0,11,8,6,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step273002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273004⟩, True.intro⟩, step273005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273006 : Forces 13 101 13 [1,3,0,0,8,6,9,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273007 : Forces 13 101 13 [1,3,12,0,8,6,9,11,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273008 : Forces 13 101 13 [1,3,0,12,8,6,9,11,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step273009 : Forces 13 101 13 [1,3,0,0,8,6,9,11,10,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184981 : Forces 13 101 12 [1,3,0,0,8,6,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step273006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273007⟩, step273008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184982 : Forces 13 101 12 [1,3,0,0,8,6,9,0,10,11,2,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step116182 : Forces 13 101 11 [1,3,0,0,8,6,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184979⟩, step184980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184981⟩, True.intro⟩, step184982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116183 : Forces 13 101 11 [1,3,0,0,8,6,9,0,0,10,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step62820 : Forces 13 101 10 [1,3,0,0,8,6,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116179⟩, step116180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116181⟩, step116182⟩, step116183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116184 : Forces 13 101 11 [1,3,0,0,8,6,0,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step116185 : Forces 13 101 11 [1,3,10,0,8,6,0,9,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step184983 : Forces 13 101 12 [1,3,0,10,8,6,0,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184984 : Forces 13 101 12 [1,3,11,10,8,6,0,9,0,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step273010 : Forces 13 101 13 [1,3,0,10,8,6,11,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273011 : Forces 13 101 13 [1,3,12,10,8,6,11,9,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step360131 : Forces 13 101 14 [1,3,0,10,8,6,11,9,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360132 : Forces 13 101 14 [1,3,13,10,8,6,11,9,12,0,2,5] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step360133 : Forces 13 101 14 [1,3,0,10,8,6,11,9,12,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step273012 : Forces 13 101 13 [1,3,0,10,8,6,11,9,12,0,2,5] [] Required := by
  refine splitGap ?_ step360131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273013 : Forces 13 101 13 [1,3,0,10,8,6,11,9,0,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184985 : Forces 13 101 12 [1,3,0,10,8,6,11,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step273010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273012⟩, step273013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273014 : Forces 13 101 13 [1,3,0,10,8,6,0,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step273015 : Forces 13 101 13 [1,3,12,10,8,6,0,9,11,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step273016 : Forces 13 101 13 [1,3,0,10,8,6,12,9,11,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step273017 : Forces 13 101 13 [1,3,0,10,8,6,0,9,11,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184986 : Forces 13 101 12 [1,3,0,10,8,6,0,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step273014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273016⟩, True.intro⟩, True.intro⟩, step273017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184987 : Forces 13 101 12 [1,3,0,10,8,6,0,9,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116186 : Forces 13 101 11 [1,3,0,10,8,6,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184985⟩, True.intro⟩, step184986⟩, step184987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184988 : Forces 13 101 12 [1,3,0,0,8,6,10,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step184989 : Forces 13 101 12 [1,3,11,0,8,6,10,9,0,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step184990 : Forces 13 101 12 [1,3,0,11,8,6,10,9,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step273018 : Forces 13 101 13 [1,3,0,0,8,6,10,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273019 : Forces 13 101 13 [1,3,12,0,8,6,10,9,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273020 : Forces 13 101 13 [1,3,0,12,8,6,10,9,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273021 : Forces 13 101 13 [1,3,0,0,8,6,10,9,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184991 : Forces 13 101 12 [1,3,0,0,8,6,10,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step273018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273019⟩, step273020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273022 : Forces 13 101 13 [1,3,0,0,8,6,10,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step273023 : Forces 13 101 13 [1,3,12,0,8,6,10,9,0,11,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step434596 : Forces 13 101 16 [1,3,0,12,8,6,10,9,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434597 : Forces 13 101 16 [1,3,15,12,8,6,10,9,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434598 : Forces 13 101 16 [1,3,0,12,8,6,10,9,15,11,2,5] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step409556 : Forces 13 101 15 [1,3,0,12,8,6,10,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step434596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360134 : Forces 13 101 14 [1,3,0,12,8,6,10,9,0,11,2,5] [] Required := by
  refine advance 4 6 ?_ step409556
  decide +kernel

theorem step273024 : Forces 13 101 13 [1,3,0,12,8,6,10,9,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360134
  decide +kernel

theorem step273025 : Forces 13 101 13 [1,3,0,0,8,6,10,9,12,11,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step184992 : Forces 13 101 12 [1,3,0,0,8,6,10,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step273022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273023⟩, step273024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116187 : Forces 13 101 11 [1,3,0,0,8,6,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184989⟩, step184990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184991⟩, step184992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184993 : Forces 13 101 12 [1,3,0,0,8,6,0,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step184994 : Forces 13 101 12 [1,3,11,0,8,6,0,9,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step184995 : Forces 13 101 12 [1,3,0,11,8,6,0,9,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step273026 : Forces 13 101 13 [1,3,0,0,8,6,11,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360135 : Forces 13 101 14 [1,3,12,0,8,6,11,9,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360136 : Forces 13 101 14 [1,3,12,13,8,6,11,9,10,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step360137 : Forces 13 101 14 [1,3,12,0,8,6,11,9,10,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step273027 : Forces 13 101 13 [1,3,12,0,8,6,11,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step360135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273028 : Forces 13 101 13 [1,3,0,12,8,6,11,9,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step273029 : Forces 13 101 13 [1,3,0,0,8,6,11,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184996 : Forces 13 101 12 [1,3,0,0,8,6,11,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step273026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273027⟩, step273028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273030 : Forces 13 101 13 [1,3,0,0,8,6,0,9,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step273031 : Forces 13 101 13 [1,3,12,0,8,6,0,9,10,11,2,5] [] Required := by
  refine priced 2 [(1,p 0x839c2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step434599 : Forces 13 101 16 [1,3,0,12,8,6,0,9,10,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step434600 : Forces 13 101 16 [1,3,15,12,8,6,0,9,10,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434601 : Forces 13 101 16 [1,3,0,12,8,6,15,9,10,11,2,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step409557 : Forces 13 101 15 [1,3,0,12,8,6,0,9,10,11,2,5] [] Required := by
  refine splitGap ?_ step434599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360138 : Forces 13 101 14 [1,3,0,12,8,6,0,9,10,11,2,5] [] Required := by
  refine advance 4 6 ?_ step409557
  decide +kernel

theorem step273032 : Forces 13 101 13 [1,3,0,12,8,6,0,9,10,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360138
  decide +kernel

theorem step273033 : Forces 13 101 13 [1,3,0,0,8,6,12,9,10,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step184997 : Forces 13 101 12 [1,3,0,0,8,6,0,9,10,11,2,5] [] Required := by
  refine splitGap ?_ step273030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273031⟩, step273032⟩, True.intro⟩, True.intro⟩, step273033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116188 : Forces 13 101 11 [1,3,0,0,8,6,0,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step184993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184994⟩, step184995⟩, True.intro⟩, True.intro⟩, step184996⟩, True.intro⟩, True.intro⟩, step184997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184998 : Forces 13 101 12 [1,3,0,0,8,6,0,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step184999 : Forces 13 101 12 [1,3,11,0,8,6,0,9,0,10,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step360139 : Forces 13 101 14 [1,3,0,11,8,6,0,9,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360140 : Forces 13 101 14 [1,3,13,11,8,6,0,9,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step360141 : Forces 13 101 14 [1,3,0,11,8,6,13,9,0,10,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step360142 : Forces 13 101 14 [1,3,0,11,8,6,0,9,13,10,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step273034 : Forces 13 101 13 [1,3,0,11,8,6,0,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step360139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360141⟩, True.intro⟩, step360142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185000 : Forces 13 101 12 [1,3,0,11,8,6,0,9,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273034
  decide +kernel

theorem step185001 : Forces 13 101 12 [1,3,0,0,8,6,11,9,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step360143 : Forces 13 101 14 [1,3,0,0,8,6,0,9,11,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step360144 : Forces 13 101 14 [1,3,13,0,8,6,0,9,11,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step360145 : Forces 13 101 14 [1,3,0,13,8,6,0,9,11,10,2,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step360146 : Forces 13 101 14 [1,3,0,0,8,6,13,9,11,10,2,5] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step273035 : Forces 13 101 13 [1,3,0,0,8,6,0,9,11,10,2,5] [] Required := by
  refine splitGap ?_ step360143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360144⟩, step360145⟩, True.intro⟩, True.intro⟩, step360146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185002 : Forces 13 101 12 [1,3,0,0,8,6,0,9,11,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273035
  decide +kernel

theorem step116189 : Forces 13 101 11 [1,3,0,0,8,6,0,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step184998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184999⟩, step185000⟩, True.intro⟩, True.intro⟩, step185001⟩, True.intro⟩, step185002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62821 : Forces 13 101 10 [1,3,0,0,8,6,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step116184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116185⟩, step116186⟩, True.intro⟩, True.intro⟩, step116187⟩, True.intro⟩, step116188⟩, step116189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116190 : Forces 13 101 11 [1,3,0,0,8,6,0,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step116191 : Forces 13 101 11 [1,3,10,0,8,6,0,0,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step185003 : Forces 13 101 12 [1,3,0,10,8,6,0,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step185004 : Forces 13 101 12 [1,3,11,10,8,6,0,0,9,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step273036 : Forces 13 101 13 [1,3,0,10,8,6,11,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273037 : Forces 13 101 13 [1,3,12,10,8,6,11,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step360147 : Forces 13 101 14 [1,3,0,10,8,6,11,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360148 : Forces 13 101 14 [1,3,13,10,8,6,11,12,9,0,2,5] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step360149 : Forces 13 101 14 [1,3,0,10,8,6,11,12,9,13,2,5] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step273038 : Forces 13 101 13 [1,3,0,10,8,6,11,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step360147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273039 : Forces 13 101 13 [1,3,0,10,8,6,11,0,9,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step185005 : Forces 13 101 12 [1,3,0,10,8,6,11,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step273036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273038⟩, True.intro⟩, step273039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273040 : Forces 13 101 13 [1,3,0,10,8,6,0,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step273041 : Forces 13 101 13 [1,3,12,10,8,6,0,11,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step273042 : Forces 13 101 13 [1,3,0,10,8,6,12,11,9,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step273043 : Forces 13 101 13 [1,3,0,10,8,6,0,11,9,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step185006 : Forces 13 101 12 [1,3,0,10,8,6,0,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step273040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273042⟩, True.intro⟩, True.intro⟩, step273043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185007 : Forces 13 101 12 [1,3,0,10,8,6,0,0,9,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116192 : Forces 13 101 11 [1,3,0,10,8,6,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step185003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185005⟩, step185006⟩, True.intro⟩, step185007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185008 : Forces 13 101 12 [1,3,0,0,8,6,10,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step185009 : Forces 13 101 12 [1,3,11,0,8,6,10,0,9,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step273044 : Forces 13 101 13 [1,3,0,11,8,6,10,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273045 : Forces 13 101 13 [1,3,12,11,8,6,10,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step360150 : Forces 13 101 14 [1,3,0,11,8,6,10,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360151 : Forces 13 101 14 [1,3,13,11,8,6,10,12,9,0,2,5] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step360152 : Forces 13 101 14 [1,3,0,11,8,6,10,12,9,13,2,5] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step273046 : Forces 13 101 13 [1,3,0,11,8,6,10,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step360150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273047 : Forces 13 101 13 [1,3,0,11,8,6,10,0,9,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185010 : Forces 13 101 12 [1,3,0,11,8,6,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step273044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273046⟩, True.intro⟩, step273047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273048 : Forces 13 101 13 [1,3,0,0,8,6,10,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273049 : Forces 13 101 13 [1,3,12,0,8,6,10,11,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273050 : Forces 13 101 13 [1,3,0,12,8,6,10,11,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273051 : Forces 13 101 13 [1,3,0,0,8,6,10,11,9,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step185011 : Forces 13 101 12 [1,3,0,0,8,6,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step273048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273049⟩, step273050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185012 : Forces 13 101 12 [1,3,0,0,8,6,10,0,9,11,2,5] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step116193 : Forces 13 101 11 [1,3,0,0,8,6,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step185008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185009⟩, step185010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185011⟩, True.intro⟩, step185012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185013 : Forces 13 101 12 [1,3,0,0,8,6,0,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step185014 : Forces 13 101 12 [1,3,11,0,8,6,0,10,9,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step185015 : Forces 13 101 12 [1,3,0,11,8,6,0,10,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step273052 : Forces 13 101 13 [1,3,0,0,8,6,11,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360153 : Forces 13 101 14 [1,3,12,0,8,6,11,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360154 : Forces 13 101 14 [1,3,12,13,8,6,11,10,9,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step360155 : Forces 13 101 14 [1,3,12,0,8,6,11,10,9,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step273053 : Forces 13 101 13 [1,3,12,0,8,6,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step360153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360156 : Forces 13 101 14 [1,3,0,12,8,6,11,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360157 : Forces 13 101 14 [1,3,13,12,8,6,11,10,9,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step360158 : Forces 13 101 14 [1,3,0,12,8,6,11,10,9,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step273054 : Forces 13 101 13 [1,3,0,12,8,6,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step360156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273055 : Forces 13 101 13 [1,3,0,0,8,6,11,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185016 : Forces 13 101 12 [1,3,0,0,8,6,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step273052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273053⟩, step273054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273056 : Forces 13 101 13 [1,3,0,0,8,6,0,10,9,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step273057 : Forces 13 101 13 [1,3,12,0,8,6,0,10,9,11,2,5] [] Required := by
  refine priced 2 [(1,p 0x839c2908)] ?_
  decide +kernel

theorem step273058 : Forces 13 101 13 [1,3,0,12,8,6,0,10,9,11,2,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step273059 : Forces 13 101 13 [1,3,0,0,8,6,12,10,9,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step185017 : Forces 13 101 12 [1,3,0,0,8,6,0,10,9,11,2,5] [] Required := by
  refine splitGap ?_ step273056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273057⟩, step273058⟩, True.intro⟩, True.intro⟩, step273059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116194 : Forces 13 101 11 [1,3,0,0,8,6,0,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step185013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185014⟩, step185015⟩, True.intro⟩, True.intro⟩, step185016⟩, True.intro⟩, True.intro⟩, step185017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116195 : Forces 13 101 11 [1,3,0,0,8,6,0,0,9,10,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] ?_
  decide +kernel

theorem step62822 : Forces 13 101 10 [1,3,0,0,8,6,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step116190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116191⟩, step116192⟩, True.intro⟩, True.intro⟩, step116193⟩, step116194⟩, True.intro⟩, step116195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62823 : Forces 13 101 10 [1,3,0,0,8,6,0,0,0,9,2,5] [] Required := by
  refine priced 1 [(1,p 0x4d11ce71218c6)] ?_
  decide +kernel

theorem step29511 : Forces 13 101 9 [1,3,0,0,8,6,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step62817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62818⟩, step62819⟩, True.intro⟩, True.intro⟩, step62820⟩, step62821⟩, step62822⟩, step62823⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
