import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62810 : Forces 13 101 10 [1,3,0,8,0,6,0,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62811 : Forces 13 101 10 [1,3,9,8,0,6,0,0,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step116142 : Forces 13 101 11 [1,3,0,8,9,6,0,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step116143 : Forces 13 101 11 [1,3,10,8,9,6,0,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step184882 : Forces 13 101 12 [1,3,0,8,9,6,10,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184883 : Forces 13 101 12 [1,3,11,8,9,6,10,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step272867 : Forces 13 101 13 [1,3,0,8,9,6,10,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272868 : Forces 13 101 13 [1,3,12,8,9,6,10,11,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step272869 : Forces 13 101 13 [1,3,0,8,9,6,10,11,12,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step360051 : Forces 13 101 14 [1,3,0,8,9,6,10,11,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step360052 : Forces 13 101 14 [1,3,13,8,9,6,10,11,0,12,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step360053 : Forces 13 101 14 [1,3,0,8,9,6,10,11,13,12,2,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step272870 : Forces 13 101 13 [1,3,0,8,9,6,10,11,0,12,2,5] [] Required := by
  refine splitGap ?_ step360051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184884 : Forces 13 101 12 [1,3,0,8,9,6,10,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step272867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272869⟩, step272870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272871 : Forces 13 101 13 [1,3,0,8,9,6,10,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272872 : Forces 13 101 13 [1,3,12,8,9,6,10,0,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step272873 : Forces 13 101 13 [1,3,0,8,9,6,10,12,11,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step272874 : Forces 13 101 13 [1,3,0,8,9,6,10,0,11,12,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step184885 : Forces 13 101 12 [1,3,0,8,9,6,10,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step272871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272873⟩, True.intro⟩, step272874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272875 : Forces 13 101 13 [1,3,0,8,9,6,10,0,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step272876 : Forces 13 101 13 [1,3,12,8,9,6,10,0,0,11,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step409538 : Forces 13 101 15 [1,3,0,8,9,6,10,12,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409539 : Forces 13 101 15 [1,3,14,8,9,6,10,12,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409540 : Forces 13 101 15 [1,3,0,8,9,6,10,12,14,11,2,5] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step360054 : Forces 13 101 14 [1,3,0,8,9,6,10,12,0,11,2,5] [] Required := by
  refine splitGap ?_ step409538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272877 : Forces 13 101 13 [1,3,0,8,9,6,10,12,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360054
  decide +kernel

theorem step272878 : Forces 13 101 13 [1,3,0,8,9,6,10,0,12,11,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step184886 : Forces 13 101 12 [1,3,0,8,9,6,10,0,0,11,2,5] [] Required := by
  refine splitGap ?_ step272875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272877⟩, step272878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116144 : Forces 13 101 11 [1,3,0,8,9,6,10,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184884⟩, step184885⟩, step184886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184887 : Forces 13 101 12 [1,3,0,8,9,6,0,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184888 : Forces 13 101 12 [1,3,11,8,9,6,0,10,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step184889 : Forces 13 101 12 [1,3,0,8,9,6,11,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step272879 : Forces 13 101 13 [1,3,0,8,9,6,0,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272880 : Forces 13 101 13 [1,3,12,8,9,6,0,10,11,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step360055 : Forces 13 101 14 [1,3,0,8,9,6,12,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360056 : Forces 13 101 14 [1,3,13,8,9,6,12,10,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step360057 : Forces 13 101 14 [1,3,0,8,9,6,12,10,11,13,2,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step272881 : Forces 13 101 13 [1,3,0,8,9,6,12,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step360055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272882 : Forces 13 101 13 [1,3,0,8,9,6,0,10,11,12,2,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step184890 : Forces 13 101 12 [1,3,0,8,9,6,0,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step272879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272881⟩, True.intro⟩, True.intro⟩, step272882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272883 : Forces 13 101 13 [1,3,0,8,9,6,0,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step272884 : Forces 13 101 13 [1,3,12,8,9,6,0,10,0,11,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step272885 : Forces 13 101 13 [1,3,0,8,9,6,12,10,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step272886 : Forces 13 101 13 [1,3,0,8,9,6,0,10,12,11,2,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step184891 : Forces 13 101 12 [1,3,0,8,9,6,0,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step272883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272885⟩, True.intro⟩, step272886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116145 : Forces 13 101 11 [1,3,0,8,9,6,0,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184889⟩, True.intro⟩, step184890⟩, step184891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184892 : Forces 13 101 12 [1,3,0,8,9,6,0,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184893 : Forces 13 101 12 [1,3,11,8,9,6,0,0,10,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step184894 : Forces 13 101 12 [1,3,0,8,9,6,11,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step272887 : Forces 13 101 13 [1,3,0,8,9,6,0,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272888 : Forces 13 101 13 [1,3,12,8,9,6,0,11,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step272889 : Forces 13 101 13 [1,3,0,8,9,6,12,11,10,0,2,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step360058 : Forces 13 101 14 [1,3,0,8,9,6,0,11,10,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step360059 : Forces 13 101 14 [1,3,13,8,9,6,0,11,10,12,2,5] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step360060 : Forces 13 101 14 [1,3,0,8,9,6,13,11,10,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step272890 : Forces 13 101 13 [1,3,0,8,9,6,0,11,10,12,2,5] [] Required := by
  refine splitGap ?_ step360058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184895 : Forces 13 101 12 [1,3,0,8,9,6,0,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step272887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272889⟩, True.intro⟩, True.intro⟩, step272890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184896 : Forces 13 101 12 [1,3,0,8,9,6,0,0,10,11,2,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step116146 : Forces 13 101 11 [1,3,0,8,9,6,0,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184894⟩, step184895⟩, True.intro⟩, step184896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116147 : Forces 13 101 11 [1,3,0,8,9,6,0,0,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step62812 : Forces 13 101 10 [1,3,0,8,9,6,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116144⟩, step116145⟩, step116146⟩, step116147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116148 : Forces 13 101 11 [1,3,0,8,0,6,9,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step116149 : Forces 13 101 11 [1,3,10,8,0,6,9,0,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step184897 : Forces 13 101 12 [1,3,0,8,10,6,9,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184898 : Forces 13 101 12 [1,3,11,8,10,6,9,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step272891 : Forces 13 101 13 [1,3,0,8,10,6,9,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272892 : Forces 13 101 13 [1,3,12,8,10,6,9,11,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step360061 : Forces 13 101 14 [1,3,0,8,10,6,9,11,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360062 : Forces 13 101 14 [1,3,13,8,10,6,9,11,12,0,2,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step360063 : Forces 13 101 14 [1,3,0,8,10,6,9,11,12,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272893 : Forces 13 101 13 [1,3,0,8,10,6,9,11,12,0,2,5] [] Required := by
  refine splitGap ?_ step360061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360064 : Forces 13 101 14 [1,3,0,8,10,6,9,11,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step360065 : Forces 13 101 14 [1,3,13,8,10,6,9,11,0,12,2,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step360066 : Forces 13 101 14 [1,3,0,8,10,6,9,11,13,12,2,5] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step272894 : Forces 13 101 13 [1,3,0,8,10,6,9,11,0,12,2,5] [] Required := by
  refine splitGap ?_ step360064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184899 : Forces 13 101 12 [1,3,0,8,10,6,9,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step272891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272893⟩, step272894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272895 : Forces 13 101 13 [1,3,0,8,10,6,9,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272896 : Forces 13 101 13 [1,3,12,8,10,6,9,0,11,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step360067 : Forces 13 101 14 [1,3,0,8,10,6,9,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360068 : Forces 13 101 14 [1,3,13,8,10,6,9,12,11,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step360069 : Forces 13 101 14 [1,3,0,8,10,6,9,12,11,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step272897 : Forces 13 101 13 [1,3,0,8,10,6,9,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step360067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272898 : Forces 13 101 13 [1,3,0,8,10,6,9,0,11,12,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step184900 : Forces 13 101 12 [1,3,0,8,10,6,9,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step272895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272897⟩, True.intro⟩, step272898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184901 : Forces 13 101 12 [1,3,0,8,10,6,9,0,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116150 : Forces 13 101 11 [1,3,0,8,10,6,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184899⟩, step184900⟩, step184901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184902 : Forces 13 101 12 [1,3,0,8,0,6,9,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step184903 : Forces 13 101 12 [1,3,11,8,0,6,9,10,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step184904 : Forces 13 101 12 [1,3,0,8,11,6,9,10,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step272899 : Forces 13 101 13 [1,3,0,8,0,6,9,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272900 : Forces 13 101 13 [1,3,12,8,0,6,9,10,11,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step360070 : Forces 13 101 14 [1,3,0,8,12,6,9,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360071 : Forces 13 101 14 [1,3,13,8,12,6,9,10,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step360072 : Forces 13 101 14 [1,3,0,8,12,6,9,10,11,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step272901 : Forces 13 101 13 [1,3,0,8,12,6,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step360070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272902 : Forces 13 101 13 [1,3,0,8,0,6,9,10,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184905 : Forces 13 101 12 [1,3,0,8,0,6,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step272899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272900⟩, True.intro⟩, step272901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272903 : Forces 13 101 13 [1,3,0,8,0,6,9,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step272904 : Forces 13 101 13 [1,3,12,8,0,6,9,10,0,11,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step272905 : Forces 13 101 13 [1,3,0,8,12,6,9,10,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step272906 : Forces 13 101 13 [1,3,0,8,0,6,9,10,12,11,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step184906 : Forces 13 101 12 [1,3,0,8,0,6,9,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step272903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272904⟩, True.intro⟩, step272905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116151 : Forces 13 101 11 [1,3,0,8,0,6,9,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184903⟩, True.intro⟩, step184904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184905⟩, step184906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184907 : Forces 13 101 12 [1,3,0,8,0,6,9,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step184908 : Forces 13 101 12 [1,3,11,8,0,6,9,0,10,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step272907 : Forces 13 101 13 [1,3,0,8,11,6,9,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272908 : Forces 13 101 13 [1,3,12,8,11,6,9,0,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step360073 : Forces 13 101 14 [1,3,0,8,11,6,9,12,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360074 : Forces 13 101 14 [1,3,13,8,11,6,9,12,10,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step360075 : Forces 13 101 14 [1,3,0,8,11,6,9,12,10,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step272909 : Forces 13 101 13 [1,3,0,8,11,6,9,12,10,0,2,5] [] Required := by
  refine splitGap ?_ step360073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272910 : Forces 13 101 13 [1,3,0,8,11,6,9,0,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step184909 : Forces 13 101 12 [1,3,0,8,11,6,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step272907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272909⟩, True.intro⟩, step272910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272911 : Forces 13 101 13 [1,3,0,8,0,6,9,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272912 : Forces 13 101 13 [1,3,12,8,0,6,9,11,10,0,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step272913 : Forces 13 101 13 [1,3,0,8,12,6,9,11,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step360076 : Forces 13 101 14 [1,3,0,8,0,6,9,11,10,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step360077 : Forces 13 101 14 [1,3,13,8,0,6,9,11,10,12,2,5] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step360078 : Forces 13 101 14 [1,3,0,8,13,6,9,11,10,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step272914 : Forces 13 101 13 [1,3,0,8,0,6,9,11,10,12,2,5] [] Required := by
  refine splitGap ?_ step360076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360077⟩, True.intro⟩, step360078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184910 : Forces 13 101 12 [1,3,0,8,0,6,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step272911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272912⟩, True.intro⟩, step272913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272915 : Forces 13 101 13 [1,3,0,8,0,6,9,0,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step272916 : Forces 13 101 13 [1,3,12,8,0,6,9,0,10,11,2,5] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step272917 : Forces 13 101 13 [1,3,0,8,12,6,9,0,10,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step272918 : Forces 13 101 13 [1,3,0,8,0,6,9,12,10,11,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step184911 : Forces 13 101 12 [1,3,0,8,0,6,9,0,10,11,2,5] [] Required := by
  refine splitGap ?_ step272915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272916⟩, True.intro⟩, step272917⟩, True.intro⟩, True.intro⟩, step272918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116152 : Forces 13 101 11 [1,3,0,8,0,6,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184908⟩, True.intro⟩, step184909⟩, True.intro⟩, True.intro⟩, step184910⟩, True.intro⟩, step184911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184912 : Forces 13 101 12 [1,3,0,8,0,6,9,0,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step184913 : Forces 13 101 12 [1,3,11,8,0,6,9,0,0,10,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step184914 : Forces 13 101 12 [1,3,0,8,11,6,9,0,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step360079 : Forces 13 101 14 [1,3,0,8,0,6,9,11,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360080 : Forces 13 101 14 [1,3,13,8,0,6,9,11,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409541 : Forces 13 101 15 [1,3,0,8,13,6,9,11,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409542 : Forces 13 101 15 [1,3,14,8,13,6,9,11,0,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409543 : Forces 13 101 15 [1,3,0,8,13,6,9,11,14,10,2,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step360081 : Forces 13 101 14 [1,3,0,8,13,6,9,11,0,10,2,5] [] Required := by
  refine splitGap ?_ step409541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409544 : Forces 13 101 15 [1,3,0,8,0,6,9,11,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step409545 : Forces 13 101 15 [1,3,14,8,0,6,9,11,13,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409546 : Forces 13 101 15 [1,3,0,8,14,6,9,11,13,10,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step360082 : Forces 13 101 14 [1,3,0,8,0,6,9,11,13,10,2,5] [] Required := by
  refine splitGap ?_ step409544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409545⟩, True.intro⟩, step409546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272919 : Forces 13 101 13 [1,3,0,8,0,6,9,11,0,10,2,5] [] Required := by
  refine splitGap ?_ step360079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360080⟩, True.intro⟩, step360081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184915 : Forces 13 101 12 [1,3,0,8,0,6,9,11,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272919
  decide +kernel

theorem step360083 : Forces 13 101 14 [1,3,0,8,0,6,9,0,11,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step360084 : Forces 13 101 14 [1,3,13,8,0,6,9,0,11,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step360085 : Forces 13 101 14 [1,3,0,8,13,6,9,0,11,10,2,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step360086 : Forces 13 101 14 [1,3,0,8,0,6,9,13,11,10,2,5] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step272920 : Forces 13 101 13 [1,3,0,8,0,6,9,0,11,10,2,5] [] Required := by
  refine splitGap ?_ step360083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360084⟩, True.intro⟩, step360085⟩, True.intro⟩, True.intro⟩, step360086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184916 : Forces 13 101 12 [1,3,0,8,0,6,9,0,11,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272920
  decide +kernel

theorem step116153 : Forces 13 101 11 [1,3,0,8,0,6,9,0,0,10,2,5] [] Required := by
  refine splitGap ?_ step184912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184913⟩, True.intro⟩, step184914⟩, True.intro⟩, True.intro⟩, step184915⟩, step184916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62813 : Forces 13 101 10 [1,3,0,8,0,6,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116149⟩, True.intro⟩, step116150⟩, True.intro⟩, True.intro⟩, step116151⟩, step116152⟩, step116153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116154 : Forces 13 101 11 [1,3,0,8,0,6,0,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116155 : Forces 13 101 11 [1,3,10,8,0,6,0,9,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step184917 : Forces 13 101 12 [1,3,0,8,10,6,0,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184918 : Forces 13 101 12 [1,3,11,8,10,6,0,9,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step272921 : Forces 13 101 13 [1,3,0,8,10,6,11,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272922 : Forces 13 101 13 [1,3,12,8,10,6,11,9,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step360087 : Forces 13 101 14 [1,3,0,8,10,6,11,9,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360088 : Forces 13 101 14 [1,3,13,8,10,6,11,9,12,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step360089 : Forces 13 101 14 [1,3,0,8,10,6,11,9,12,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272923 : Forces 13 101 13 [1,3,0,8,10,6,11,9,12,0,2,5] [] Required := by
  refine splitGap ?_ step360087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360090 : Forces 13 101 14 [1,3,0,8,10,6,11,9,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step360091 : Forces 13 101 14 [1,3,13,8,10,6,11,9,0,12,2,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step360092 : Forces 13 101 14 [1,3,0,8,10,6,11,9,13,12,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step272924 : Forces 13 101 13 [1,3,0,8,10,6,11,9,0,12,2,5] [] Required := by
  refine splitGap ?_ step360090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184919 : Forces 13 101 12 [1,3,0,8,10,6,11,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step272921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272923⟩, step272924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272925 : Forces 13 101 13 [1,3,0,8,10,6,0,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272926 : Forces 13 101 13 [1,3,12,8,10,6,0,9,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step272927 : Forces 13 101 13 [1,3,0,8,10,6,12,9,11,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step360093 : Forces 13 101 14 [1,3,0,8,10,6,0,9,11,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step360094 : Forces 13 101 14 [1,3,13,8,10,6,0,9,11,12,2,5] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step360095 : Forces 13 101 14 [1,3,0,8,10,6,13,9,11,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step272928 : Forces 13 101 13 [1,3,0,8,10,6,0,9,11,12,2,5] [] Required := by
  refine splitGap ?_ step360093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184920 : Forces 13 101 12 [1,3,0,8,10,6,0,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step272925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272927⟩, True.intro⟩, True.intro⟩, step272928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184921 : Forces 13 101 12 [1,3,0,8,10,6,0,9,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116156 : Forces 13 101 11 [1,3,0,8,10,6,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184919⟩, True.intro⟩, step184920⟩, step184921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184922 : Forces 13 101 12 [1,3,0,8,0,6,10,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step184923 : Forces 13 101 12 [1,3,11,8,0,6,10,9,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step184924 : Forces 13 101 12 [1,3,0,8,11,6,10,9,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step272929 : Forces 13 101 13 [1,3,0,8,0,6,10,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272930 : Forces 13 101 13 [1,3,12,8,0,6,10,9,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step272931 : Forces 13 101 13 [1,3,0,8,12,6,10,9,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step272932 : Forces 13 101 13 [1,3,0,8,0,6,10,9,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184925 : Forces 13 101 12 [1,3,0,8,0,6,10,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step272929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272930⟩, True.intro⟩, step272931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272933 : Forces 13 101 13 [1,3,0,8,0,6,10,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step272934 : Forces 13 101 13 [1,3,12,8,0,6,10,9,0,11,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step272935 : Forces 13 101 13 [1,3,0,8,12,6,10,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step272936 : Forces 13 101 13 [1,3,0,8,0,6,10,9,12,11,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step184926 : Forces 13 101 12 [1,3,0,8,0,6,10,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step272933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272934⟩, True.intro⟩, step272935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116157 : Forces 13 101 11 [1,3,0,8,0,6,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184923⟩, True.intro⟩, step184924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184925⟩, step184926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184927 : Forces 13 101 12 [1,3,0,8,0,6,0,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184928 : Forces 13 101 12 [1,3,11,8,0,6,0,9,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step184929 : Forces 13 101 12 [1,3,0,8,11,6,0,9,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step272937 : Forces 13 101 13 [1,3,0,8,0,6,11,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272938 : Forces 13 101 13 [1,3,12,8,0,6,11,9,10,0,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step272939 : Forces 13 101 13 [1,3,0,8,12,6,11,9,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step272940 : Forces 13 101 13 [1,3,0,8,0,6,11,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184930 : Forces 13 101 12 [1,3,0,8,0,6,11,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step272937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272938⟩, True.intro⟩, step272939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184931 : Forces 13 101 12 [1,3,0,8,0,6,0,9,10,11,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step116158 : Forces 13 101 11 [1,3,0,8,0,6,0,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step184927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184928⟩, True.intro⟩, step184929⟩, True.intro⟩, step184930⟩, True.intro⟩, True.intro⟩, step184931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184932 : Forces 13 101 12 [1,3,0,8,0,6,0,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184933 : Forces 13 101 12 [1,3,11,8,0,6,0,9,0,10,2,5] [] Required := by
  refine priced 25 [(1,p 0x192d282641cc3462902946),(1,p 0xb94941120e61a3148),(4,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step184934 : Forces 13 101 12 [1,3,0,8,11,6,0,9,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step184935 : Forces 13 101 12 [1,3,0,8,0,6,11,9,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step184936 : Forces 13 101 12 [1,3,0,8,0,6,0,9,11,10,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step116159 : Forces 13 101 11 [1,3,0,8,0,6,0,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step184932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184933⟩, True.intro⟩, step184934⟩, True.intro⟩, step184935⟩, True.intro⟩, step184936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62814 : Forces 13 101 10 [1,3,0,8,0,6,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step116154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116155⟩, True.intro⟩, step116156⟩, True.intro⟩, step116157⟩, True.intro⟩, step116158⟩, step116159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116160 : Forces 13 101 11 [1,3,0,8,0,6,0,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116161 : Forces 13 101 11 [1,3,10,8,0,6,0,0,9,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step184937 : Forces 13 101 12 [1,3,0,8,10,6,0,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184938 : Forces 13 101 12 [1,3,11,8,10,6,0,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step272941 : Forces 13 101 13 [1,3,0,8,10,6,11,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272942 : Forces 13 101 13 [1,3,12,8,10,6,11,0,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step360096 : Forces 13 101 14 [1,3,0,8,10,6,11,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360097 : Forces 13 101 14 [1,3,13,8,10,6,11,12,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step360098 : Forces 13 101 14 [1,3,0,8,10,6,11,12,9,13,2,5] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step272943 : Forces 13 101 13 [1,3,0,8,10,6,11,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step360096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360099 : Forces 13 101 14 [1,3,0,8,10,6,11,0,9,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step360100 : Forces 13 101 14 [1,3,13,8,10,6,11,0,9,12,2,5] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step360101 : Forces 13 101 14 [1,3,0,8,10,6,11,13,9,12,2,5] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step272944 : Forces 13 101 13 [1,3,0,8,10,6,11,0,9,12,2,5] [] Required := by
  refine splitGap ?_ step360099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184939 : Forces 13 101 12 [1,3,0,8,10,6,11,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step272941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272943⟩, True.intro⟩, step272944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272945 : Forces 13 101 13 [1,3,0,8,10,6,0,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272946 : Forces 13 101 13 [1,3,12,8,10,6,0,11,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step272947 : Forces 13 101 13 [1,3,0,8,10,6,12,11,9,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step360102 : Forces 13 101 14 [1,3,0,8,10,6,0,11,9,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step360103 : Forces 13 101 14 [1,3,13,8,10,6,0,11,9,12,2,5] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step360104 : Forces 13 101 14 [1,3,0,8,10,6,13,11,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step272948 : Forces 13 101 13 [1,3,0,8,10,6,0,11,9,12,2,5] [] Required := by
  refine splitGap ?_ step360102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184940 : Forces 13 101 12 [1,3,0,8,10,6,0,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step272945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272947⟩, True.intro⟩, True.intro⟩, step272948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184941 : Forces 13 101 12 [1,3,0,8,10,6,0,0,9,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116162 : Forces 13 101 11 [1,3,0,8,10,6,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184939⟩, step184940⟩, True.intro⟩, step184941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184942 : Forces 13 101 12 [1,3,0,8,0,6,10,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step184943 : Forces 13 101 12 [1,3,11,8,0,6,10,0,9,0,2,5] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step272949 : Forces 13 101 13 [1,3,0,8,11,6,10,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272950 : Forces 13 101 13 [1,3,12,8,11,6,10,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step360105 : Forces 13 101 14 [1,3,0,8,11,6,10,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360106 : Forces 13 101 14 [1,3,13,8,11,6,10,12,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step360107 : Forces 13 101 14 [1,3,0,8,11,6,10,12,9,13,2,5] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step272951 : Forces 13 101 13 [1,3,0,8,11,6,10,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step360105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272952 : Forces 13 101 13 [1,3,0,8,11,6,10,0,9,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step184944 : Forces 13 101 12 [1,3,0,8,11,6,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step272949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272951⟩, True.intro⟩, step272952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272953 : Forces 13 101 13 [1,3,0,8,0,6,10,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272954 : Forces 13 101 13 [1,3,12,8,0,6,10,11,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step272955 : Forces 13 101 13 [1,3,0,8,12,6,10,11,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step272956 : Forces 13 101 13 [1,3,0,8,0,6,10,11,9,12,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step184945 : Forces 13 101 12 [1,3,0,8,0,6,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step272953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272954⟩, True.intro⟩, step272955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272957 : Forces 13 101 13 [1,3,0,8,0,6,10,0,9,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step272958 : Forces 13 101 13 [1,3,12,8,0,6,10,0,9,11,2,5] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step272959 : Forces 13 101 13 [1,3,0,8,12,6,10,0,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step272960 : Forces 13 101 13 [1,3,0,8,0,6,10,12,9,11,2,5] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step184946 : Forces 13 101 12 [1,3,0,8,0,6,10,0,9,11,2,5] [] Required := by
  refine splitGap ?_ step272957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272958⟩, True.intro⟩, step272959⟩, True.intro⟩, True.intro⟩, step272960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116163 : Forces 13 101 11 [1,3,0,8,0,6,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184943⟩, True.intro⟩, step184944⟩, True.intro⟩, True.intro⟩, step184945⟩, True.intro⟩, step184946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184947 : Forces 13 101 12 [1,3,0,8,0,6,0,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184948 : Forces 13 101 12 [1,3,11,8,0,6,0,10,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step184949 : Forces 13 101 12 [1,3,0,8,11,6,0,10,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step272961 : Forces 13 101 13 [1,3,0,8,0,6,11,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step360108 : Forces 13 101 14 [1,3,12,8,0,6,11,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step360109 : Forces 13 101 14 [1,3,12,8,13,6,11,10,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step360110 : Forces 13 101 14 [1,3,12,8,0,6,11,10,9,13,2,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step272962 : Forces 13 101 13 [1,3,12,8,0,6,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step360108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360111 : Forces 13 101 14 [1,3,0,8,12,6,11,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360112 : Forces 13 101 14 [1,3,13,8,12,6,11,10,9,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step360113 : Forces 13 101 14 [1,3,0,8,12,6,11,10,9,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step272963 : Forces 13 101 13 [1,3,0,8,12,6,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step360111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272964 : Forces 13 101 13 [1,3,0,8,0,6,11,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184950 : Forces 13 101 12 [1,3,0,8,0,6,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step272961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272962⟩, True.intro⟩, step272963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184951 : Forces 13 101 12 [1,3,0,8,0,6,0,10,9,11,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step116164 : Forces 13 101 11 [1,3,0,8,0,6,0,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step184947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184948⟩, True.intro⟩, step184949⟩, True.intro⟩, step184950⟩, True.intro⟩, True.intro⟩, step184951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116165 : Forces 13 101 11 [1,3,0,8,0,6,0,0,9,10,2,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e314824418820c2),(834,p 0x4d11ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step62815 : Forces 13 101 10 [1,3,0,8,0,6,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step116160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116161⟩, True.intro⟩, step116162⟩, True.intro⟩, step116163⟩, step116164⟩, True.intro⟩, step116165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116166 : Forces 13 101 11 [1,3,0,8,0,6,0,0,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116167 : Forces 13 101 11 [1,3,10,8,0,6,0,0,0,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step116168 : Forces 13 101 11 [1,3,0,8,10,6,0,0,0,9,2,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step116169 : Forces 13 101 11 [1,3,0,8,0,6,10,0,0,9,2,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step272965 : Forces 13 101 13 [1,3,0,8,0,6,0,10,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step272966 : Forces 13 101 13 [1,3,12,8,0,6,0,10,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step360114 : Forces 13 101 14 [1,3,0,8,12,6,0,10,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360115 : Forces 13 101 14 [1,3,13,8,12,6,0,10,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409547 : Forces 13 101 15 [1,3,0,8,12,6,13,10,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409548 : Forces 13 101 15 [1,3,14,8,12,6,13,10,0,9,2,5] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step409549 : Forces 13 101 15 [1,3,0,8,12,6,13,10,14,9,2,5] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step360116 : Forces 13 101 14 [1,3,0,8,12,6,13,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step409547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409550 : Forces 13 101 15 [1,3,0,8,12,6,0,10,13,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step409551 : Forces 13 101 15 [1,3,14,8,12,6,0,10,13,9,2,5] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step409552 : Forces 13 101 15 [1,3,0,8,12,6,14,10,13,9,2,5] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step360117 : Forces 13 101 14 [1,3,0,8,12,6,0,10,13,9,2,5] [] Required := by
  refine splitGap ?_ step409550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272967 : Forces 13 101 13 [1,3,0,8,12,6,0,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step360114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360116⟩, True.intro⟩, step360117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360118 : Forces 13 101 14 [1,3,0,8,0,6,12,10,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360119 : Forces 13 101 14 [1,3,13,8,0,6,12,10,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409553 : Forces 13 101 15 [1,3,0,8,13,6,12,10,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409554 : Forces 13 101 15 [1,3,14,8,13,6,12,10,0,9,2,5] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step434594 : Forces 13 101 16 [1,3,0,8,13,6,12,10,14,9,2,5] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step434595 : Forces 13 101 16 [1,3,15,8,13,6,12,10,14,9,2,5] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step409555 : Forces 13 101 15 [1,3,0,8,13,6,12,10,14,9,2,5] [] Required := by
  refine splitGap ?_ step434594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360120 : Forces 13 101 14 [1,3,0,8,13,6,12,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step409553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360121 : Forces 13 101 14 [1,3,0,8,0,6,12,10,13,9,2,5] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step272968 : Forces 13 101 13 [1,3,0,8,0,6,12,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step360118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360119⟩, True.intro⟩, step360120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272969 : Forces 13 101 13 [1,3,0,8,0,6,0,10,12,9,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step184952 : Forces 13 101 12 [1,3,0,8,0,6,0,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step272965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272966⟩, True.intro⟩, step272967⟩, True.intro⟩, step272968⟩, True.intro⟩, step272969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116170 : Forces 13 101 11 [1,3,0,8,0,6,0,10,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step184952
  decide +kernel

theorem step116171 : Forces 13 101 11 [1,3,0,8,0,6,0,0,10,9,2,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e314824418820c2),(834,p 0x4d11ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step62816 : Forces 13 101 10 [1,3,0,8,0,6,0,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step116166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116167⟩, True.intro⟩, step116168⟩, True.intro⟩, step116169⟩, step116170⟩, step116171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29510 : Forces 13 101 9 [1,3,0,8,0,6,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step62810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62811⟩, True.intro⟩, step62812⟩, True.intro⟩, step62813⟩, step62814⟩, step62815⟩, step62816⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
