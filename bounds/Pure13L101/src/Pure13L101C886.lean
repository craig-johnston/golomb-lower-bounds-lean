import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32644 : Forces 13 101 9 [1,3,0,0,0,7,5,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step32645 : Forces 13 101 9 [1,3,8,0,0,7,5,6,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step69872 : Forces 13 101 10 [1,3,0,8,0,7,5,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step69873 : Forces 13 101 10 [1,3,9,8,0,7,5,6,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step69874 : Forces 13 101 10 [1,3,0,8,9,7,5,6,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step69875 : Forces 13 101 10 [1,3,0,8,0,7,5,6,9,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x1964c524529029472239482c418820c2),(1,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step127134 : Forces 13 101 11 [1,3,0,8,0,7,5,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127135 : Forces 13 101 11 [1,3,10,8,0,7,5,6,0,9,0,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step127136 : Forces 13 101 11 [1,3,0,8,10,7,5,6,0,9,0,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step127137 : Forces 13 101 11 [1,3,0,8,0,7,5,6,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step127138 : Forces 13 101 11 [1,3,0,8,0,7,5,6,0,9,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69876 : Forces 13 101 10 [1,3,0,8,0,7,5,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step127134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127135⟩, True.intro⟩, step127136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127137⟩, True.intro⟩, step127138⟩, True.intro⟩
  decide +kernel

theorem step69877 : Forces 13 101 10 [1,3,0,8,0,7,5,6,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32646 : Forces 13 101 9 [1,3,0,8,0,7,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step69872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69873⟩, True.intro⟩, step69874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69875⟩, step69876⟩, step69877⟩, True.intro⟩
  decide +kernel

theorem step32647 : Forces 13 101 9 [1,3,0,0,8,7,5,6,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step32648 : Forces 13 101 9 [1,3,0,0,0,7,5,6,8,0,0,2] [] Required := by
  refine priced 6 [(1,p 0x1964b524529044d24418820c2)] ?_
  decide +kernel

theorem step69878 : Forces 13 101 10 [1,3,0,0,0,7,5,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step69879 : Forces 13 101 10 [1,3,9,0,0,7,5,6,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step127139 : Forces 13 101 11 [1,3,0,9,0,7,5,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127140 : Forces 13 101 11 [1,3,10,9,0,7,5,6,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625029271493111ca40c51862883142),(714,p 0x19316a2a525025271a2948),(1072,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step127141 : Forces 13 101 11 [1,3,0,9,10,7,5,6,0,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x19316a326250312718930a4944a4844818840c2),(416,p 0x3262d454a4a04a4e24418820c2),(1667,p 0x62d6)] ?_
  decide +kernel

theorem step127142 : Forces 13 101 11 [1,3,0,9,0,7,5,6,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step127143 : Forces 13 101 11 [1,3,0,9,0,7,5,6,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69880 : Forces 13 101 10 [1,3,0,9,0,7,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step127139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127140⟩, True.intro⟩, step127141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127142⟩, True.intro⟩, step127143⟩, True.intro⟩
  decide +kernel

theorem step69881 : Forces 13 101 10 [1,3,0,0,9,7,5,6,0,8,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0624e292614929344718838c2),(588,p 0xc98b515252812938d1c318818c2),(294,p 0x64c5a8a92940d1c318818c2),(883,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step69882 : Forces 13 101 10 [1,3,0,0,0,7,5,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step69883 : Forces 13 101 10 [1,3,0,0,0,7,5,6,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32649 : Forces 13 101 9 [1,3,0,0,0,7,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step69878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69879⟩, step69880⟩, step69881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69882⟩, True.intro⟩, step69883⟩, True.intro⟩
  decide +kernel

theorem step69884 : Forces 13 101 10 [1,3,0,0,0,7,5,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step69885 : Forces 13 101 10 [1,3,9,0,0,7,5,6,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step370659 : Forces 13 101 14 [1,3,0,9,0,7,5,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step370660 : Forces 13 101 14 [1,3,13,9,0,7,5,6,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step414922 : Forces 13 101 15 [1,3,0,9,13,7,5,6,0,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step414923 : Forces 13 101 15 [1,3,14,9,13,7,5,6,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step414924 : Forces 13 101 15 [1,3,0,9,13,7,5,6,14,0,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step414925 : Forces 13 101 15 [1,3,0,9,13,7,5,6,0,14,8,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step370661 : Forces 13 101 14 [1,3,0,9,13,7,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step414922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414924⟩, step414925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414926 : Forces 13 101 15 [1,3,0,9,0,7,5,6,13,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step414927 : Forces 13 101 15 [1,3,14,9,0,7,5,6,13,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step436696 : Forces 13 101 16 [1,3,0,9,14,7,5,6,13,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436697 : Forces 13 101 16 [1,3,15,9,14,7,5,6,13,0,8,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step436698 : Forces 13 101 16 [1,3,0,9,14,7,5,6,13,15,8,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step414928 : Forces 13 101 15 [1,3,0,9,14,7,5,6,13,0,8,2] [] Required := by
  refine splitGap ?_ step436696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414929 : Forces 13 101 15 [1,3,0,9,0,7,5,6,13,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step370662 : Forces 13 101 14 [1,3,0,9,0,7,5,6,13,0,8,2] [] Required := by
  refine splitGap ?_ step414926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414927⟩, True.intro⟩, step414928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414930 : Forces 13 101 15 [1,3,0,9,0,7,5,6,0,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step414931 : Forces 13 101 15 [1,3,14,9,0,7,5,6,0,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step414932 : Forces 13 101 15 [1,3,0,9,14,7,5,6,0,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step436699 : Forces 13 101 16 [1,3,0,9,0,7,5,6,14,13,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436700 : Forces 13 101 16 [1,3,15,9,0,7,5,6,14,13,8,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step436701 : Forces 13 101 16 [1,3,0,9,15,7,5,6,14,13,8,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step414933 : Forces 13 101 15 [1,3,0,9,0,7,5,6,14,13,8,2] [] Required := by
  refine splitGap ?_ step436699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436700⟩, True.intro⟩, step436701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370663 : Forces 13 101 14 [1,3,0,9,0,7,5,6,0,13,8,2] [] Required := by
  refine splitGap ?_ step414930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414931⟩, True.intro⟩, step414932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291795 : Forces 13 101 13 [1,3,0,9,0,7,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step370659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370660⟩, True.intro⟩, step370661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370662⟩, step370663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201313 : Forces 13 101 12 [1,3,0,9,0,7,5,6,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step291795
  decide +kernel

theorem step127144 : Forces 13 101 11 [1,3,0,9,0,7,5,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step201313
  decide +kernel

theorem step69886 : Forces 13 101 10 [1,3,0,9,0,7,5,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127144
  decide +kernel

theorem step69887 : Forces 13 101 10 [1,3,0,0,9,7,5,6,0,0,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step69888 : Forces 13 101 10 [1,3,0,0,0,7,5,6,9,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c524529044d24418820c2),(834,p 0x64a524529044d24418820c2)] ?_
  decide +kernel

theorem step69889 : Forces 13 101 10 [1,3,0,0,0,7,5,6,0,9,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x2a4a5034b1c318818c2),(1666,p 0x264a503491c318818c2),(1667,p 0x2529162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step32650 : Forces 13 101 9 [1,3,0,0,0,7,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step69884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69885⟩, step69886⟩, step69887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69888⟩, step69889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14543 : Forces 13 101 8 [1,3,0,0,0,7,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step32644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32645⟩, step32646⟩, step32647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32648⟩, step32649⟩, step32650⟩, True.intro⟩
  decide +kernel

theorem step32651 : Forces 13 101 9 [1,3,0,0,0,0,5,6,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0x659314918a41344f2c518828c2),(1,p 0x32c98a4913cd24418820c2),(1,p 0xc98a50f34b1c318818c2)] ?_
  decide +kernel

theorem step32652 : Forces 13 101 9 [1,3,8,0,0,0,5,6,7,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step69890 : Forces 13 101 10 [1,3,0,8,0,0,5,6,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step69891 : Forces 13 101 10 [1,3,9,8,0,0,5,6,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step69892 : Forces 13 101 10 [1,3,0,8,9,0,5,6,7,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step69893 : Forces 13 101 10 [1,3,0,8,0,9,5,6,7,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x1964c524529029472239482c418820c2),(1,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step69894 : Forces 13 101 10 [1,3,0,8,0,0,5,6,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step69895 : Forces 13 101 10 [1,3,0,8,0,0,5,6,7,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32653 : Forces 13 101 9 [1,3,0,8,0,0,5,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step69890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69891⟩, True.intro⟩, step69892⟩, step69893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69894⟩, step69895⟩, True.intro⟩
  decide +kernel

theorem step32654 : Forces 13 101 9 [1,3,0,0,8,0,5,6,7,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step32655 : Forces 13 101 9 [1,3,0,0,0,8,5,6,7,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step32656 : Forces 13 101 9 [1,3,0,0,0,0,5,6,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step69896 : Forces 13 101 10 [1,3,0,0,0,0,5,6,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step69897 : Forces 13 101 10 [1,3,9,0,0,0,5,6,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step291796 : Forces 13 101 13 [1,3,0,9,0,0,5,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step291797 : Forces 13 101 13 [1,3,12,9,0,0,5,6,7,0,8,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520628e4d118a40a51852882942),(4,p 0x294a1e294a)] ?_
  decide +kernel

theorem step414934 : Forces 13 101 15 [1,3,0,9,12,0,5,6,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step414935 : Forces 13 101 15 [1,3,14,9,12,0,5,6,7,0,8,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step414936 : Forces 13 101 15 [1,3,0,9,12,14,5,6,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e2c518828c2)] ?_
  decide +kernel

theorem step414937 : Forces 13 101 15 [1,3,0,9,12,0,5,6,7,14,8,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step370664 : Forces 13 101 14 [1,3,0,9,12,0,5,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step414934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414935⟩, True.intro⟩, True.intro⟩, step414936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291798 : Forces 13 101 13 [1,3,0,9,12,0,5,6,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step370664
  decide +kernel

theorem step414938 : Forces 13 101 15 [1,3,0,9,0,12,5,6,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step414939 : Forces 13 101 15 [1,3,14,9,0,12,5,6,7,0,8,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step414940 : Forces 13 101 15 [1,3,0,9,14,12,5,6,7,0,8,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step414941 : Forces 13 101 15 [1,3,0,9,0,12,5,6,7,14,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step370665 : Forces 13 101 14 [1,3,0,9,0,12,5,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step414938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414939⟩, True.intro⟩, step414940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291799 : Forces 13 101 13 [1,3,0,9,0,12,5,6,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step370665
  decide +kernel

theorem step291800 : Forces 13 101 13 [1,3,0,9,0,0,5,6,7,12,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step201314 : Forces 13 101 12 [1,3,0,9,0,0,5,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step291796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291797⟩, True.intro⟩, step291798⟩, step291799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127145 : Forces 13 101 11 [1,3,0,9,0,0,5,6,7,0,8,2] [] Required := by
  refine advance 6 8 ?_ step201314
  decide +kernel

theorem step69898 : Forces 13 101 10 [1,3,0,9,0,0,5,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127145
  decide +kernel

theorem step69899 : Forces 13 101 10 [1,3,0,0,9,0,5,6,7,0,8,2] [] Required := by
  refine priced 25 [(2,p 0x19314918a40c51c992628f2c518828c2),(1,p 0x294a0c63091c318818c2),(4,p 0x18c61218c6)] ?_
  decide +kernel

theorem step69900 : Forces 13 101 10 [1,3,0,0,0,9,5,6,7,0,8,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e44d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step69901 : Forces 13 101 10 [1,3,0,0,0,0,5,6,7,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step32657 : Forces 13 101 9 [1,3,0,0,0,0,5,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step69896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69897⟩, step69898⟩, step69899⟩, step69900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14544 : Forces 13 101 8 [1,3,0,0,0,0,5,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step32651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32652⟩, step32653⟩, step32654⟩, step32655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32656⟩, step32657⟩, True.intro⟩
  decide +kernel

theorem step32658 : Forces 13 101 9 [1,3,0,0,0,0,5,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step32659 : Forces 13 101 9 [1,3,8,0,0,0,5,6,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step69902 : Forces 13 101 10 [1,3,0,8,0,0,5,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step69903 : Forces 13 101 10 [1,3,9,8,0,0,5,6,0,7,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step127146 : Forces 13 101 11 [1,3,0,8,9,0,5,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127147 : Forces 13 101 11 [1,3,10,8,9,0,5,6,0,7,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step127148 : Forces 13 101 11 [1,3,0,8,9,10,5,6,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step127149 : Forces 13 101 11 [1,3,0,8,9,0,5,6,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step127150 : Forces 13 101 11 [1,3,0,8,9,0,5,6,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step69904 : Forces 13 101 10 [1,3,0,8,9,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step127146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127147⟩, True.intro⟩, True.intro⟩, step127148⟩, True.intro⟩, True.intro⟩, step127149⟩, True.intro⟩, step127150⟩, True.intro⟩
  decide +kernel

theorem step127151 : Forces 13 101 11 [1,3,0,8,0,9,5,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127152 : Forces 13 101 11 [1,3,10,8,0,9,5,6,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step127153 : Forces 13 101 11 [1,3,0,8,10,9,5,6,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step127154 : Forces 13 101 11 [1,3,0,8,0,9,5,6,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step370666 : Forces 13 101 14 [1,3,0,8,0,9,5,6,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step370667 : Forces 13 101 14 [1,3,13,8,0,9,5,6,0,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step436702 : Forces 13 101 16 [1,3,0,8,13,9,5,6,0,7,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436703 : Forces 13 101 16 [1,3,15,8,13,9,5,6,0,7,10,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step436704 : Forces 13 101 16 [1,3,0,8,13,9,5,6,15,7,10,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step414942 : Forces 13 101 15 [1,3,0,8,13,9,5,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step436702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370668 : Forces 13 101 14 [1,3,0,8,13,9,5,6,0,7,10,2] [] Required := by
  refine advance 5 7 ?_ step414942
  decide +kernel

theorem step370669 : Forces 13 101 14 [1,3,0,8,0,9,5,6,13,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step291801 : Forces 13 101 13 [1,3,0,8,0,9,5,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step370666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370667⟩, True.intro⟩, step370668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201315 : Forces 13 101 12 [1,3,0,8,0,9,5,6,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step291801
  decide +kernel

theorem step127155 : Forces 13 101 11 [1,3,0,8,0,9,5,6,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step201315
  decide +kernel

theorem step69905 : Forces 13 101 10 [1,3,0,8,0,9,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step127151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127152⟩, True.intro⟩, step127153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127154⟩, True.intro⟩, step127155⟩, True.intro⟩
  decide +kernel

theorem step69906 : Forces 13 101 10 [1,3,0,8,0,0,5,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step69907 : Forces 13 101 10 [1,3,0,8,0,0,5,6,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32660 : Forces 13 101 9 [1,3,0,8,0,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step69902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69903⟩, True.intro⟩, step69904⟩, step69905⟩, True.intro⟩, True.intro⟩, step69906⟩, True.intro⟩, step69907⟩, True.intro⟩
  decide +kernel

theorem step69908 : Forces 13 101 10 [1,3,0,0,8,0,5,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step127156 : Forces 13 101 11 [1,3,9,0,8,0,5,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step127157 : Forces 13 101 11 [1,3,9,10,8,0,5,6,0,7,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step127158 : Forces 13 101 11 [1,3,9,0,8,10,5,6,0,7,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x64c5a8a94940949c58841842082102),(1666,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step127159 : Forces 13 101 11 [1,3,9,0,8,0,5,6,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step127160 : Forces 13 101 11 [1,3,9,0,8,0,5,6,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step69909 : Forces 13 101 10 [1,3,9,0,8,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step127156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127157⟩, True.intro⟩, step127158⟩, True.intro⟩, True.intro⟩, step127159⟩, True.intro⟩, step127160⟩, True.intro⟩
  decide +kernel

theorem step127161 : Forces 13 101 11 [1,3,0,9,8,0,5,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127162 : Forces 13 101 11 [1,3,10,9,8,0,5,6,0,7,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step127163 : Forces 13 101 11 [1,3,0,9,8,10,5,6,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step127164 : Forces 13 101 11 [1,3,0,9,8,0,5,6,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step127165 : Forces 13 101 11 [1,3,0,9,8,0,5,6,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step69910 : Forces 13 101 10 [1,3,0,9,8,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step127161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127162⟩, True.intro⟩, True.intro⟩, step127163⟩, True.intro⟩, True.intro⟩, step127164⟩, True.intro⟩, step127165⟩, True.intro⟩
  decide +kernel

theorem step127166 : Forces 13 101 11 [1,3,0,0,8,9,5,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step127167 : Forces 13 101 11 [1,3,10,0,8,9,5,6,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step127168 : Forces 13 101 11 [1,3,0,10,8,9,5,6,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step127169 : Forces 13 101 11 [1,3,0,0,8,9,5,6,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step127170 : Forces 13 101 11 [1,3,0,0,8,9,5,6,0,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step69911 : Forces 13 101 10 [1,3,0,0,8,9,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step127166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127167⟩, step127168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127169⟩, True.intro⟩, step127170⟩, True.intro⟩
  decide +kernel

theorem step69912 : Forces 13 101 10 [1,3,0,0,8,0,5,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step69913 : Forces 13 101 10 [1,3,0,0,8,0,5,6,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32661 : Forces 13 101 9 [1,3,0,0,8,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step69908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69909⟩, step69910⟩, True.intro⟩, step69911⟩, True.intro⟩, True.intro⟩, step69912⟩, True.intro⟩, step69913⟩, True.intro⟩
  decide +kernel

theorem step69914 : Forces 13 101 10 [1,3,0,0,0,8,5,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step69915 : Forces 13 101 10 [1,3,9,0,0,8,5,6,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step127171 : Forces 13 101 11 [1,3,0,9,0,8,5,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127172 : Forces 13 101 11 [1,3,10,9,0,8,5,6,0,7,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step127173 : Forces 13 101 11 [1,3,0,9,10,8,5,6,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step127174 : Forces 13 101 11 [1,3,0,9,0,8,5,6,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step127175 : Forces 13 101 11 [1,3,0,9,0,8,5,6,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step69916 : Forces 13 101 10 [1,3,0,9,0,8,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step127171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127172⟩, True.intro⟩, step127173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127174⟩, True.intro⟩, step127175⟩, True.intro⟩
  decide +kernel

theorem step127176 : Forces 13 101 11 [1,3,0,0,9,8,5,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step127177 : Forces 13 101 11 [1,3,10,0,9,8,5,6,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step127178 : Forces 13 101 11 [1,3,0,10,9,8,5,6,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step127179 : Forces 13 101 11 [1,3,0,0,9,8,5,6,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step127180 : Forces 13 101 11 [1,3,0,0,9,8,5,6,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step69917 : Forces 13 101 10 [1,3,0,0,9,8,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step127176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127177⟩, step127178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127179⟩, True.intro⟩, step127180⟩, True.intro⟩
  decide +kernel

theorem step69918 : Forces 13 101 10 [1,3,0,0,0,8,5,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step69919 : Forces 13 101 10 [1,3,0,0,0,8,5,6,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32662 : Forces 13 101 9 [1,3,0,0,0,8,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step69914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69915⟩, step69916⟩, step69917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69918⟩, True.intro⟩, step69919⟩, True.intro⟩
  decide +kernel

theorem step32663 : Forces 13 101 9 [1,3,0,0,0,0,5,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step69920 : Forces 13 101 10 [1,3,0,0,0,0,5,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step69921 : Forces 13 101 10 [1,3,9,0,0,0,5,6,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x94a46962108)] ?_
  decide +kernel

theorem step291802 : Forces 13 101 13 [1,3,0,9,0,0,5,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step291803 : Forces 13 101 13 [1,3,12,9,0,0,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370670 : Forces 13 101 14 [1,3,0,9,12,0,5,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370671 : Forces 13 101 14 [1,3,13,9,12,0,5,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414943 : Forces 13 101 15 [1,3,0,9,12,13,5,6,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414944 : Forces 13 101 15 [1,3,14,9,12,13,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414945 : Forces 13 101 15 [1,3,0,9,12,13,5,6,14,7,8,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step370672 : Forces 13 101 14 [1,3,0,9,12,13,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step414943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370673 : Forces 13 101 14 [1,3,0,9,12,0,5,6,13,7,8,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step291804 : Forces 13 101 13 [1,3,0,9,12,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step370670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370671⟩, True.intro⟩, True.intro⟩, step370672⟩, True.intro⟩, True.intro⟩, step370673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291805 : Forces 13 101 13 [1,3,0,9,0,12,5,6,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step291806 : Forces 13 101 13 [1,3,0,9,0,0,5,6,12,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step201316 : Forces 13 101 12 [1,3,0,9,0,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step291802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291803⟩, True.intro⟩, step291804⟩, step291805⟩, True.intro⟩, True.intro⟩, step291806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127181 : Forces 13 101 11 [1,3,0,9,0,0,5,6,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step201316
  decide +kernel

theorem step69922 : Forces 13 101 10 [1,3,0,9,0,0,5,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step127181
  decide +kernel

theorem step291807 : Forces 13 101 13 [1,3,0,0,9,0,5,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step291808 : Forces 13 101 13 [1,3,12,0,9,0,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370674 : Forces 13 101 14 [1,3,0,12,9,0,5,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370675 : Forces 13 101 14 [1,3,13,12,9,0,5,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414946 : Forces 13 101 15 [1,3,0,12,9,13,5,6,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414947 : Forces 13 101 15 [1,3,14,12,9,13,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414948 : Forces 13 101 15 [1,3,0,12,9,13,5,6,14,7,8,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step370676 : Forces 13 101 14 [1,3,0,12,9,13,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step414946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370677 : Forces 13 101 14 [1,3,0,12,9,0,5,6,13,7,8,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step291809 : Forces 13 101 13 [1,3,0,12,9,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step370674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370675⟩, True.intro⟩, True.intro⟩, step370676⟩, True.intro⟩, True.intro⟩, step370677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291810 : Forces 13 101 13 [1,3,0,0,9,12,5,6,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step291811 : Forces 13 101 13 [1,3,0,0,9,0,5,6,12,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step201317 : Forces 13 101 12 [1,3,0,0,9,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step291807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291808⟩, step291809⟩, True.intro⟩, step291810⟩, True.intro⟩, True.intro⟩, step291811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127182 : Forces 13 101 11 [1,3,0,0,9,0,5,6,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step201317
  decide +kernel

theorem step69923 : Forces 13 101 10 [1,3,0,0,9,0,5,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step127182
  decide +kernel

theorem step291812 : Forces 13 101 13 [1,3,0,0,0,9,5,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step291813 : Forces 13 101 13 [1,3,12,0,0,9,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370678 : Forces 13 101 14 [1,3,0,12,0,9,5,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step370679 : Forces 13 101 14 [1,3,13,12,0,9,5,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step446020 : Forces 13 101 17 [1,3,0,12,13,9,5,6,0,7,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446021 : Forces 13 101 17 [1,3,16,12,13,9,5,6,0,7,8,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step446022 : Forces 13 101 17 [1,3,0,12,13,9,5,6,16,7,8,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step436705 : Forces 13 101 16 [1,3,0,12,13,9,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step446020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414949 : Forces 13 101 15 [1,3,0,12,13,9,5,6,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step436705
  decide +kernel

theorem step370680 : Forces 13 101 14 [1,3,0,12,13,9,5,6,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step414949
  decide +kernel

theorem step370681 : Forces 13 101 14 [1,3,0,12,0,9,5,6,13,7,8,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step291814 : Forces 13 101 13 [1,3,0,12,0,9,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step370678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370679⟩, True.intro⟩, step370680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370682 : Forces 13 101 14 [1,3,0,0,12,9,5,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step370683 : Forces 13 101 14 [1,3,13,0,12,9,5,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step446023 : Forces 13 101 17 [1,3,0,13,12,9,5,6,0,7,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446024 : Forces 13 101 17 [1,3,16,13,12,9,5,6,0,7,8,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step446025 : Forces 13 101 17 [1,3,0,13,12,9,5,6,16,7,8,2] [] Required := by
  refine collision 3 7 7 12 39 ?_
  decide +kernel

theorem step436706 : Forces 13 101 16 [1,3,0,13,12,9,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step446023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414950 : Forces 13 101 15 [1,3,0,13,12,9,5,6,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step436706
  decide +kernel

theorem step370684 : Forces 13 101 14 [1,3,0,13,12,9,5,6,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step414950
  decide +kernel

theorem step370685 : Forces 13 101 14 [1,3,0,0,12,9,5,6,13,7,8,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step291815 : Forces 13 101 13 [1,3,0,0,12,9,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step370682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370683⟩, step370684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291816 : Forces 13 101 13 [1,3,0,0,0,9,5,6,12,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step201318 : Forces 13 101 12 [1,3,0,0,0,9,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step291812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291813⟩, step291814⟩, step291815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127183 : Forces 13 101 11 [1,3,0,0,0,9,5,6,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step201318
  decide +kernel

theorem step69924 : Forces 13 101 10 [1,3,0,0,0,9,5,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step127183
  decide +kernel

theorem step69925 : Forces 13 101 10 [1,3,0,0,0,0,5,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step32664 : Forces 13 101 9 [1,3,0,0,0,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step69920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69921⟩, step69922⟩, step69923⟩, step69924⟩, True.intro⟩, True.intro⟩, step69925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14545 : Forces 13 101 8 [1,3,0,0,0,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step32658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32659⟩, step32660⟩, step32661⟩, step32662⟩, True.intro⟩, True.intro⟩, step32663⟩, True.intro⟩, step32664⟩, True.intro⟩
  decide +kernel

end Pure13L101
