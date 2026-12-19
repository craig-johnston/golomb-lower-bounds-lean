import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46185 : Forces 13 101 9 [3,1,0,6,0,5,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step46186 : Forces 13 101 9 [3,1,8,6,0,5,0,7,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0x65964c4a0a92731118a40c51862882942),(171,p 0x65964c4a0992731118a40c51862882942),(251,p 0x65964a4a0990730f14a40a51852882942),(164,p 0x32cb24a504c839878a520528c2944),(178,p 0xcb2a92941320e61e2948),(105,p 0xcb2a92941120e61a2948),(171,p 0x32caa4a50448398314a),(181,p 0x32caa4a50447398314a),(101,p 0x32ca64a50447398314a),(4,p 0xcb24a52447398314a),(177,p 0xcae4a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step46187 : Forces 13 101 9 [3,1,0,6,8,5,0,7,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step94749 : Forces 13 101 10 [3,1,0,6,0,5,8,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step94750 : Forces 13 101 10 [3,1,9,6,0,5,8,7,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step94751 : Forces 13 101 10 [3,1,0,6,9,5,8,7,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step94752 : Forces 13 101 10 [3,1,0,6,0,5,8,7,9,0,0,2] [] Required := by
  refine priced 9996 [(103,p 0x32c98a48c520628e31462a494844818838c2),(35,p 0x32c98a48c520628e2d4626494844818838c2),(103,p 0x32c98a48c520628e2d4626494834618830c2),(1069,p 0x65931491e314824418820c2)] ?_
  decide +kernel

theorem step159132 : Forces 13 101 11 [3,1,0,6,0,5,8,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159133 : Forces 13 101 11 [3,1,10,6,0,5,8,7,0,9,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step159134 : Forces 13 101 11 [3,1,0,6,10,5,8,7,0,9,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step159135 : Forces 13 101 11 [3,1,0,6,0,5,8,7,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step243136 : Forces 13 101 12 [3,1,0,6,0,5,8,7,0,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step243137 : Forces 13 101 12 [3,1,11,6,0,5,8,7,0,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step243138 : Forces 13 101 12 [3,1,0,6,11,5,8,7,0,9,10,2] [] Required := by
  refine priced 10003 [(667,p 0x1931281693894984a4a34618830c2),(666,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step243139 : Forces 13 101 12 [3,1,0,6,0,5,8,7,11,9,10,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step159136 : Forces 13 101 11 [3,1,0,6,0,5,8,7,0,9,10,2] [] Required := by
  refine splitGap ?_ step243136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243137⟩, True.intro⟩, step243138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94753 : Forces 13 101 10 [3,1,0,6,0,5,8,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step159132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159133⟩, True.intro⟩, step159134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159135⟩, True.intro⟩, step159136⟩, True.intro⟩
  decide +kernel

theorem step159137 : Forces 13 101 11 [3,1,0,6,0,5,8,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step159138 : Forces 13 101 11 [3,1,10,6,0,5,8,7,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159139 : Forces 13 101 11 [3,1,0,6,10,5,8,7,0,0,9,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step159140 : Forces 13 101 11 [3,1,0,6,0,5,8,7,10,0,9,2] [] Required := by
  refine priced 10004 [(263,p 0xc98a48c520628e294626414834618830c2),(176,p 0x64c5246290294722394824418820c2),(965,p 0x32529229481e314824418820c2)] ?_
  decide +kernel

theorem step338891 : Forces 13 101 13 [3,1,0,6,0,5,8,7,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step338892 : Forces 13 101 13 [3,1,12,6,0,5,8,7,0,10,9,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step338893 : Forces 13 101 13 [3,1,0,6,12,5,8,7,0,10,9,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step338894 : Forces 13 101 13 [3,1,0,6,0,5,8,7,12,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step243140 : Forces 13 101 12 [3,1,0,6,0,5,8,7,0,10,9,2] [] Required := by
  refine splitGap ?_ step338891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338892⟩, True.intro⟩, step338893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159141 : Forces 13 101 11 [3,1,0,6,0,5,8,7,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step243140
  decide +kernel

theorem step94754 : Forces 13 101 10 [3,1,0,6,0,5,8,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step159137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159138⟩, True.intro⟩, step159139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159140⟩, step159141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46188 : Forces 13 101 9 [3,1,0,6,0,5,8,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step94749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94750⟩, True.intro⟩, step94751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94752⟩, step94753⟩, step94754⟩, True.intro⟩
  decide +kernel

theorem step94755 : Forces 13 101 10 [3,1,0,6,0,5,0,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94756 : Forces 13 101 10 [3,1,9,6,0,5,0,7,8,0,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step94757 : Forces 13 101 10 [3,1,0,6,9,5,0,7,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step94758 : Forces 13 101 10 [3,1,0,6,0,5,9,7,8,0,0,2] [] Required := by
  refine priced 9996 [(103,p 0x32c98a48c520628e31462a494844818838c2),(35,p 0x32c98a48c520628e2d4626494844818838c2),(103,p 0x32c98a48c520628e2d4626494834618830c2),(1069,p 0x65931491e314824418820c2)] ?_
  decide +kernel

theorem step94759 : Forces 13 101 10 [3,1,0,6,0,5,0,7,8,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step159142 : Forces 13 101 11 [3,1,0,6,0,5,0,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159143 : Forces 13 101 11 [3,1,10,6,0,5,0,7,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159144 : Forces 13 101 11 [3,1,0,6,10,5,0,7,8,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step159145 : Forces 13 101 11 [3,1,0,6,0,5,10,7,8,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step159146 : Forces 13 101 11 [3,1,0,6,0,5,0,7,8,10,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834618828c2),(1,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step94760 : Forces 13 101 10 [3,1,0,6,0,5,0,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step159142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159143⟩, True.intro⟩, step159144⟩, True.intro⟩, step159145⟩, True.intro⟩, True.intro⟩, step159146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46189 : Forces 13 101 9 [3,1,0,6,0,5,0,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step94755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94756⟩, True.intro⟩, step94757⟩, True.intro⟩, step94758⟩, True.intro⟩, True.intro⟩, step94759⟩, step94760⟩, True.intro⟩
  decide +kernel

theorem step94761 : Forces 13 101 10 [3,1,0,6,0,5,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94762 : Forces 13 101 10 [3,1,9,6,0,5,0,7,0,8,0,2] [] Required := by
  refine priced 9999 [(251,p 0x3262d464c4a0a92731118a40c51862882942),(171,p 0x3262d464c4a0992731118a40c51862882942),(251,p 0x3262d464a4a0990730f14a40a51852882942),(164,p 0x19316a324a504c839878a520528c2944),(178,p 0x64c5a8a92941320e61e2948),(105,p 0x64c5a8a92941120e61a2948),(171,p 0x19316a2a4a50448398314a),(181,p 0x19316a2a4a50447398314a),(101,p 0x19316a264a50447398314a),(4,p 0x64c5a84a52447398314a),(177,p 0x64b5a84a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step94763 : Forces 13 101 10 [3,1,0,6,9,5,0,7,0,8,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step159147 : Forces 13 101 11 [3,1,0,6,0,5,9,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159148 : Forces 13 101 11 [3,1,10,6,0,5,9,7,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step159149 : Forces 13 101 11 [3,1,0,6,10,5,9,7,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step159150 : Forces 13 101 11 [3,1,0,6,0,5,9,7,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step243141 : Forces 13 101 12 [3,1,0,6,0,5,9,7,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step243142 : Forces 13 101 12 [3,1,11,6,0,5,9,7,0,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step243143 : Forces 13 101 12 [3,1,0,6,11,5,9,7,0,8,10,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step243144 : Forces 13 101 12 [3,1,0,6,0,5,9,7,11,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step159151 : Forces 13 101 11 [3,1,0,6,0,5,9,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step243141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243142⟩, True.intro⟩, step243143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94764 : Forces 13 101 10 [3,1,0,6,0,5,9,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step159147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159148⟩, True.intro⟩, step159149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159150⟩, True.intro⟩, step159151⟩, True.intro⟩
  decide +kernel

theorem step94765 : Forces 13 101 10 [3,1,0,6,0,5,0,7,9,8,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step159152 : Forces 13 101 11 [3,1,0,6,0,5,0,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159153 : Forces 13 101 11 [3,1,10,6,0,5,0,7,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159154 : Forces 13 101 11 [3,1,0,6,10,5,0,7,0,8,9,2] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step159155 : Forces 13 101 11 [3,1,0,6,0,5,10,7,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step159156 : Forces 13 101 11 [3,1,0,6,0,5,0,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step94766 : Forces 13 101 10 [3,1,0,6,0,5,0,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step159152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159153⟩, True.intro⟩, step159154⟩, True.intro⟩, step159155⟩, True.intro⟩, step159156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46190 : Forces 13 101 9 [3,1,0,6,0,5,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step94761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94762⟩, True.intro⟩, step94763⟩, True.intro⟩, step94764⟩, True.intro⟩, step94765⟩, True.intro⟩, step94766⟩, True.intro⟩
  decide +kernel

theorem step94767 : Forces 13 101 10 [3,1,0,6,0,5,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94768 : Forces 13 101 10 [3,1,9,6,0,5,0,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94769 : Forces 13 101 10 [3,1,0,6,9,5,0,7,0,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step243145 : Forces 13 101 12 [3,1,0,6,0,5,9,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243146 : Forces 13 101 12 [3,1,11,6,0,5,9,7,0,0,8,2] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step243147 : Forces 13 101 12 [3,1,0,6,11,5,9,7,0,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step338895 : Forces 13 101 13 [3,1,0,6,0,5,9,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step338896 : Forces 13 101 13 [3,1,12,6,0,5,9,7,11,0,8,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step338897 : Forces 13 101 13 [3,1,0,6,12,5,9,7,11,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step338898 : Forces 13 101 13 [3,1,0,6,0,5,9,7,11,12,8,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step243148 : Forces 13 101 12 [3,1,0,6,0,5,9,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step338895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338896⟩, True.intro⟩, step338897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243149 : Forces 13 101 12 [3,1,0,6,0,5,9,7,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step159157 : Forces 13 101 11 [3,1,0,6,0,5,9,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step243145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243146⟩, True.intro⟩, step243147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243148⟩, step243149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94770 : Forces 13 101 10 [3,1,0,6,0,5,9,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159157
  decide +kernel

theorem step243150 : Forces 13 101 12 [3,1,0,6,0,5,0,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243151 : Forces 13 101 12 [3,1,11,6,0,5,0,7,9,0,8,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step243152 : Forces 13 101 12 [3,1,0,6,11,5,0,7,9,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step243153 : Forces 13 101 12 [3,1,0,6,0,5,11,7,9,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step338899 : Forces 13 101 13 [3,1,0,6,0,5,0,7,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step338900 : Forces 13 101 13 [3,1,12,6,0,5,0,7,9,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step398379 : Forces 13 101 14 [3,1,0,6,12,5,0,7,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step398380 : Forces 13 101 14 [3,1,13,6,12,5,0,7,9,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step398381 : Forces 13 101 14 [3,1,0,6,12,5,13,7,9,11,8,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step338901 : Forces 13 101 13 [3,1,0,6,12,5,0,7,9,11,8,2] [] Required := by
  refine splitGap ?_ step398379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338902 : Forces 13 101 13 [3,1,0,6,0,5,12,7,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step243154 : Forces 13 101 12 [3,1,0,6,0,5,0,7,9,11,8,2] [] Required := by
  refine splitGap ?_ step338899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338900⟩, True.intro⟩, step338901⟩, True.intro⟩, step338902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159158 : Forces 13 101 11 [3,1,0,6,0,5,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step243150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243151⟩, True.intro⟩, step243152⟩, True.intro⟩, step243153⟩, True.intro⟩, True.intro⟩, step243154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94771 : Forces 13 101 10 [3,1,0,6,0,5,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159158
  decide +kernel

theorem step243155 : Forces 13 101 12 [3,1,0,6,0,5,0,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243156 : Forces 13 101 12 [3,1,11,6,0,5,0,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step243157 : Forces 13 101 12 [3,1,0,6,11,5,0,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step338903 : Forces 13 101 13 [3,1,0,6,0,5,11,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step338904 : Forces 13 101 13 [3,1,12,6,0,5,11,7,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step338905 : Forces 13 101 13 [3,1,0,6,12,5,11,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step338906 : Forces 13 101 13 [3,1,0,6,0,5,11,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step243158 : Forces 13 101 12 [3,1,0,6,0,5,11,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step338903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338904⟩, True.intro⟩, step338905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338907 : Forces 13 101 13 [3,1,0,6,0,5,0,7,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step338908 : Forces 13 101 13 [3,1,12,6,0,5,0,7,11,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step338909 : Forces 13 101 13 [3,1,0,6,12,5,0,7,11,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step338910 : Forces 13 101 13 [3,1,0,6,0,5,12,7,11,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step243159 : Forces 13 101 12 [3,1,0,6,0,5,0,7,11,9,8,2] [] Required := by
  refine splitGap ?_ step338907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338908⟩, True.intro⟩, step338909⟩, True.intro⟩, step338910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159159 : Forces 13 101 11 [3,1,0,6,0,5,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step243155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243156⟩, True.intro⟩, step243157⟩, True.intro⟩, step243158⟩, True.intro⟩, step243159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94772 : Forces 13 101 10 [3,1,0,6,0,5,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159159
  decide +kernel

theorem step46191 : Forces 13 101 9 [3,1,0,6,0,5,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step94767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94768⟩, True.intro⟩, step94769⟩, True.intro⟩, step94770⟩, True.intro⟩, step94771⟩, step94772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20295 : Forces 13 101 8 [3,1,0,6,0,5,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step46185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46186⟩, True.intro⟩, step46187⟩, True.intro⟩, step46188⟩, True.intro⟩, step46189⟩, step46190⟩, step46191⟩, True.intro⟩
  decide +kernel

theorem step46192 : Forces 13 101 9 [3,1,0,6,0,5,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step46193 : Forces 13 101 9 [3,1,8,6,0,5,0,0,7,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0x659314932a92731118a40c51862882942),(171,p 0x659314932992731118a40c51862882942),(251,p 0x65931492a990730f14a40a51852882942),(164,p 0x32c98a4934c839878a520528c2944),(178,p 0xcb252924d320e61e2948),(105,p 0xcb252924d120e61a2948),(171,p 0x32c94a493448398314a),(181,p 0x32c94a493447398314a),(101,p 0xc98a513447398314a),(4,p 0xc98a511447398314a),(177,p 0xc96a511447398314a),(321,p 0x18b58739c294a)] ?_
  decide +kernel

theorem step46194 : Forces 13 101 9 [3,1,0,6,8,5,0,0,7,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step46195 : Forces 13 101 9 [3,1,0,6,0,5,8,0,7,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step46196 : Forces 13 101 9 [3,1,0,6,0,5,0,8,7,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step94773 : Forces 13 101 10 [3,1,0,6,0,5,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94774 : Forces 13 101 10 [3,1,9,6,0,5,0,0,7,8,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step94775 : Forces 13 101 10 [3,1,0,6,9,5,0,0,7,8,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step94776 : Forces 13 101 10 [3,1,0,6,0,5,9,0,7,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step94777 : Forces 13 101 10 [3,1,0,6,0,5,0,9,7,8,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step159160 : Forces 13 101 11 [3,1,0,6,0,5,0,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159161 : Forces 13 101 11 [3,1,10,6,0,5,0,0,7,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159162 : Forces 13 101 11 [3,1,0,6,10,5,0,0,7,8,9,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step159163 : Forces 13 101 11 [3,1,0,6,0,5,10,0,7,8,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step159164 : Forces 13 101 11 [3,1,0,6,0,5,0,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step94778 : Forces 13 101 10 [3,1,0,6,0,5,0,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step159160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159161⟩, True.intro⟩, step159162⟩, True.intro⟩, step159163⟩, step159164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46197 : Forces 13 101 9 [3,1,0,6,0,5,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step94773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94774⟩, True.intro⟩, step94775⟩, True.intro⟩, step94776⟩, step94777⟩, True.intro⟩, True.intro⟩, step94778⟩, True.intro⟩
  decide +kernel

theorem step94779 : Forces 13 101 10 [3,1,0,6,0,5,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94780 : Forces 13 101 10 [3,1,9,6,0,5,0,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step243160 : Forces 13 101 12 [3,1,0,6,9,5,0,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243161 : Forces 13 101 12 [3,1,11,6,9,5,0,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step243162 : Forces 13 101 12 [3,1,0,6,9,5,11,0,7,0,8,2] [] Required := by
  refine priced 10004 [(625,p 0xc98a4992907128309414420834618830c2),(313,p 0x32629254941c420c2c518820c2)] ?_
  decide +kernel

theorem step243163 : Forces 13 101 12 [3,1,0,6,9,5,0,11,7,0,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c834618828c2)] ?_
  decide +kernel

theorem step338911 : Forces 13 101 13 [3,1,0,6,9,5,0,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step338912 : Forces 13 101 13 [3,1,12,6,9,5,0,0,7,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step338913 : Forces 13 101 13 [3,1,0,6,9,5,12,0,7,11,8,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step338914 : Forces 13 101 13 [3,1,0,6,9,5,0,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step243164 : Forces 13 101 12 [3,1,0,6,9,5,0,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step338911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338913⟩, step338914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159165 : Forces 13 101 11 [3,1,0,6,9,5,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step243160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243162⟩, step243163⟩, True.intro⟩, step243164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94781 : Forces 13 101 10 [3,1,0,6,9,5,0,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159165
  decide +kernel

theorem step243165 : Forces 13 101 12 [3,1,0,6,0,5,9,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step243166 : Forces 13 101 12 [3,1,11,6,0,5,9,0,7,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step338915 : Forces 13 101 13 [3,1,0,6,11,5,9,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338916 : Forces 13 101 13 [3,1,12,6,11,5,9,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step338917 : Forces 13 101 13 [3,1,0,6,11,5,9,12,7,0,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step338918 : Forces 13 101 13 [3,1,0,6,11,5,9,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step243167 : Forces 13 101 12 [3,1,0,6,11,5,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step338915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338917⟩, True.intro⟩, step338918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338919 : Forces 13 101 13 [3,1,0,6,0,5,9,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step338920 : Forces 13 101 13 [3,1,12,6,0,5,9,11,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step338921 : Forces 13 101 13 [3,1,0,6,12,5,9,11,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step338922 : Forces 13 101 13 [3,1,0,6,0,5,9,11,7,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step243168 : Forces 13 101 12 [3,1,0,6,0,5,9,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step338919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338920⟩, True.intro⟩, step338921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243169 : Forces 13 101 12 [3,1,0,6,0,5,9,0,7,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159166 : Forces 13 101 11 [3,1,0,6,0,5,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step243165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243166⟩, True.intro⟩, step243167⟩, True.intro⟩, True.intro⟩, step243168⟩, True.intro⟩, step243169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94782 : Forces 13 101 10 [3,1,0,6,0,5,9,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159166
  decide +kernel

theorem step243170 : Forces 13 101 12 [3,1,0,6,0,5,0,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243171 : Forces 13 101 12 [3,1,11,6,0,5,0,9,7,0,8,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step243172 : Forces 13 101 12 [3,1,0,6,11,5,0,9,7,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step243173 : Forces 13 101 12 [3,1,0,6,0,5,11,9,7,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step338923 : Forces 13 101 13 [3,1,0,6,0,5,0,9,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step338924 : Forces 13 101 13 [3,1,12,6,0,5,0,9,7,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step338925 : Forces 13 101 13 [3,1,0,6,12,5,0,9,7,11,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step338926 : Forces 13 101 13 [3,1,0,6,0,5,12,9,7,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step243174 : Forces 13 101 12 [3,1,0,6,0,5,0,9,7,11,8,2] [] Required := by
  refine splitGap ?_ step338923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338924⟩, True.intro⟩, step338925⟩, True.intro⟩, step338926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159167 : Forces 13 101 11 [3,1,0,6,0,5,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step243170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243171⟩, True.intro⟩, step243172⟩, True.intro⟩, step243173⟩, True.intro⟩, True.intro⟩, step243174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94783 : Forces 13 101 10 [3,1,0,6,0,5,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159167
  decide +kernel

theorem step243175 : Forces 13 101 12 [3,1,0,6,0,5,0,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243176 : Forces 13 101 12 [3,1,11,6,0,5,0,0,7,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step243177 : Forces 13 101 12 [3,1,0,6,11,5,0,0,7,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step243178 : Forces 13 101 12 [3,1,0,6,0,5,11,0,7,9,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step243179 : Forces 13 101 12 [3,1,0,6,0,5,0,11,7,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159168 : Forces 13 101 11 [3,1,0,6,0,5,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step243175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243176⟩, True.intro⟩, step243177⟩, True.intro⟩, step243178⟩, step243179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94784 : Forces 13 101 10 [3,1,0,6,0,5,0,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159168
  decide +kernel

theorem step46198 : Forces 13 101 9 [3,1,0,6,0,5,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step94779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94780⟩, True.intro⟩, step94781⟩, True.intro⟩, step94782⟩, step94783⟩, True.intro⟩, step94784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20296 : Forces 13 101 8 [3,1,0,6,0,5,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step46192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46193⟩, True.intro⟩, step46194⟩, True.intro⟩, step46195⟩, step46196⟩, True.intro⟩, step46197⟩, step46198⟩, True.intro⟩
  decide +kernel

end Pure13L101
