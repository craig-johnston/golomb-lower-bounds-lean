import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46730 : Forces 13 101 9 [3,1,0,7,0,6,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step46731 : Forces 13 101 9 [3,1,8,7,0,6,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step46732 : Forces 13 101 9 [3,1,0,7,8,6,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step95876 : Forces 13 101 10 [3,1,0,7,0,6,8,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step95877 : Forces 13 101 10 [3,1,9,7,0,6,8,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step95878 : Forces 13 101 10 [3,1,0,7,9,6,8,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step95879 : Forces 13 101 10 [3,1,0,7,0,6,8,5,9,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step160558 : Forces 13 101 11 [3,1,0,7,0,6,8,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160559 : Forces 13 101 11 [3,1,10,7,0,6,8,5,0,9,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step160560 : Forces 13 101 11 [3,1,0,7,10,6,8,5,0,9,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160561 : Forces 13 101 11 [3,1,0,7,0,6,8,5,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step160562 : Forces 13 101 11 [3,1,0,7,0,6,8,5,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step95880 : Forces 13 101 10 [3,1,0,7,0,6,8,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step160558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160559⟩, True.intro⟩, step160560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160561⟩, True.intro⟩, step160562⟩, True.intro⟩
  decide +kernel

theorem step160563 : Forces 13 101 11 [3,1,0,7,0,6,8,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step160564 : Forces 13 101 11 [3,1,10,7,0,6,8,5,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160565 : Forces 13 101 11 [3,1,0,7,10,6,8,5,0,0,9,2] [] Required := by
  refine priced 33 [(2,p 0x32c98940a49c4a4c34618830c2),(1,p 0x32c98940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step160566 : Forces 13 101 11 [3,1,0,7,0,6,8,5,10,0,9,2] [] Required := by
  refine priced 10004 [(263,p 0xc98a48c520628e294626414834618830c2),(176,p 0x64c5246290294722394824418820c2),(965,p 0x32529229481e314824418820c2)] ?_
  decide +kernel

theorem step160567 : Forces 13 101 11 [3,1,0,7,0,6,8,5,0,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step95881 : Forces 13 101 10 [3,1,0,7,0,6,8,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step160563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160564⟩, True.intro⟩, step160565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160566⟩, step160567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46733 : Forces 13 101 9 [3,1,0,7,0,6,8,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step95876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95877⟩, True.intro⟩, step95878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95879⟩, step95880⟩, step95881⟩, True.intro⟩
  decide +kernel

theorem step95882 : Forces 13 101 10 [3,1,0,7,0,6,0,5,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95883 : Forces 13 101 10 [3,1,9,7,0,6,0,5,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step95884 : Forces 13 101 10 [3,1,0,7,9,6,0,5,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step95885 : Forces 13 101 10 [3,1,0,7,0,6,9,5,8,0,0,2] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step95886 : Forces 13 101 10 [3,1,0,7,0,6,0,5,8,9,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step160568 : Forces 13 101 11 [3,1,0,7,0,6,0,5,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160569 : Forces 13 101 11 [3,1,10,7,0,6,0,5,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160570 : Forces 13 101 11 [3,1,0,7,10,6,0,5,8,0,9,2] [] Required := by
  refine priced 33 [(2,p 0xc98a48c520a92730839441c834618830c2),(1,p 0xc98a48c520a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step160571 : Forces 13 101 11 [3,1,0,7,0,6,10,5,8,0,9,2] [] Required := by
  refine priced 10004 [(263,p 0xc98a48c520628e294626414834618830c2),(176,p 0x64c5246290294722394824418820c2),(965,p 0x32529229481e314824418820c2)] ?_
  decide +kernel

theorem step160572 : Forces 13 101 11 [3,1,0,7,0,6,0,5,8,10,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834618828c2),(1,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step95887 : Forces 13 101 10 [3,1,0,7,0,6,0,5,8,0,9,2] [] Required := by
  refine splitGap ?_ step160568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160569⟩, True.intro⟩, step160570⟩, True.intro⟩, step160571⟩, True.intro⟩, True.intro⟩, step160572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46734 : Forces 13 101 9 [3,1,0,7,0,6,0,5,8,0,0,2] [] Required := by
  refine splitGap ?_ step95882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95883⟩, True.intro⟩, step95884⟩, True.intro⟩, step95885⟩, True.intro⟩, True.intro⟩, step95886⟩, step95887⟩, True.intro⟩
  decide +kernel

theorem step95888 : Forces 13 101 10 [3,1,0,7,0,6,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95889 : Forces 13 101 10 [3,1,9,7,0,6,0,5,0,8,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step95890 : Forces 13 101 10 [3,1,0,7,9,6,0,5,0,8,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step160573 : Forces 13 101 11 [3,1,0,7,0,6,9,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160574 : Forces 13 101 11 [3,1,10,7,0,6,9,5,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step160575 : Forces 13 101 11 [3,1,0,7,10,6,9,5,0,8,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160576 : Forces 13 101 11 [3,1,0,7,0,6,9,5,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step160577 : Forces 13 101 11 [3,1,0,7,0,6,9,5,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step95891 : Forces 13 101 10 [3,1,0,7,0,6,9,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step160573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160574⟩, True.intro⟩, step160575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160576⟩, True.intro⟩, step160577⟩, True.intro⟩
  decide +kernel

theorem step95892 : Forces 13 101 10 [3,1,0,7,0,6,0,5,9,8,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step160578 : Forces 13 101 11 [3,1,0,7,0,6,0,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160579 : Forces 13 101 11 [3,1,10,7,0,6,0,5,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160580 : Forces 13 101 11 [3,1,0,7,10,6,0,5,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step341156 : Forces 13 101 13 [3,1,0,7,0,6,10,5,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341157 : Forces 13 101 13 [3,1,12,7,0,6,10,5,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step341158 : Forces 13 101 13 [3,1,0,7,12,6,10,5,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step341159 : Forces 13 101 13 [3,1,0,7,0,6,10,5,12,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step245179 : Forces 13 101 12 [3,1,0,7,0,6,10,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step341156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341157⟩, True.intro⟩, step341158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160581 : Forces 13 101 11 [3,1,0,7,0,6,10,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step245179
  decide +kernel

theorem step160582 : Forces 13 101 11 [3,1,0,7,0,6,0,5,10,8,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834618828c2),(1,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step95893 : Forces 13 101 10 [3,1,0,7,0,6,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step160578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160579⟩, True.intro⟩, step160580⟩, True.intro⟩, step160581⟩, True.intro⟩, step160582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46735 : Forces 13 101 9 [3,1,0,7,0,6,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step95888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95889⟩, True.intro⟩, step95890⟩, True.intro⟩, step95891⟩, True.intro⟩, step95892⟩, True.intro⟩, step95893⟩, True.intro⟩
  decide +kernel

theorem step95894 : Forces 13 101 10 [3,1,0,7,0,6,0,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95895 : Forces 13 101 10 [3,1,9,7,0,6,0,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95896 : Forces 13 101 10 [3,1,0,7,9,6,0,5,0,0,8,2] [] Required := by
  refine priced 9998 [(167,p 0x1964c4a0c94730939449c834618830c2),(666,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step245180 : Forces 13 101 12 [3,1,0,7,0,6,9,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step245181 : Forces 13 101 12 [3,1,11,7,0,6,9,5,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step245182 : Forces 13 101 12 [3,1,0,7,11,6,9,5,0,0,8,2] [] Required := by
  refine priced 9997 [(278,p 0x659312816938a4984a4a34618830c2),(555,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step341160 : Forces 13 101 13 [3,1,0,7,0,6,9,5,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341161 : Forces 13 101 13 [3,1,12,7,0,6,9,5,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341162 : Forces 13 101 13 [3,1,0,7,12,6,9,5,11,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step341163 : Forces 13 101 13 [3,1,0,7,0,6,9,5,11,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step245183 : Forces 13 101 12 [3,1,0,7,0,6,9,5,11,0,8,2] [] Required := by
  refine splitGap ?_ step341160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341161⟩, True.intro⟩, step341162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341164 : Forces 13 101 13 [3,1,0,7,0,6,9,5,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341165 : Forces 13 101 13 [3,1,12,7,0,6,9,5,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step341166 : Forces 13 101 13 [3,1,0,7,12,6,9,5,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step341167 : Forces 13 101 13 [3,1,0,7,0,6,9,5,12,11,8,2] [] Required := by
  refine priced 10000 [(513,p 0x2241482c518828c2),(833,p 0x1e314824418820c2),(64,p 0x16294824418820c2),(32,p 0x162948)] ?_
  decide +kernel

theorem step245184 : Forces 13 101 12 [3,1,0,7,0,6,9,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step341164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341165⟩, True.intro⟩, step341166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160583 : Forces 13 101 11 [3,1,0,7,0,6,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step245180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245181⟩, True.intro⟩, step245182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245183⟩, step245184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95897 : Forces 13 101 10 [3,1,0,7,0,6,9,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160583
  decide +kernel

theorem step245185 : Forces 13 101 12 [3,1,0,7,0,6,0,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245186 : Forces 13 101 12 [3,1,11,7,0,6,0,5,9,0,8,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step245187 : Forces 13 101 12 [3,1,0,7,11,6,0,5,9,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xc98a48c520a92730839439c834618828c2)] ?_
  decide +kernel

theorem step341168 : Forces 13 101 13 [3,1,0,7,0,6,11,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341169 : Forces 13 101 13 [3,1,12,7,0,6,11,5,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step341170 : Forces 13 101 13 [3,1,0,7,12,6,11,5,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step341171 : Forces 13 101 13 [3,1,0,7,0,6,11,5,9,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step245188 : Forces 13 101 12 [3,1,0,7,0,6,11,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step341168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341169⟩, True.intro⟩, step341170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341172 : Forces 13 101 13 [3,1,0,7,0,6,0,5,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step341173 : Forces 13 101 13 [3,1,12,7,0,6,0,5,9,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step341174 : Forces 13 101 13 [3,1,0,7,12,6,0,5,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step341175 : Forces 13 101 13 [3,1,0,7,0,6,12,5,9,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step245189 : Forces 13 101 12 [3,1,0,7,0,6,0,5,9,11,8,2] [] Required := by
  refine splitGap ?_ step341172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341173⟩, True.intro⟩, step341174⟩, True.intro⟩, step341175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160584 : Forces 13 101 11 [3,1,0,7,0,6,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step245185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245186⟩, True.intro⟩, step245187⟩, True.intro⟩, step245188⟩, True.intro⟩, True.intro⟩, step245189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95898 : Forces 13 101 10 [3,1,0,7,0,6,0,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160584
  decide +kernel

theorem step245190 : Forces 13 101 12 [3,1,0,7,0,6,0,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245191 : Forces 13 101 12 [3,1,11,7,0,6,0,5,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step245192 : Forces 13 101 12 [3,1,0,7,11,6,0,5,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step245193 : Forces 13 101 12 [3,1,0,7,0,6,11,5,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step341176 : Forces 13 101 13 [3,1,0,7,0,6,0,5,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step341177 : Forces 13 101 13 [3,1,12,7,0,6,0,5,11,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step341178 : Forces 13 101 13 [3,1,0,7,12,6,0,5,11,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step341179 : Forces 13 101 13 [3,1,0,7,0,6,12,5,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step245194 : Forces 13 101 12 [3,1,0,7,0,6,0,5,11,9,8,2] [] Required := by
  refine splitGap ?_ step341176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341177⟩, True.intro⟩, step341178⟩, True.intro⟩, step341179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160585 : Forces 13 101 11 [3,1,0,7,0,6,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step245190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245191⟩, True.intro⟩, step245192⟩, True.intro⟩, step245193⟩, True.intro⟩, step245194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95899 : Forces 13 101 10 [3,1,0,7,0,6,0,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step160585
  decide +kernel

theorem step46736 : Forces 13 101 9 [3,1,0,7,0,6,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step95894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95895⟩, True.intro⟩, step95896⟩, True.intro⟩, step95897⟩, True.intro⟩, step95898⟩, step95899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20421 : Forces 13 101 8 [3,1,0,7,0,6,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step46730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46731⟩, True.intro⟩, step46732⟩, True.intro⟩, step46733⟩, True.intro⟩, step46734⟩, step46735⟩, step46736⟩, True.intro⟩
  decide +kernel

theorem step46737 : Forces 13 101 9 [3,1,0,0,7,6,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step46738 : Forces 13 101 9 [3,1,8,0,7,6,0,5,0,0,0,2] [] Required := by
  refine priced 9999 [(312,p 0x65964c4a0a92730939478c41862083102),(157,p 0x65964b4a0992730839468c41862082902),(468,p 0x6595ca4a0990730839468a41852082902),(2032,p 0x195494a439ce)] ?_
  decide +kernel

theorem step46739 : Forces 13 101 9 [3,1,0,8,7,6,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step46740 : Forces 13 101 9 [3,1,0,0,7,6,8,5,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step46741 : Forces 13 101 9 [3,1,0,0,7,6,0,5,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step95900 : Forces 13 101 10 [3,1,0,0,7,6,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step95901 : Forces 13 101 10 [3,1,9,0,7,6,0,5,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step95902 : Forces 13 101 10 [3,1,0,9,7,6,0,5,0,8,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step95903 : Forces 13 101 10 [3,1,0,0,7,6,9,5,0,8,0,2] [] Required := by
  refine priced 10006 [(417,p 0x3262d464c4a0624e292612929134618830c2),(139,p 0x19316a326250292712931134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step95904 : Forces 13 101 10 [3,1,0,0,7,6,0,5,9,8,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step160586 : Forces 13 101 11 [3,1,0,0,7,6,0,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step160587 : Forces 13 101 11 [3,1,10,0,7,6,0,5,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160588 : Forces 13 101 11 [3,1,0,10,7,6,0,5,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step160589 : Forces 13 101 11 [3,1,0,0,7,6,10,5,0,8,9,2] [] Required := by
  refine priced 10006 [(556,p 0x64c4a05a4e292612929134618830c2),(1111,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step160590 : Forces 13 101 11 [3,1,0,0,7,6,0,5,10,8,9,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step95905 : Forces 13 101 10 [3,1,0,0,7,6,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step160586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160587⟩, step160588⟩, True.intro⟩, True.intro⟩, step160589⟩, True.intro⟩, step160590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46742 : Forces 13 101 9 [3,1,0,0,7,6,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step95900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95901⟩, step95902⟩, True.intro⟩, True.intro⟩, step95903⟩, True.intro⟩, step95904⟩, True.intro⟩, step95905⟩, True.intro⟩
  decide +kernel

theorem step95906 : Forces 13 101 10 [3,1,0,0,7,6,0,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step95907 : Forces 13 101 10 [3,1,9,0,7,6,0,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95908 : Forces 13 101 10 [3,1,0,9,7,6,0,5,0,0,8,2] [] Required := by
  refine priced 9998 [(167,p 0x1964c4a0c94730939449c834618830c2),(666,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step95909 : Forces 13 101 10 [3,1,0,0,7,6,9,5,0,0,8,2] [] Required := by
  refine priced 10002 [(244,p 0x1964c4a0624e312614929344818838c2),(244,p 0x1964c4a0524e25261292912c518828c2),(1219,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step245195 : Forces 13 101 12 [3,1,0,0,7,6,0,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245196 : Forces 13 101 12 [3,1,11,0,7,6,0,5,9,0,8,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step245197 : Forces 13 101 12 [3,1,0,11,7,6,0,5,9,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xc98a48c520a92730839439c834618828c2)] ?_
  decide +kernel

theorem step245198 : Forces 13 101 12 [3,1,0,0,7,6,11,5,9,0,8,2] [] Required := by
  refine priced 9998 [(238,p 0x326292314814a38f34618828c2),(714,p 0x326292314814a38f2c518828c2),(477,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step341180 : Forces 13 101 13 [3,1,0,0,7,6,0,5,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step341181 : Forces 13 101 13 [3,1,12,0,7,6,0,5,9,11,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step341182 : Forces 13 101 13 [3,1,0,12,7,6,0,5,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step341183 : Forces 13 101 13 [3,1,0,0,7,6,12,5,9,11,8,2] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step245199 : Forces 13 101 12 [3,1,0,0,7,6,0,5,9,11,8,2] [] Required := by
  refine splitGap ?_ step341180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341181⟩, step341182⟩, True.intro⟩, True.intro⟩, step341183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160591 : Forces 13 101 11 [3,1,0,0,7,6,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step245195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245196⟩, step245197⟩, True.intro⟩, True.intro⟩, step245198⟩, True.intro⟩, True.intro⟩, step245199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95910 : Forces 13 101 10 [3,1,0,0,7,6,0,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160591
  decide +kernel

theorem step245200 : Forces 13 101 12 [3,1,0,0,7,6,0,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step430510 : Forces 13 101 15 [3,1,11,0,7,6,0,5,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step430511 : Forces 13 101 15 [3,1,11,14,7,6,0,5,0,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step430512 : Forces 13 101 15 [3,1,11,0,7,6,14,5,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step430513 : Forces 13 101 15 [3,1,11,0,7,6,0,5,14,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step399821 : Forces 13 101 14 [3,1,11,0,7,6,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step430510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430511⟩, True.intro⟩, True.intro⟩, step430512⟩, True.intro⟩, step430513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341184 : Forces 13 101 13 [3,1,11,0,7,6,0,5,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step399821
  decide +kernel

theorem step245201 : Forces 13 101 12 [3,1,11,0,7,6,0,5,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step341184
  decide +kernel

theorem step341185 : Forces 13 101 13 [3,1,0,11,7,6,0,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341186 : Forces 13 101 13 [3,1,12,11,7,6,0,5,0,9,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step341187 : Forces 13 101 13 [3,1,0,11,7,6,12,5,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step341188 : Forces 13 101 13 [3,1,0,11,7,6,0,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step245202 : Forces 13 101 12 [3,1,0,11,7,6,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step341185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341187⟩, True.intro⟩, step341188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245203 : Forces 13 101 12 [3,1,0,0,7,6,11,5,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step341189 : Forces 13 101 13 [3,1,0,0,7,6,0,5,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step341190 : Forces 13 101 13 [3,1,12,0,7,6,0,5,11,9,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341191 : Forces 13 101 13 [3,1,0,12,7,6,0,5,11,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step341192 : Forces 13 101 13 [3,1,0,0,7,6,12,5,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step245204 : Forces 13 101 12 [3,1,0,0,7,6,0,5,11,9,8,2] [] Required := by
  refine splitGap ?_ step341189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341190⟩, step341191⟩, True.intro⟩, True.intro⟩, step341192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160592 : Forces 13 101 11 [3,1,0,0,7,6,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step245200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245201⟩, step245202⟩, True.intro⟩, True.intro⟩, step245203⟩, True.intro⟩, step245204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95911 : Forces 13 101 10 [3,1,0,0,7,6,0,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step160592
  decide +kernel

theorem step46743 : Forces 13 101 9 [3,1,0,0,7,6,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step95906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95907⟩, step95908⟩, True.intro⟩, True.intro⟩, step95909⟩, True.intro⟩, step95910⟩, step95911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20422 : Forces 13 101 8 [3,1,0,0,7,6,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step46737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46738⟩, step46739⟩, True.intro⟩, True.intro⟩, step46740⟩, True.intro⟩, step46741⟩, step46742⟩, step46743⟩, True.intro⟩
  decide +kernel

theorem step46744 : Forces 13 101 9 [3,1,0,0,0,6,7,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step46745 : Forces 13 101 9 [3,1,8,0,0,6,7,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step95912 : Forces 13 101 10 [3,1,0,8,0,6,7,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step95913 : Forces 13 101 10 [3,1,9,8,0,6,7,5,0,0,0,2] [] Required := by
  refine collision 1 4 5 8 18 ?_
  decide +kernel

theorem step95914 : Forces 13 101 10 [3,1,0,8,9,6,7,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step95915 : Forces 13 101 10 [3,1,0,8,0,6,7,5,9,0,0,2] [] Required := by
  refine priced 9996 [(103,p 0x32c98a48c520628e31462a494844818838c2),(35,p 0x32c98a48c520628e2d4626494844818838c2),(103,p 0x32c98a48c520628e2d4626494834618830c2),(1069,p 0x65931491e314824418820c2)] ?_
  decide +kernel

theorem step95916 : Forces 13 101 10 [3,1,0,8,0,6,7,5,0,9,0,2] [] Required := by
  refine priced 9996 [(333,p 0x3262d464c4a0624e292626414834618830c2),(1000,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step160593 : Forces 13 101 11 [3,1,0,8,0,6,7,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step160594 : Forces 13 101 11 [3,1,10,8,0,6,7,5,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160595 : Forces 13 101 11 [3,1,0,8,10,6,7,5,0,0,9,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step160596 : Forces 13 101 11 [3,1,0,8,0,6,7,5,10,0,9,2] [] Required := by
  refine priced 9999 [(147,p 0xc98a48c520628e31462649483c718830c2),(1029,p 0x326292294822314824418820c2),(589,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step430514 : Forces 13 101 15 [3,1,0,8,0,6,7,5,0,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430515 : Forces 13 101 15 [3,1,14,8,0,6,7,5,0,10,9,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step443750 : Forces 13 101 16 [3,1,0,8,14,6,7,5,0,10,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443751 : Forces 13 101 16 [3,1,15,8,14,6,7,5,0,10,9,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step443752 : Forces 13 101 16 [3,1,0,8,14,6,7,5,15,10,9,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step430516 : Forces 13 101 15 [3,1,0,8,14,6,7,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step443750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430517 : Forces 13 101 15 [3,1,0,8,0,6,7,5,14,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step399822 : Forces 13 101 14 [3,1,0,8,0,6,7,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step430514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430515⟩, True.intro⟩, step430516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341193 : Forces 13 101 13 [3,1,0,8,0,6,7,5,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step399822
  decide +kernel

theorem step245205 : Forces 13 101 12 [3,1,0,8,0,6,7,5,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step341193
  decide +kernel

theorem step160597 : Forces 13 101 11 [3,1,0,8,0,6,7,5,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step245205
  decide +kernel

theorem step95917 : Forces 13 101 10 [3,1,0,8,0,6,7,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step160593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160594⟩, True.intro⟩, step160595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160596⟩, step160597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46746 : Forces 13 101 9 [3,1,0,8,0,6,7,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step95912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95913⟩, True.intro⟩, step95914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95915⟩, step95916⟩, step95917⟩, True.intro⟩
  decide +kernel

theorem step46747 : Forces 13 101 9 [3,1,0,0,8,6,7,5,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step46748 : Forces 13 101 9 [3,1,0,0,0,6,7,5,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step95918 : Forces 13 101 10 [3,1,0,0,0,6,7,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step95919 : Forces 13 101 10 [3,1,9,0,0,6,7,5,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step160598 : Forces 13 101 11 [3,1,0,9,0,6,7,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160599 : Forces 13 101 11 [3,1,10,9,0,6,7,5,0,8,0,2] [] Required := by
  refine priced 10002 [(57,p 0x19316a326250312718931524a41051882884142),(852,p 0x3262d454a4a0524e25261e3148),(1477,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step160600 : Forces 13 101 11 [3,1,0,9,10,6,7,5,0,8,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160601 : Forces 13 101 11 [3,1,0,9,0,6,7,5,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step160602 : Forces 13 101 11 [3,1,0,9,0,6,7,5,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step95920 : Forces 13 101 10 [3,1,0,9,0,6,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step160598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160599⟩, True.intro⟩, step160600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160601⟩, True.intro⟩, step160602⟩, True.intro⟩
  decide +kernel

theorem step95921 : Forces 13 101 10 [3,1,0,0,9,6,7,5,0,8,0,2] [] Required := by
  refine priced 10006 [(417,p 0x3262d464c4a0624e292612929134618830c2),(139,p 0x19316a326250292712931134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step95922 : Forces 13 101 10 [3,1,0,0,0,6,7,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step160603 : Forces 13 101 11 [3,1,0,0,0,6,7,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step160604 : Forces 13 101 11 [3,1,10,0,0,6,7,5,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step430518 : Forces 13 101 15 [3,1,0,10,0,6,7,5,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430519 : Forces 13 101 15 [3,1,14,10,0,6,7,5,0,8,9,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step443753 : Forces 13 101 16 [3,1,0,10,14,6,7,5,0,8,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443754 : Forces 13 101 16 [3,1,15,10,14,6,7,5,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step443755 : Forces 13 101 16 [3,1,0,10,14,6,7,5,15,8,9,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step430520 : Forces 13 101 15 [3,1,0,10,14,6,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step443753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430521 : Forces 13 101 15 [3,1,0,10,0,6,7,5,14,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step399823 : Forces 13 101 14 [3,1,0,10,0,6,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step430518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430519⟩, True.intro⟩, step430520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341194 : Forces 13 101 13 [3,1,0,10,0,6,7,5,0,8,9,2] [] Required := by
  refine advance 5 7 ?_ step399823
  decide +kernel

theorem step245206 : Forces 13 101 12 [3,1,0,10,0,6,7,5,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step341194
  decide +kernel

theorem step160605 : Forces 13 101 11 [3,1,0,10,0,6,7,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step245206
  decide +kernel

theorem step160606 : Forces 13 101 11 [3,1,0,0,10,6,7,5,0,8,9,2] [] Required := by
  refine priced 10007 [(213,p 0x64c4a0624e31261492933c718838c2),(213,p 0x64c4a0624e29261292933c718830c2),(1276,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step160607 : Forces 13 101 11 [3,1,0,0,0,6,7,5,10,8,9,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step95923 : Forces 13 101 10 [3,1,0,0,0,6,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step160603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160604⟩, step160605⟩, step160606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46749 : Forces 13 101 9 [3,1,0,0,0,6,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step95918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95919⟩, step95920⟩, step95921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95922⟩, True.intro⟩, step95923⟩, True.intro⟩
  decide +kernel

theorem step95924 : Forces 13 101 10 [3,1,0,0,0,6,7,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step95925 : Forces 13 101 10 [3,1,9,0,0,6,7,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step245207 : Forces 13 101 12 [3,1,0,9,0,6,7,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step245208 : Forces 13 101 12 [3,1,11,9,0,6,7,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step245209 : Forces 13 101 12 [3,1,0,9,11,6,7,5,0,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0x659312818938a4984a4a3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step245210 : Forces 13 101 12 [3,1,0,9,0,6,7,5,11,0,8,2] [] Required := by
  refine priced 9996 [(79,p 0xc98a48c520628e314626494834618830c2),(238,p 0xc98a48c520528e294626414834618830c2),(1032,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step430522 : Forces 13 101 15 [3,1,0,9,0,6,7,5,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430523 : Forces 13 101 15 [3,1,14,9,0,6,7,5,0,11,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step443756 : Forces 13 101 16 [3,1,0,9,14,6,7,5,0,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443757 : Forces 13 101 16 [3,1,15,9,14,6,7,5,0,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step443758 : Forces 13 101 16 [3,1,0,9,14,6,7,5,15,11,8,2] [] Required := by
  refine collision 3 7 8 12 36 ?_
  decide +kernel

theorem step430524 : Forces 13 101 15 [3,1,0,9,14,6,7,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step443756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430525 : Forces 13 101 15 [3,1,0,9,0,6,7,5,14,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step399824 : Forces 13 101 14 [3,1,0,9,0,6,7,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step430522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430523⟩, True.intro⟩, step430524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341195 : Forces 13 101 13 [3,1,0,9,0,6,7,5,0,11,8,2] [] Required := by
  refine advance 5 7 ?_ step399824
  decide +kernel

theorem step245211 : Forces 13 101 12 [3,1,0,9,0,6,7,5,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step341195
  decide +kernel

theorem step160608 : Forces 13 101 11 [3,1,0,9,0,6,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step245207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245208⟩, True.intro⟩, step245209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245210⟩, step245211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95926 : Forces 13 101 10 [3,1,0,9,0,6,7,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160608
  decide +kernel

theorem step95927 : Forces 13 101 10 [3,1,0,0,9,6,7,5,0,0,8,2] [] Required := by
  refine priced 10002 [(244,p 0x1964c4a0624e312614929344818838c2),(244,p 0x1964c4a0524e25261292912c518828c2),(1219,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step95928 : Forces 13 101 10 [3,1,0,0,0,6,7,5,9,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95929 : Forces 13 101 10 [3,1,0,0,0,6,7,5,0,9,8,2] [] Required := by
  refine priced 10004 [(556,p 0xc96940a49c4a4c44f24418820c2),(2222,p 0x264a503491c318818c2),(1666,p 0x162108),(2223,p 0x2108)] ?_
  decide +kernel

theorem step46750 : Forces 13 101 9 [3,1,0,0,0,6,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step95924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95925⟩, step95926⟩, step95927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95928⟩, step95929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20423 : Forces 13 101 8 [3,1,0,0,0,6,7,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step46744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46745⟩, step46746⟩, step46747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46748⟩, step46749⟩, step46750⟩, True.intro⟩
  decide +kernel

end Pure13L101
