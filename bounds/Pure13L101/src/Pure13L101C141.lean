import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23964 : Forces 13 101 9 [1,2,0,7,0,6,0,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23965 : Forces 13 101 9 [1,2,8,7,0,6,0,5,0,0,0,4] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step23966 : Forces 13 101 9 [1,2,0,7,8,6,0,5,0,0,0,4] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step23967 : Forces 13 101 9 [1,2,0,7,0,6,8,5,0,0,0,4] [] Required := by
  refine priced 10000 [(217,p 0x65964c4a05a4e292622414834618830c2),(218,p 0x65964c4a05a4e292622414834518828c2),(869,p 0x32caa525025271e314824418820c2),(435,p 0x2e5294)] ?_
  decide +kernel

theorem step23968 : Forces 13 101 9 [1,2,0,7,0,6,0,5,8,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step53628 : Forces 13 101 10 [1,2,0,7,0,6,0,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53629 : Forces 13 101 10 [1,2,9,7,0,6,0,5,0,8,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step53630 : Forces 13 101 10 [1,2,0,7,9,6,0,5,0,8,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step53631 : Forces 13 101 10 [1,2,0,7,0,6,9,5,0,8,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464c4a0524e25262241482c518828c2),(953,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53632 : Forces 13 101 10 [1,2,0,7,0,6,0,5,9,8,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step104593 : Forces 13 101 11 [1,2,0,7,0,6,0,5,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104594 : Forces 13 101 11 [1,2,10,7,0,6,0,5,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104595 : Forces 13 101 11 [1,2,0,7,10,6,0,5,0,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104596 : Forces 13 101 11 [1,2,0,7,0,6,10,5,0,8,9,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104597 : Forces 13 101 11 [1,2,0,7,0,6,0,5,10,8,9,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step53633 : Forces 13 101 10 [1,2,0,7,0,6,0,5,0,8,9,4] [] Required := by
  refine splitGap ?_ step104593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104594⟩, True.intro⟩, step104595⟩, True.intro⟩, step104596⟩, True.intro⟩, step104597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23969 : Forces 13 101 9 [1,2,0,7,0,6,0,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step53628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53629⟩, True.intro⟩, step53630⟩, True.intro⟩, step53631⟩, True.intro⟩, step53632⟩, True.intro⟩, step53633⟩, True.intro⟩
  decide +kernel

theorem step53634 : Forces 13 101 10 [1,2,0,7,0,6,0,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53635 : Forces 13 101 10 [1,2,9,7,0,6,0,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53636 : Forces 13 101 10 [1,2,0,7,9,6,0,5,0,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step104598 : Forces 13 101 11 [1,2,0,7,0,6,9,5,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step104599 : Forces 13 101 11 [1,2,10,7,0,6,9,5,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104600 : Forces 13 101 11 [1,2,0,7,10,6,9,5,0,0,8,4] [] Required := by
  refine priced 9999 [(417,p 0x659312816938a4984a4a3c718838c2),(416,p 0x32c96940a49c4a4c2c518828c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step104601 : Forces 13 101 11 [1,2,0,7,0,6,9,5,10,0,8,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step170210 : Forces 13 101 12 [1,2,0,7,0,6,9,5,0,10,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170211 : Forces 13 101 12 [1,2,11,7,0,6,9,5,0,10,8,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step170212 : Forces 13 101 12 [1,2,0,7,11,6,9,5,0,10,8,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step170213 : Forces 13 101 12 [1,2,0,7,0,6,9,5,11,10,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step104602 : Forces 13 101 11 [1,2,0,7,0,6,9,5,0,10,8,4] [] Required := by
  refine splitGap ?_ step170210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170211⟩, True.intro⟩, step170212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53637 : Forces 13 101 10 [1,2,0,7,0,6,9,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step104598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104599⟩, True.intro⟩, step104600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104601⟩, step104602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104603 : Forces 13 101 11 [1,2,0,7,0,6,0,5,9,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104604 : Forces 13 101 11 [1,2,10,7,0,6,0,5,9,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104605 : Forces 13 101 11 [1,2,0,7,10,6,0,5,9,0,8,4] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520b94730939441c834618830c2),(416,p 0xc98a48c520a92730839439c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step104606 : Forces 13 101 11 [1,2,0,7,0,6,10,5,9,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step104607 : Forces 13 101 11 [1,2,0,7,0,6,0,5,9,10,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step53638 : Forces 13 101 10 [1,2,0,7,0,6,0,5,9,0,8,4] [] Required := by
  refine splitGap ?_ step104603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104604⟩, True.intro⟩, step104605⟩, True.intro⟩, step104606⟩, True.intro⟩, True.intro⟩, step104607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104608 : Forces 13 101 11 [1,2,0,7,0,6,0,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104609 : Forces 13 101 11 [1,2,10,7,0,6,0,5,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104610 : Forces 13 101 11 [1,2,0,7,10,6,0,5,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104611 : Forces 13 101 11 [1,2,0,7,0,6,10,5,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104612 : Forces 13 101 11 [1,2,0,7,0,6,0,5,10,9,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step53639 : Forces 13 101 10 [1,2,0,7,0,6,0,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step104608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104609⟩, True.intro⟩, step104610⟩, True.intro⟩, step104611⟩, True.intro⟩, step104612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23970 : Forces 13 101 9 [1,2,0,7,0,6,0,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step53634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53635⟩, True.intro⟩, step53636⟩, True.intro⟩, step53637⟩, True.intro⟩, step53638⟩, step53639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10903 : Forces 13 101 8 [1,2,0,7,0,6,0,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step23964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23965⟩, True.intro⟩, step23966⟩, True.intro⟩, step23967⟩, True.intro⟩, step23968⟩, step23969⟩, step23970⟩, True.intro⟩
  decide +kernel

theorem step23971 : Forces 13 101 9 [1,2,0,0,7,6,0,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23972 : Forces 13 101 9 [1,2,8,0,7,6,0,5,0,0,0,4] [] Required := by
  refine priced 9999 [(769,p 0x65964c4a0a92730839478c41862083102),(1539,p 0x195494a439ce),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step23973 : Forces 13 101 9 [1,2,0,8,7,6,0,5,0,0,0,4] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step23974 : Forces 13 101 9 [1,2,0,0,7,6,8,5,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step23975 : Forces 13 101 9 [1,2,0,0,7,6,0,5,8,0,0,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step53640 : Forces 13 101 10 [1,2,0,0,7,6,0,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step53641 : Forces 13 101 10 [1,2,9,0,7,6,0,5,0,8,0,4] [] Required := by
  refine priced 9999 [(769,p 0x3262d464c4a0a92730839478c41862083102),(1539,p 0x18b5894a439ce),(769,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step53642 : Forces 13 101 10 [1,2,0,9,7,6,0,5,0,8,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step53643 : Forces 13 101 10 [1,2,0,0,7,6,9,5,0,8,0,4] [] Required := by
  refine priced 9997 [(526,p 0x3262d464c4a05a4e29261292913c618830c2),(527,p 0x64c5a8a92940b1c318818c2),(526,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53644 : Forces 13 101 10 [1,2,0,0,7,6,0,5,9,8,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step53645 : Forces 13 101 10 [1,2,0,0,7,6,0,5,0,8,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step23976 : Forces 13 101 9 [1,2,0,0,7,6,0,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step53640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53641⟩, step53642⟩, True.intro⟩, True.intro⟩, step53643⟩, True.intro⟩, step53644⟩, True.intro⟩, step53645⟩, True.intro⟩
  decide +kernel

theorem step53646 : Forces 13 101 10 [1,2,0,0,7,6,0,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step53647 : Forces 13 101 10 [1,2,9,0,7,6,0,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53648 : Forces 13 101 10 [1,2,0,9,7,6,0,5,0,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step53649 : Forces 13 101 10 [1,2,0,0,7,6,9,5,0,0,8,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step104613 : Forces 13 101 11 [1,2,0,0,7,6,0,5,9,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step104614 : Forces 13 101 11 [1,2,10,0,7,6,0,5,9,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104615 : Forces 13 101 11 [1,2,0,10,7,6,0,5,9,0,8,4] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520b94730939441c834618830c2),(416,p 0xc98a48c520a92730839439c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step104616 : Forces 13 101 11 [1,2,0,0,7,6,10,5,9,0,8,4] [] Required := by
  refine priced 9999 [(230,p 0x64c5246290314716a3133c718838c2),(919,p 0x19314914a40d24418820c2),(345,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step104617 : Forces 13 101 11 [1,2,0,0,7,6,0,5,9,10,8,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step53650 : Forces 13 101 10 [1,2,0,0,7,6,0,5,9,0,8,4] [] Required := by
  refine splitGap ?_ step104613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104614⟩, step104615⟩, True.intro⟩, True.intro⟩, step104616⟩, True.intro⟩, True.intro⟩, step104617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104618 : Forces 13 101 11 [1,2,0,0,7,6,0,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step104619 : Forces 13 101 11 [1,2,10,0,7,6,0,5,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104620 : Forces 13 101 11 [1,2,0,10,7,6,0,5,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104621 : Forces 13 101 11 [1,2,0,0,7,6,10,5,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step170214 : Forces 13 101 12 [1,2,0,0,7,6,0,5,10,9,8,4] [11] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step170215 : Forces 13 101 12 [1,2,11,0,7,6,0,5,10,9,8,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step170216 : Forces 13 101 12 [1,2,0,11,7,6,0,5,10,9,8,4] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step170217 : Forces 13 101 12 [1,2,0,0,7,6,11,5,10,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step104622 : Forces 13 101 11 [1,2,0,0,7,6,0,5,10,9,8,4] [] Required := by
  refine splitGap ?_ step170214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170215⟩, step170216⟩, True.intro⟩, True.intro⟩, step170217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53651 : Forces 13 101 10 [1,2,0,0,7,6,0,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step104618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104619⟩, step104620⟩, True.intro⟩, True.intro⟩, step104621⟩, True.intro⟩, step104622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23977 : Forces 13 101 9 [1,2,0,0,7,6,0,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step53646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53647⟩, step53648⟩, True.intro⟩, True.intro⟩, step53649⟩, True.intro⟩, step53650⟩, step53651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10904 : Forces 13 101 8 [1,2,0,0,7,6,0,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step23971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23972⟩, step23973⟩, True.intro⟩, True.intro⟩, step23974⟩, True.intro⟩, step23975⟩, step23976⟩, step23977⟩, True.intro⟩
  decide +kernel

theorem step23978 : Forces 13 101 9 [1,2,0,0,0,6,7,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step23979 : Forces 13 101 9 [1,2,8,0,0,6,7,5,0,0,0,4] [] Required := by
  refine priced 9996 [(175,p 0x65964c4a05a4e29262688e41872083902),(1053,p 0x32caa525025271e58841842082102),(877,p 0x1965325281a2908)] ?_
  decide +kernel

theorem step23980 : Forces 13 101 9 [1,2,0,8,0,6,7,5,0,0,0,4] [] Required := by
  refine priced 10000 [(217,p 0x65964c4a05a4e292622414834618830c2),(218,p 0x65964c4a05a4e292622414834518828c2),(869,p 0x32caa525025271e314824418820c2),(435,p 0x2e5294)] ?_
  decide +kernel

theorem step23981 : Forces 13 101 9 [1,2,0,0,8,6,7,5,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step23982 : Forces 13 101 9 [1,2,0,0,0,6,7,5,8,0,0,4] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step53652 : Forces 13 101 10 [1,2,0,0,0,6,7,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step53653 : Forces 13 101 10 [1,2,9,0,0,6,7,5,0,8,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step53654 : Forces 13 101 10 [1,2,0,9,0,6,7,5,0,8,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464c4a0524e25262241482c518828c2),(953,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53655 : Forces 13 101 10 [1,2,0,0,9,6,7,5,0,8,0,4] [] Required := by
  refine priced 9997 [(526,p 0x3262d464c4a05a4e29261292913c618830c2),(527,p 0x64c5a8a92940b1c318818c2),(526,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53656 : Forces 13 101 10 [1,2,0,0,0,6,7,5,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step53657 : Forces 13 101 10 [1,2,0,0,0,6,7,5,0,8,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23983 : Forces 13 101 9 [1,2,0,0,0,6,7,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step53652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53653⟩, step53654⟩, step53655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53656⟩, True.intro⟩, step53657⟩, True.intro⟩
  decide +kernel

theorem step23984 : Forces 13 101 9 [1,2,0,0,0,6,7,5,0,0,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step10905 : Forces 13 101 8 [1,2,0,0,0,6,7,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step23978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23979⟩, step23980⟩, step23981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23982⟩, step23983⟩, step23984⟩, True.intro⟩
  decide +kernel

theorem step23985 : Forces 13 101 9 [1,2,0,0,0,6,0,5,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23986 : Forces 13 101 9 [1,2,8,0,0,6,0,5,7,0,0,4] [] Required := by
  refine priced 9998 [(476,p 0x659314918a41528e62678c41862083102),(476,p 0x6592d4914a41320e61a58841842082102),(1429,p 0x3252941ce7162108),(476,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step23987 : Forces 13 101 9 [1,2,0,8,0,6,0,5,7,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23988 : Forces 13 101 9 [1,2,0,0,8,6,0,5,7,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step23989 : Forces 13 101 9 [1,2,0,0,0,6,8,5,7,0,0,4] [] Required := by
  refine priced 10002 [(250,p 0x659314918a40b51c528c4d13c618830c2),(438,p 0x659314916a40a51c528c4cd24418820c2),(187,p 0xcb262923cd24418820c2),(500,p 0xcae52923cb24418820c2)] ?_
  decide +kernel

theorem step23990 : Forces 13 101 9 [1,2,0,0,0,6,0,5,7,8,0,4] [] Required := by
  refine priced 80 [(3,p 0x64c5a862d231682a49cc44d34618830c2),(2,p 0x64c5a862d231682a49cc44d2c418820c2),(5,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step23991 : Forces 13 101 9 [1,2,0,0,0,6,0,5,7,0,8,4] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step10906 : Forces 13 101 8 [1,2,0,0,0,6,0,5,7,0,0,4] [] Required := by
  refine splitGap ?_ step23985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23986⟩, step23987⟩, step23988⟩, True.intro⟩, step23989⟩, True.intro⟩, True.intro⟩, step23990⟩, step23991⟩, True.intro⟩
  decide +kernel

theorem step23992 : Forces 13 101 9 [1,2,0,0,0,6,0,5,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step53658 : Forces 13 101 10 [1,2,8,0,0,6,0,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step53659 : Forces 13 101 10 [1,2,8,9,0,6,0,5,0,7,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step53660 : Forces 13 101 10 [1,2,8,0,9,6,0,5,0,7,0,4] [] Required := by
  refine priced 10003 [(741,p 0x3262d464c4a0a94730839478c41862083102),(370,p 0x19316a2a4a504473982108),(741,p 0xb5ac39ce),(1852,p 0x5ad6)] ?_
  decide +kernel

theorem step53661 : Forces 13 101 10 [1,2,8,0,0,6,9,5,0,7,0,4] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(833,p 0xc98b51325281a2908)] ?_
  decide +kernel

theorem step53662 : Forces 13 101 10 [1,2,8,0,0,6,0,5,9,7,0,4] [] Required := by
  refine priced 9999 [(339,p 0x3262d4316918b41524e62268c41862083102),(847,p 0x19316a18b49320e61e68841842082102),(339,p 0xc96b51120e61a2108),(170,p 0x325ad41ce71a2108),(339,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step53663 : Forces 13 101 10 [1,2,8,0,0,6,0,5,0,7,9,4] [] Required := by
  refine priced 5 [(1,p 0xa94941120e61a58841842082102),(1,p 0x12948739c314a)] ?_
  decide +kernel

theorem step23993 : Forces 13 101 9 [1,2,8,0,0,6,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step53658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53659⟩, step53660⟩, True.intro⟩, step53661⟩, True.intro⟩, step53662⟩, True.intro⟩, step53663⟩, True.intro⟩
  decide +kernel

theorem step53664 : Forces 13 101 10 [1,2,0,8,0,6,0,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53665 : Forces 13 101 10 [1,2,9,8,0,6,0,5,0,7,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step53666 : Forces 13 101 10 [1,2,0,8,9,6,0,5,0,7,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step104623 : Forces 13 101 11 [1,2,0,8,0,6,9,5,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104624 : Forces 13 101 11 [1,2,10,8,0,6,9,5,0,7,0,4] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step104625 : Forces 13 101 11 [1,2,0,8,10,6,9,5,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step104626 : Forces 13 101 11 [1,2,0,8,0,6,9,5,10,7,0,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step104627 : Forces 13 101 11 [1,2,0,8,0,6,9,5,0,7,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step53667 : Forces 13 101 10 [1,2,0,8,0,6,9,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step104623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104624⟩, True.intro⟩, step104625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104626⟩, True.intro⟩, step104627⟩, True.intro⟩
  decide +kernel

theorem step53668 : Forces 13 101 10 [1,2,0,8,0,6,0,5,9,7,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step104628 : Forces 13 101 11 [1,2,0,8,0,6,0,5,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104629 : Forces 13 101 11 [1,2,10,8,0,6,0,5,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104630 : Forces 13 101 11 [1,2,0,8,10,6,0,5,0,7,9,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step104631 : Forces 13 101 11 [1,2,0,8,0,6,10,5,0,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step104632 : Forces 13 101 11 [1,2,0,8,0,6,0,5,10,7,9,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step53669 : Forces 13 101 10 [1,2,0,8,0,6,0,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step104628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104629⟩, True.intro⟩, step104630⟩, True.intro⟩, step104631⟩, True.intro⟩, step104632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23994 : Forces 13 101 9 [1,2,0,8,0,6,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step53664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53665⟩, True.intro⟩, step53666⟩, True.intro⟩, step53667⟩, True.intro⟩, step53668⟩, True.intro⟩, step53669⟩, True.intro⟩
  decide +kernel

theorem step53670 : Forces 13 101 10 [1,2,0,0,8,6,0,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step104633 : Forces 13 101 11 [1,2,9,0,8,6,0,5,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step104634 : Forces 13 101 11 [1,2,9,10,8,6,0,5,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step104635 : Forces 13 101 11 [1,2,9,0,8,6,10,5,0,7,0,4] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94940a49c68a41852082902),(1539,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step104636 : Forces 13 101 11 [1,2,9,0,8,6,0,5,10,7,0,4] [] Required := by
  refine priced 16 [(1,p 0x19316a18b48c5a0a92730839468c41862083102),(2,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step104637 : Forces 13 101 11 [1,2,9,0,8,6,0,5,0,7,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step53671 : Forces 13 101 10 [1,2,9,0,8,6,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step104633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104634⟩, True.intro⟩, True.intro⟩, step104635⟩, True.intro⟩, step104636⟩, True.intro⟩, step104637⟩, True.intro⟩
  decide +kernel

theorem step53672 : Forces 13 101 10 [1,2,0,9,8,6,0,5,0,7,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step53673 : Forces 13 101 10 [1,2,0,0,8,6,9,5,0,7,0,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step53674 : Forces 13 101 10 [1,2,0,0,8,6,0,5,9,7,0,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step104638 : Forces 13 101 11 [1,2,0,0,8,6,0,5,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step104639 : Forces 13 101 11 [1,2,10,0,8,6,0,5,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104640 : Forces 13 101 11 [1,2,0,10,8,6,0,5,0,7,9,4] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step104641 : Forces 13 101 11 [1,2,0,0,8,6,10,5,0,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step104642 : Forces 13 101 11 [1,2,0,0,8,6,0,5,10,7,9,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step53675 : Forces 13 101 10 [1,2,0,0,8,6,0,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step104638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104639⟩, step104640⟩, True.intro⟩, True.intro⟩, step104641⟩, True.intro⟩, step104642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23995 : Forces 13 101 9 [1,2,0,0,8,6,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step53670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53671⟩, step53672⟩, True.intro⟩, True.intro⟩, step53673⟩, True.intro⟩, step53674⟩, True.intro⟩, step53675⟩, True.intro⟩
  decide +kernel

theorem step53676 : Forces 13 101 10 [1,2,0,0,0,6,8,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step53677 : Forces 13 101 10 [1,2,9,0,0,6,8,5,0,7,0,4] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(833,p 0xc98b51325281a2908)] ?_
  decide +kernel

theorem step104643 : Forces 13 101 11 [1,2,0,9,0,6,8,5,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104644 : Forces 13 101 11 [1,2,10,9,0,6,8,5,0,7,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104645 : Forces 13 101 11 [1,2,0,9,10,6,8,5,0,7,0,4] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step104646 : Forces 13 101 11 [1,2,0,9,0,6,8,5,10,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step104647 : Forces 13 101 11 [1,2,0,9,0,6,8,5,0,7,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step53678 : Forces 13 101 10 [1,2,0,9,0,6,8,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step104643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104644⟩, True.intro⟩, step104645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104646⟩, True.intro⟩, step104647⟩, True.intro⟩
  decide +kernel

theorem step53679 : Forces 13 101 10 [1,2,0,0,9,6,8,5,0,7,0,4] [] Required := by
  refine priced 9997 [(526,p 0x3262d464c4a05a4e29261292913c618830c2),(527,p 0x64c5a8a92940b1c318818c2),(526,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53680 : Forces 13 101 10 [1,2,0,0,0,6,8,5,9,7,0,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step53681 : Forces 13 101 10 [1,2,0,0,0,6,8,5,0,7,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23996 : Forces 13 101 9 [1,2,0,0,0,6,8,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step53676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53677⟩, step53678⟩, step53679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53680⟩, True.intro⟩, step53681⟩, True.intro⟩
  decide +kernel

theorem step23997 : Forces 13 101 9 [1,2,0,0,0,6,0,5,8,7,0,4] [] Required := by
  refine priced 80 [(3,p 0x64c5a862d231682a49cc44d34618830c2),(2,p 0x64c5a862d231682a49cc44d2c418820c2),(5,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step53682 : Forces 13 101 10 [1,2,0,0,0,6,0,5,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step53683 : Forces 13 101 10 [1,2,9,0,0,6,0,5,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step104648 : Forces 13 101 11 [1,2,0,9,0,6,0,5,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104649 : Forces 13 101 11 [1,2,10,9,0,6,0,5,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104650 : Forces 13 101 11 [1,2,0,9,10,6,0,5,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step104651 : Forces 13 101 11 [1,2,0,9,0,6,10,5,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step104652 : Forces 13 101 11 [1,2,0,9,0,6,0,5,10,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53684 : Forces 13 101 10 [1,2,0,9,0,6,0,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step104648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104649⟩, True.intro⟩, step104650⟩, True.intro⟩, step104651⟩, True.intro⟩, step104652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53685 : Forces 13 101 10 [1,2,0,0,9,6,0,5,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step53686 : Forces 13 101 10 [1,2,0,0,0,6,9,5,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step53687 : Forces 13 101 10 [1,2,0,0,0,6,0,5,9,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23998 : Forces 13 101 9 [1,2,0,0,0,6,0,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step53682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53683⟩, step53684⟩, step53685⟩, True.intro⟩, step53686⟩, True.intro⟩, step53687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10907 : Forces 13 101 8 [1,2,0,0,0,6,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step23992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23993⟩, step23994⟩, step23995⟩, True.intro⟩, step23996⟩, True.intro⟩, step23997⟩, True.intro⟩, step23998⟩, True.intro⟩
  decide +kernel

end Pure13L101
