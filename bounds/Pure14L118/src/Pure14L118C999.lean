import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22431 : Forces 14 118 10 [3,1,0,0,6,0,0,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa990628f34518828c2),(2,p 0xdaaaa688e628d24418820c2),(2,p 0xaa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step22432 : Forces 14 118 10 [3,1,9,0,6,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step22433 : Forces 14 118 10 [3,1,0,9,6,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step22434 : Forces 14 118 10 [3,1,0,0,6,9,0,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step42177 : Forces 14 118 11 [3,1,0,0,6,0,9,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42178 : Forces 14 118 11 [3,1,10,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(588,p 0x36daa4a0e44731468a41852082902),(294,p 0x36ba64a0e3c731458a41852082102),(294,p 0x1b55321071e318a2c420c2104),(1471,p 0x2a9a6420e3c63142108)] ?_
  decide +kernel

theorem step42179 : Forces 14 118 11 [3,1,0,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x36daa4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step42180 : Forces 14 118 11 [3,1,0,0,6,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x36daa4a0e250610828f2c518828c2),(222,p 0xdaa990838b1c318818c2),(1111,p 0xba6990838b1c318818c2),(667,p 0x154c84202108)] ?_
  decide +kernel

theorem step80607 : Forces 14 118 12 [3,1,0,0,6,0,9,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step80608 : Forces 14 118 12 [3,1,11,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step80609 : Forces 14 118 12 [3,1,0,11,6,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b6ca4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step80610 : Forces 14 118 12 [3,1,0,0,6,11,9,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0x1b6cb4a0524e25261292912c518828c2),(208,p 0x36a92940b1c318818c2),(1875,p 0x2e992940b1c318818c2),(625,p 0x5494a42908)] ?_
  decide +kernel

theorem step128655 : Forces 14 118 13 [3,1,0,0,6,0,9,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128656 : Forces 14 118 13 [3,1,12,0,6,0,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172619 : Forces 14 118 15 [3,1,0,12,6,0,9,10,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172620 : Forces 14 118 15 [3,1,14,12,6,0,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184638 : Forces 14 118 17 [3,1,0,12,6,14,9,10,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184639 : Forces 14 118 17 [3,1,16,12,6,14,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step184640 : Forces 14 118 17 [3,1,0,12,6,14,9,10,11,16,8,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step180283 : Forces 14 118 16 [3,1,0,12,6,14,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step184638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172621 : Forces 14 118 15 [3,1,0,12,6,14,9,10,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180283
  decide +kernel

theorem step172622 : Forces 14 118 15 [3,1,0,12,6,0,9,10,11,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step158571 : Forces 14 118 14 [3,1,0,12,6,0,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172620⟩, True.intro⟩, True.intro⟩, step172621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128657 : Forces 14 118 13 [3,1,0,12,6,0,9,10,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158571
  decide +kernel

theorem step128658 : Forces 14 118 13 [3,1,0,0,6,12,9,10,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step128659 : Forces 14 118 13 [3,1,0,0,6,0,9,10,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step80611 : Forces 14 118 12 [3,1,0,0,6,0,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step128655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128656⟩, step128657⟩, True.intro⟩, step128658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80612 : Forces 14 118 12 [3,1,0,0,6,0,9,10,0,11,8,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step42181 : Forces 14 118 11 [3,1,0,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80608⟩, step80609⟩, True.intro⟩, step80610⟩, True.intro⟩, True.intro⟩, step80611⟩, step80612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80613 : Forces 14 118 12 [3,1,0,0,6,0,9,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step80614 : Forces 14 118 12 [3,1,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step80615 : Forces 14 118 12 [3,1,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step80616 : Forces 14 118 12 [3,1,0,0,6,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b35492a4a0e250610828f2c518828c2),(834,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step128660 : Forces 14 118 13 [3,1,0,0,6,0,9,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128661 : Forces 14 118 13 [3,1,12,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128662 : Forces 14 118 13 [3,1,0,12,6,0,9,11,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step128663 : Forces 14 118 13 [3,1,0,0,6,12,9,11,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step128664 : Forces 14 118 13 [3,1,0,0,6,0,9,11,10,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step80617 : Forces 14 118 12 [3,1,0,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step128660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128661⟩, step128662⟩, True.intro⟩, step128663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80618 : Forces 14 118 12 [3,1,0,0,6,0,9,0,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42182 : Forces 14 118 11 [3,1,0,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step80613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80614⟩, step80615⟩, True.intro⟩, step80616⟩, True.intro⟩, step80617⟩, True.intro⟩, step80618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42183 : Forces 14 118 11 [3,1,0,0,6,0,9,0,0,10,8,5,2] [] Required := by
  refine priced 10000 [(588,p 0x1b5ca41c890628f2c518828c2),(196,p 0x1754941c890628d2c518828c2),(981,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22435 : Forces 14 118 10 [3,1,0,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42178⟩, step42179⟩, True.intro⟩, step42180⟩, True.intro⟩, step42181⟩, step42182⟩, step42183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42184 : Forces 14 118 11 [3,1,0,0,6,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step42185 : Forces 14 118 11 [3,1,10,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x36b94941344731458a41852082902),(526,p 0x2e99294113c63142108),(526,p 0xba64a504463182108),(527,p 0xaa64a504463182108)] ?_
  decide +kernel

theorem step42186 : Forces 14 118 11 [3,1,0,10,6,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x36d9494134c831439882c518828c2)] ?_
  decide +kernel

theorem step42187 : Forces 14 118 11 [3,1,0,0,6,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(392,p 0x36d9a941524e612729134618830c2),(196,p 0x36d96941320e610728f2c518828c2),(196,p 0x195494a088e730b1c318818c2),(981,p 0x174c94a088e730b1c318818c2),(196,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step80619 : Forces 14 118 12 [3,1,0,0,6,0,10,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step80620 : Forces 14 118 12 [3,1,11,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step128665 : Forces 14 118 13 [3,1,0,11,6,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128666 : Forces 14 118 13 [3,1,12,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128667 : Forces 14 118 13 [3,1,0,11,6,12,10,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step172623 : Forces 14 118 15 [3,1,0,11,6,0,10,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172624 : Forces 14 118 15 [3,1,14,11,6,0,10,9,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172625 : Forces 14 118 15 [3,1,0,11,6,14,10,9,12,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step172626 : Forces 14 118 15 [3,1,0,11,6,0,10,9,12,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step158572 : Forces 14 118 14 [3,1,0,11,6,0,10,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172624⟩, True.intro⟩, True.intro⟩, step172625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128668 : Forces 14 118 13 [3,1,0,11,6,0,10,9,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158572
  decide +kernel

theorem step128669 : Forces 14 118 13 [3,1,0,11,6,0,10,9,0,12,8,5,2] [] Required := by
  refine priced 10001 [(667,p 0x6cb4a0524e4c831439882c518828c2),(444,p 0x5ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step80621 : Forces 14 118 12 [3,1,0,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step128665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128666⟩, True.intro⟩, True.intro⟩, step128667⟩, True.intro⟩, True.intro⟩, step128668⟩, step128669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80622 : Forces 14 118 12 [3,1,0,0,6,11,10,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0x1b6cb4a0524e25261292912c518828c2),(208,p 0x36a92940b1c318818c2),(1875,p 0x2e992940b1c318818c2),(625,p 0x5494a42908)] ?_
  decide +kernel

theorem step128670 : Forces 14 118 13 [3,1,0,0,6,0,10,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128671 : Forces 14 118 13 [3,1,12,0,6,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172627 : Forces 14 118 15 [3,1,0,12,6,0,10,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172628 : Forces 14 118 15 [3,1,14,12,6,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172629 : Forces 14 118 15 [3,1,0,12,6,14,10,9,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step172630 : Forces 14 118 15 [3,1,0,12,6,0,10,9,11,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step158573 : Forces 14 118 14 [3,1,0,12,6,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172628⟩, True.intro⟩, True.intro⟩, step172629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128672 : Forces 14 118 13 [3,1,0,12,6,0,10,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158573
  decide +kernel

theorem step128673 : Forces 14 118 13 [3,1,0,0,6,12,10,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(588,p 0x366a92354814a39134618828c2),(1177,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step128674 : Forces 14 118 13 [3,1,0,0,6,0,10,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step80623 : Forces 14 118 12 [3,1,0,0,6,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step128670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128671⟩, step128672⟩, True.intro⟩, step128673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80624 : Forces 14 118 12 [3,1,0,0,6,0,10,9,0,11,8,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step42188 : Forces 14 118 11 [3,1,0,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80620⟩, step80621⟩, True.intro⟩, step80622⟩, True.intro⟩, True.intro⟩, step80623⟩, step80624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80625 : Forces 14 118 12 [3,1,0,0,6,0,0,9,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step80626 : Forces 14 118 12 [3,1,11,0,6,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step80627 : Forces 14 118 12 [3,1,0,11,6,0,0,9,10,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x1b35491aa4154c9314418834618830c2),(667,p 0x1b354916a4134c831439882c518828c2),(444,p 0xa52889a318a1c318818c2)] ?_
  decide +kernel

theorem step80628 : Forces 14 118 12 [3,1,0,0,6,11,0,9,10,0,8,5,2] [] Required := by
  refine priced 10006 [(556,p 0x1b35491aa41524e612729134618830c2),(833,p 0x5ca52488e730b1c318818c2),(278,p 0xa52888e730b1c318818c2)] ?_
  decide +kernel

theorem step128675 : Forces 14 118 13 [3,1,0,0,6,0,11,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128676 : Forces 14 118 13 [3,1,12,0,6,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128677 : Forces 14 118 13 [3,1,0,12,6,0,11,9,10,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5245a904c831439882c518828c2),(477,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step128678 : Forces 14 118 13 [3,1,0,0,6,12,11,9,10,0,8,5,2] [] Required := by
  refine priced 9999 [(588,p 0x366a92354814a39134618828c2),(1177,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step128679 : Forces 14 118 13 [3,1,0,0,6,0,11,9,10,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step80629 : Forces 14 118 12 [3,1,0,0,6,0,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step128675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128676⟩, step128677⟩, True.intro⟩, step128678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80630 : Forces 14 118 12 [3,1,0,0,6,0,0,9,10,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step42189 : Forces 14 118 11 [3,1,0,0,6,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step80625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80626⟩, step80627⟩, True.intro⟩, step80628⟩, step80629⟩, True.intro⟩, True.intro⟩, step80630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42190 : Forces 14 118 11 [3,1,0,0,6,0,0,9,0,10,8,5,2] [] Required := by
  refine priced 9999 [(648,p 0x1b2d282a890628f2c518828c2),(185,p 0x1929282688e628d2c518828c2),(93,p 0x1525282288e628d24418820c2),(648,p 0x1525282278e628b1c318818c2)] ?_
  decide +kernel

theorem step22436 : Forces 14 118 10 [3,1,0,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42185⟩, step42186⟩, True.intro⟩, step42187⟩, step42188⟩, True.intro⟩, step42189⟩, step42190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42191 : Forces 14 118 11 [3,1,0,0,6,0,0,0,9,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step42192 : Forces 14 118 11 [3,1,10,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 2 [(1,p 0x16a5113c63182908),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step42193 : Forces 14 118 11 [3,1,0,10,6,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9255344831439882c518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step80631 : Forces 14 118 12 [3,1,0,0,6,10,0,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step80632 : Forces 14 118 12 [3,1,11,0,6,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step80633 : Forces 14 118 12 [3,1,0,11,6,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492e992730839439c834618828c2),(1,p 0x1b35492e992730839439c82c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step128680 : Forces 14 118 13 [3,1,0,0,6,10,11,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step128681 : Forces 14 118 13 [3,1,12,0,6,10,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128682 : Forces 14 118 13 [3,1,0,12,6,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd524b9483894184a0a2c518828c2),(667,p 0x6cd524a928389418420a2c518828c2),(333,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step128683 : Forces 14 118 13 [3,1,0,0,6,10,11,12,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step128684 : Forces 14 118 13 [3,1,0,0,6,10,11,0,9,12,8,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step80634 : Forces 14 118 12 [3,1,0,0,6,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step128680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128681⟩, step128682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128683⟩, True.intro⟩, step128684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128685 : Forces 14 118 13 [3,1,0,0,6,10,0,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step128686 : Forces 14 118 13 [3,1,12,0,6,10,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128687 : Forces 14 118 13 [3,1,0,12,6,10,0,11,9,0,8,5,2] [] Required := by
  refine priced 9999 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839439c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step172631 : Forces 14 118 15 [3,1,0,0,6,10,12,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step172632 : Forces 14 118 15 [3,1,14,0,6,10,12,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172633 : Forces 14 118 15 [3,1,0,14,6,10,12,11,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step172634 : Forces 14 118 15 [3,1,0,0,6,10,12,11,9,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step158574 : Forces 14 118 14 [3,1,0,0,6,10,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172632⟩, step172633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128688 : Forces 14 118 13 [3,1,0,0,6,10,12,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158574
  decide +kernel

theorem step128689 : Forces 14 118 13 [3,1,0,0,6,10,0,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step80635 : Forces 14 118 12 [3,1,0,0,6,10,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step128685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128686⟩, step128687⟩, True.intro⟩, True.intro⟩, step128688⟩, True.intro⟩, True.intro⟩, step128689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80636 : Forces 14 118 12 [3,1,0,0,6,10,0,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step42194 : Forces 14 118 11 [3,1,0,0,6,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step80631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80632⟩, step80633⟩, True.intro⟩, True.intro⟩, step80634⟩, step80635⟩, True.intro⟩, step80636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80637 : Forces 14 118 12 [3,1,0,0,6,0,10,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step80638 : Forces 14 118 12 [3,1,11,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step80639 : Forces 14 118 12 [3,1,0,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step128690 : Forces 14 118 13 [3,1,0,0,6,11,10,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step128691 : Forces 14 118 13 [3,1,12,0,6,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128692 : Forces 14 118 13 [3,1,0,12,6,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd524b9483894184a0a2c518828c2),(667,p 0x6cd524a928389418420a2c518828c2),(333,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step128693 : Forces 14 118 13 [3,1,0,0,6,11,10,12,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step128694 : Forces 14 118 13 [3,1,0,0,6,11,10,0,9,12,8,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step80640 : Forces 14 118 12 [3,1,0,0,6,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step128690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128691⟩, step128692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128693⟩, True.intro⟩, step128694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128695 : Forces 14 118 13 [3,1,0,0,6,0,10,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128696 : Forces 14 118 13 [3,1,12,0,6,0,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128697 : Forces 14 118 13 [3,1,0,12,6,0,10,11,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5245a904c831439882c518828c2),(477,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172635 : Forces 14 118 15 [3,1,0,0,6,12,10,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step172636 : Forces 14 118 15 [3,1,14,0,6,12,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172637 : Forces 14 118 15 [3,1,0,14,6,12,10,11,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step172638 : Forces 14 118 15 [3,1,0,0,6,12,10,11,9,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step158575 : Forces 14 118 14 [3,1,0,0,6,12,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172636⟩, step172637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128698 : Forces 14 118 13 [3,1,0,0,6,12,10,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158575
  decide +kernel

theorem step128699 : Forces 14 118 13 [3,1,0,0,6,0,10,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step80641 : Forces 14 118 12 [3,1,0,0,6,0,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step128695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128696⟩, step128697⟩, True.intro⟩, step128698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80642 : Forces 14 118 12 [3,1,0,0,6,0,10,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42195 : Forces 14 118 11 [3,1,0,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step80637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80638⟩, step80639⟩, True.intro⟩, step80640⟩, True.intro⟩, step80641⟩, True.intro⟩, step80642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80643 : Forces 14 118 12 [3,1,0,0,6,0,0,10,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step80644 : Forces 14 118 12 [3,1,11,0,6,0,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step80645 : Forces 14 118 12 [3,1,0,11,6,0,0,10,9,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x1b35491aa4154c9314418834618830c2),(667,p 0x1b354916a4134c831439882c518828c2),(444,p 0xa52889a318a1c318818c2)] ?_
  decide +kernel

theorem step128700 : Forces 14 118 13 [3,1,0,0,6,11,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step128701 : Forces 14 118 13 [3,1,12,0,6,11,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128702 : Forces 14 118 13 [3,1,0,12,6,11,0,10,9,0,8,5,2] [] Required := by
  refine priced 9999 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839439c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step172639 : Forces 14 118 15 [3,1,0,0,6,11,12,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step172640 : Forces 14 118 15 [3,1,14,0,6,11,12,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172641 : Forces 14 118 15 [3,1,0,14,6,11,12,10,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step172642 : Forces 14 118 15 [3,1,0,0,6,11,12,10,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step158576 : Forces 14 118 14 [3,1,0,0,6,11,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172640⟩, step172641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128703 : Forces 14 118 13 [3,1,0,0,6,11,12,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158576
  decide +kernel

theorem step128704 : Forces 14 118 13 [3,1,0,0,6,11,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step80646 : Forces 14 118 12 [3,1,0,0,6,11,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step128700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128701⟩, step128702⟩, True.intro⟩, True.intro⟩, step128703⟩, True.intro⟩, True.intro⟩, step128704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128705 : Forces 14 118 13 [3,1,0,0,6,0,11,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128706 : Forces 14 118 13 [3,1,12,0,6,0,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128707 : Forces 14 118 13 [3,1,0,12,6,0,11,10,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5245a904c831439882c518828c2),(477,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172643 : Forces 14 118 15 [3,1,0,0,6,12,11,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step172644 : Forces 14 118 15 [3,1,14,0,6,12,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184641 : Forces 14 118 17 [3,1,0,14,6,12,11,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184642 : Forces 14 118 17 [3,1,16,14,6,12,11,10,9,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 30 ?_
  decide +kernel

theorem step184643 : Forces 14 118 17 [3,1,0,14,6,12,11,10,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step180284 : Forces 14 118 16 [3,1,0,14,6,12,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step184641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172645 : Forces 14 118 15 [3,1,0,14,6,12,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180284
  decide +kernel

theorem step172646 : Forces 14 118 15 [3,1,0,0,6,12,11,10,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step158577 : Forces 14 118 14 [3,1,0,0,6,12,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172644⟩, step172645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128708 : Forces 14 118 13 [3,1,0,0,6,12,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158577
  decide +kernel

theorem step128709 : Forces 14 118 13 [3,1,0,0,6,0,11,10,9,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step80647 : Forces 14 118 12 [3,1,0,0,6,0,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step128705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128706⟩, step128707⟩, True.intro⟩, step128708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80648 : Forces 14 118 12 [3,1,0,0,6,0,0,10,9,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step42196 : Forces 14 118 11 [3,1,0,0,6,0,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step80643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80644⟩, step80645⟩, True.intro⟩, step80646⟩, step80647⟩, True.intro⟩, True.intro⟩, step80648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42197 : Forces 14 118 11 [3,1,0,0,6,0,0,0,9,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step22437 : Forces 14 118 10 [3,1,0,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step42191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42192⟩, step42193⟩, True.intro⟩, step42194⟩, step42195⟩, step42196⟩, True.intro⟩, step42197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22438 : Forces 14 118 10 [3,1,0,0,6,0,0,0,0,9,8,5,2] [] Required := by
  refine priced 10000 [(500,p 0x36baa990628f34518828c2),(167,p 0x36aa6890628f2c518828c2),(166,p 0x32aa688e628d2c518828c2),(667,p 0x2a9a278e628b1c318818c2)] ?_
  decide +kernel

theorem step12130 : Forces 14 118 9 [3,1,0,0,6,0,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step22431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22432⟩, step22433⟩, True.intro⟩, step22434⟩, step22435⟩, step22436⟩, step22437⟩, step22438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12131 : Forces 14 118 9 [3,1,0,0,0,6,0,0,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f34518828c2),(2,p 0x36daaaa641cc3cd24418820c2),(2,p 0x36aa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12132 : Forces 14 118 9 [3,1,8,0,0,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54d11ce7162108)] ?_
  decide +kernel

end Pure14L118
