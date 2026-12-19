import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46137 : Forces 13 101 9 [3,1,0,0,5,7,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step46138 : Forces 13 101 9 [3,1,8,0,5,7,0,0,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step46139 : Forces 13 101 9 [3,1,0,8,5,7,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8cb2a92730839441c834618830c2),(179,p 0x64c5a8caa890730739439c82c518820c2),(536,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step46140 : Forces 13 101 9 [3,1,0,0,5,7,8,0,0,6,0,2] [] Required := by
  refine priced 101 [(4,p 0x64c5a8cb2620e29061482913c718830c2),(1,p 0x19316a2e990838d1c318818c2),(5,p 0x19316a2a990838d1c318818c2),(1,p 0x19316a2a890838d1c318818c2),(5,p 0x19316a2a890838b1c318818c2),(3,p 0x64c5a8a90840b1c318818c2)] ?_
  decide +kernel

theorem step94614 : Forces 13 101 10 [3,1,0,0,5,7,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94615 : Forces 13 101 10 [3,1,9,0,5,7,0,8,0,6,0,2] [] Required := by
  refine priced 10001 [(385,p 0x3262d464c4a0a94730939478c41862083102),(384,p 0x3262d464a4a0990730839478c41862083102),(2308,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step94616 : Forces 13 101 10 [3,1,0,9,5,7,0,8,0,6,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step94617 : Forces 13 101 10 [3,1,0,0,5,7,9,8,0,6,0,2] [] Required := by
  refine priced 9999 [(588,p 0x19316a326250292712931134618828c2),(1177,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step94618 : Forces 13 101 10 [3,1,0,0,5,7,0,8,9,6,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316918b41528e612728f34618830c2),(555,p 0x19316a18b4911ce60e728d1c318818c2),(556,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step158897 : Forces 13 101 11 [3,1,0,0,5,7,0,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step158898 : Forces 13 101 11 [3,1,10,0,5,7,0,8,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158899 : Forces 13 101 11 [3,1,0,10,5,7,0,8,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step158900 : Forces 13 101 11 [3,1,0,0,5,7,10,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step158901 : Forces 13 101 11 [3,1,0,0,5,7,0,8,10,6,9,2] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step94619 : Forces 13 101 10 [3,1,0,0,5,7,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step158897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158898⟩, step158899⟩, True.intro⟩, True.intro⟩, step158900⟩, True.intro⟩, step158901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46141 : Forces 13 101 9 [3,1,0,0,5,7,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step94614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94615⟩, step94616⟩, True.intro⟩, True.intro⟩, step94617⟩, True.intro⟩, step94618⟩, True.intro⟩, step94619⟩, True.intro⟩
  decide +kernel

theorem step94620 : Forces 13 101 10 [3,1,0,0,5,7,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step94621 : Forces 13 101 10 [3,1,9,0,5,7,0,0,8,6,0,2] [] Required := by
  refine priced 9999 [(588,p 0x3262d4316932a94730939478c41862083102),(98,p 0x3262d431692a990730739468c41862083102),(589,p 0xc96b5113c73982108),(588,p 0x325ad444739c2108),(588,p 0x316b2239ce)] ?_
  decide +kernel

theorem step94622 : Forces 13 101 10 [3,1,0,9,5,7,0,0,8,6,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step94623 : Forces 13 101 10 [3,1,0,0,5,7,9,0,8,6,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316932520e290612828f34618830c2),(555,p 0xc98b50c5a4990838d1c318818c2),(556,p 0x19316a12840b1c318818c2)] ?_
  decide +kernel

theorem step94624 : Forces 13 101 10 [3,1,0,0,5,7,0,9,8,6,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316918b41528e612728f34618830c2),(555,p 0x19316a18b4911ce60e728d1c318818c2),(556,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step94625 : Forces 13 101 10 [3,1,0,0,5,7,0,0,8,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x5511ce60e728d1c318818c2),(1,p 0x54f1ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46142 : Forces 13 101 9 [3,1,0,0,5,7,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step94620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94621⟩, step94622⟩, True.intro⟩, True.intro⟩, step94623⟩, step94624⟩, True.intro⟩, True.intro⟩, step94625⟩, True.intro⟩
  decide +kernel

theorem step94626 : Forces 13 101 10 [3,1,0,0,5,7,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step94627 : Forces 13 101 10 [3,1,9,0,5,7,0,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94628 : Forces 13 101 10 [3,1,0,9,5,7,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step94629 : Forces 13 101 10 [3,1,0,0,5,7,9,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step242719 : Forces 13 101 12 [3,1,0,0,5,7,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step242720 : Forces 13 101 12 [3,1,11,0,5,7,0,9,0,6,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step242721 : Forces 13 101 12 [3,1,0,11,5,7,0,9,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step242722 : Forces 13 101 12 [3,1,0,0,5,7,11,9,0,6,8,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step242723 : Forces 13 101 12 [3,1,0,0,5,7,0,9,11,6,8,2] [] Required := by
  refine priced 3 [(1,p 0x88e730d1c318818c2)] ?_
  decide +kernel

theorem step158902 : Forces 13 101 11 [3,1,0,0,5,7,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step242719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242720⟩, step242721⟩, True.intro⟩, True.intro⟩, step242722⟩, True.intro⟩, step242723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94630 : Forces 13 101 10 [3,1,0,0,5,7,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step158902
  decide +kernel

theorem step94631 : Forces 13 101 10 [3,1,0,0,5,7,0,0,9,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x5511ce60e728d1c318818c2),(1,p 0x54f1ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46143 : Forces 13 101 9 [3,1,0,0,5,7,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step94626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94627⟩, step94628⟩, True.intro⟩, True.intro⟩, step94629⟩, step94630⟩, step94631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20278 : Forces 13 101 8 [3,1,0,0,5,7,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step46137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46138⟩, step46139⟩, True.intro⟩, True.intro⟩, step46140⟩, step46141⟩, step46142⟩, True.intro⟩, step46143⟩, True.intro⟩
  decide +kernel

theorem step46144 : Forces 13 101 9 [3,1,0,0,5,0,7,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step46145 : Forces 13 101 9 [3,1,8,0,5,0,7,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step94632 : Forces 13 101 10 [3,1,0,8,5,0,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step94633 : Forces 13 101 10 [3,1,9,8,5,0,7,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step94634 : Forces 13 101 10 [3,1,0,8,5,9,7,0,0,6,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4659310714830941442083c718830c2),(667,p 0x19316a32a928388418420a2c518820c2)] ?_
  decide +kernel

theorem step94635 : Forces 13 101 10 [3,1,0,8,5,0,7,9,0,6,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step94636 : Forces 13 101 10 [3,1,0,8,5,0,7,0,9,6,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d431692e520e4c831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step158903 : Forces 13 101 11 [3,1,0,8,5,0,7,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step158904 : Forces 13 101 11 [3,1,10,8,5,0,7,0,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158905 : Forces 13 101 11 [3,1,0,8,5,10,7,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step158906 : Forces 13 101 11 [3,1,0,8,5,0,7,10,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step158907 : Forces 13 101 11 [3,1,0,8,5,0,7,0,10,6,9,2] [] Required := by
  refine priced 9999 [(833,p 0x32520e44831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2),(1389,p 0x318c)] ?_
  decide +kernel

theorem step94637 : Forces 13 101 10 [3,1,0,8,5,0,7,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step158903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158904⟩, True.intro⟩, True.intro⟩, step158905⟩, True.intro⟩, step158906⟩, step158907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46146 : Forces 13 101 9 [3,1,0,8,5,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step94632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94633⟩, True.intro⟩, True.intro⟩, step94634⟩, True.intro⟩, step94635⟩, step94636⟩, True.intro⟩, step94637⟩, True.intro⟩
  decide +kernel

theorem step94638 : Forces 13 101 10 [3,1,0,0,5,8,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step94639 : Forces 13 101 10 [3,1,9,0,5,8,7,0,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step94640 : Forces 13 101 10 [3,1,0,9,5,8,7,0,0,6,0,2] [] Required := by
  refine priced 9999 [(476,p 0x3262d4659310714830a41442083c718838c2),(953,p 0x64c5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step94641 : Forces 13 101 10 [3,1,0,0,5,8,7,9,0,6,0,2] [] Required := by
  refine priced 9999 [(588,p 0x19316a326250292712931134618828c2),(1177,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step94642 : Forces 13 101 10 [3,1,0,0,5,8,7,0,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step94643 : Forces 13 101 10 [3,1,0,0,5,8,7,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step46147 : Forces 13 101 9 [3,1,0,0,5,8,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step94638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94639⟩, step94640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94641⟩, step94642⟩, True.intro⟩, step94643⟩, True.intro⟩
  decide +kernel

theorem step94644 : Forces 13 101 10 [3,1,0,0,5,0,7,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step94645 : Forces 13 101 10 [3,1,9,0,5,0,7,8,0,6,0,2] [] Required := by
  refine priced 20 [(2,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x19316a2a4a503c63142108),(1,p 0x64c5a84a523c63142108)] ?_
  decide +kernel

theorem step94646 : Forces 13 101 10 [3,1,0,9,5,0,7,8,0,6,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step94647 : Forces 13 101 10 [3,1,0,0,5,9,7,8,0,6,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step94648 : Forces 13 101 10 [3,1,0,0,5,0,7,8,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step94649 : Forces 13 101 10 [3,1,0,0,5,0,7,8,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step46148 : Forces 13 101 9 [3,1,0,0,5,0,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step94644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94645⟩, step94646⟩, True.intro⟩, step94647⟩, True.intro⟩, True.intro⟩, step94648⟩, True.intro⟩, step94649⟩, True.intro⟩
  decide +kernel

theorem step94650 : Forces 13 101 10 [3,1,0,0,5,0,7,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94651 : Forces 13 101 10 [3,1,9,0,5,0,7,0,8,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d431692a520e44831468a41852082902),(238,p 0x3262d431692a520e44731468a41852082902),(119,p 0x3262d431692a520e44731458a41852082102),(238,p 0x3262d431692a4a0e44731458a41852082102),(1072,p 0x19316a26420e3c73142908)] ?_
  decide +kernel

theorem step94652 : Forces 13 101 10 [3,1,0,9,5,0,7,0,8,6,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step94653 : Forces 13 101 10 [3,1,0,0,5,9,7,0,8,6,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step94654 : Forces 13 101 10 [3,1,0,0,5,0,7,9,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step158908 : Forces 13 101 11 [3,1,0,0,5,0,7,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step158909 : Forces 13 101 11 [3,1,10,0,5,0,7,0,8,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158910 : Forces 13 101 11 [3,1,0,10,5,0,7,0,8,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step158911 : Forces 13 101 11 [3,1,0,0,5,10,7,0,8,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step158912 : Forces 13 101 11 [3,1,0,0,5,0,7,10,8,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step94655 : Forces 13 101 10 [3,1,0,0,5,0,7,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step158908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158909⟩, step158910⟩, True.intro⟩, step158911⟩, True.intro⟩, step158912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46149 : Forces 13 101 9 [3,1,0,0,5,0,7,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step94650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94651⟩, step94652⟩, True.intro⟩, step94653⟩, True.intro⟩, step94654⟩, True.intro⟩, True.intro⟩, step94655⟩, True.intro⟩
  decide +kernel

theorem step94656 : Forces 13 101 10 [3,1,0,0,5,0,7,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94657 : Forces 13 101 10 [3,1,9,0,5,0,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94658 : Forces 13 101 10 [3,1,0,9,5,0,7,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step94659 : Forces 13 101 10 [3,1,0,0,5,9,7,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step94660 : Forces 13 101 10 [3,1,0,0,5,0,7,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step242724 : Forces 13 101 12 [3,1,0,0,5,0,7,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step242725 : Forces 13 101 12 [3,1,11,0,5,0,7,0,9,6,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step242726 : Forces 13 101 12 [3,1,0,11,5,0,7,0,9,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step242727 : Forces 13 101 12 [3,1,0,0,5,11,7,0,9,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step242728 : Forces 13 101 12 [3,1,0,0,5,0,7,11,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step158913 : Forces 13 101 11 [3,1,0,0,5,0,7,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step242724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242725⟩, step242726⟩, True.intro⟩, step242727⟩, True.intro⟩, step242728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94661 : Forces 13 101 10 [3,1,0,0,5,0,7,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step158913
  decide +kernel

theorem step46150 : Forces 13 101 9 [3,1,0,0,5,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step94656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94657⟩, step94658⟩, True.intro⟩, step94659⟩, True.intro⟩, step94660⟩, step94661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20279 : Forces 13 101 8 [3,1,0,0,5,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step46144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46145⟩, step46146⟩, True.intro⟩, step46147⟩, True.intro⟩, step46148⟩, step46149⟩, True.intro⟩, step46150⟩, True.intro⟩
  decide +kernel

theorem step46151 : Forces 13 101 9 [3,1,0,0,5,0,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step158914 : Forces 13 101 11 [3,1,8,0,5,0,0,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step158915 : Forces 13 101 11 [3,1,8,10,5,0,0,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step158916 : Forces 13 101 11 [3,1,8,0,5,10,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(185,p 0x3262d464c4a0a92730839468a41852082902),(926,p 0x3262d464a4a0990730839468a41852082902),(1482,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step158917 : Forces 13 101 11 [3,1,8,0,5,0,10,7,0,6,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d464a4a0524e44831468a41852082902),(526,p 0x19316a2a4a503c63142108),(526,p 0xc5ac318c),(527,p 0xb5ac318c)] ?_
  decide +kernel

theorem step158918 : Forces 13 101 11 [3,1,8,0,5,0,0,7,10,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4154c831468a41852082902)] ?_
  decide +kernel

theorem step158919 : Forces 13 101 11 [3,1,8,0,5,0,0,7,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step94662 : Forces 13 101 10 [3,1,8,0,5,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step158914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158915⟩, True.intro⟩, step158916⟩, step158917⟩, True.intro⟩, step158918⟩, True.intro⟩, step158919⟩, True.intro⟩
  decide +kernel

theorem step46152 : Forces 13 101 9 [3,1,8,0,5,0,0,7,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step94662
  decide +kernel

theorem step46153 : Forces 13 101 9 [3,1,0,8,5,0,0,7,0,6,0,2] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step94663 : Forces 13 101 10 [3,1,0,0,5,8,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94664 : Forces 13 101 10 [3,1,9,0,5,8,0,7,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step94665 : Forces 13 101 10 [3,1,0,9,5,8,0,7,0,6,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step94666 : Forces 13 101 10 [3,1,0,0,5,8,9,7,0,6,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step94667 : Forces 13 101 10 [3,1,0,0,5,8,0,7,9,6,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step158920 : Forces 13 101 11 [3,1,0,0,5,8,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step158921 : Forces 13 101 11 [3,1,10,0,5,8,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158922 : Forces 13 101 11 [3,1,0,10,5,8,0,7,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step158923 : Forces 13 101 11 [3,1,0,0,5,8,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step158924 : Forces 13 101 11 [3,1,0,0,5,8,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step94668 : Forces 13 101 10 [3,1,0,0,5,8,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step158920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158921⟩, step158922⟩, True.intro⟩, True.intro⟩, step158923⟩, True.intro⟩, step158924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46154 : Forces 13 101 9 [3,1,0,0,5,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step94663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94664⟩, step94665⟩, True.intro⟩, True.intro⟩, step94666⟩, True.intro⟩, step94667⟩, True.intro⟩, step94668⟩, True.intro⟩
  decide +kernel

theorem step94669 : Forces 13 101 10 [3,1,0,0,5,0,8,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step242729 : Forces 13 101 12 [3,1,9,0,5,0,8,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step242730 : Forces 13 101 12 [3,1,9,11,5,0,8,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step242731 : Forces 13 101 12 [3,1,9,0,5,11,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(882,p 0x64c5a8c94940a49c68a41852082902),(883,p 0x3262d45494a02908),(294,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step242732 : Forces 13 101 12 [3,1,9,0,5,0,8,7,11,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step242733 : Forces 13 101 12 [3,1,9,0,5,0,8,7,0,6,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step158925 : Forces 13 101 11 [3,1,9,0,5,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step242729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step242730⟩, True.intro⟩, step242731⟩, True.intro⟩, True.intro⟩, step242732⟩, True.intro⟩, step242733⟩, True.intro⟩
  decide +kernel

theorem step94670 : Forces 13 101 10 [3,1,9,0,5,0,8,7,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step158925
  decide +kernel

theorem step94671 : Forces 13 101 10 [3,1,0,9,5,0,8,7,0,6,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step158926 : Forces 13 101 11 [3,1,0,0,5,9,8,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step158927 : Forces 13 101 11 [3,1,10,0,5,9,8,7,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step158928 : Forces 13 101 11 [3,1,0,10,5,9,8,7,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step158929 : Forces 13 101 11 [3,1,0,0,5,9,8,7,10,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step158930 : Forces 13 101 11 [3,1,0,0,5,9,8,7,0,6,10,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step94672 : Forces 13 101 10 [3,1,0,0,5,9,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step158926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158927⟩, step158928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158929⟩, True.intro⟩, step158930⟩, True.intro⟩
  decide +kernel

theorem step94673 : Forces 13 101 10 [3,1,0,0,5,0,8,7,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step94674 : Forces 13 101 10 [3,1,0,0,5,0,8,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step46155 : Forces 13 101 9 [3,1,0,0,5,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step94669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94670⟩, step94671⟩, True.intro⟩, step94672⟩, True.intro⟩, True.intro⟩, step94673⟩, True.intro⟩, step94674⟩, True.intro⟩
  decide +kernel

theorem step46156 : Forces 13 101 9 [3,1,0,0,5,0,0,7,8,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step94675 : Forces 13 101 10 [3,1,0,0,5,0,0,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step94676 : Forces 13 101 10 [3,1,9,0,5,0,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94677 : Forces 13 101 10 [3,1,0,9,5,0,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step94678 : Forces 13 101 10 [3,1,0,0,5,9,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step94679 : Forces 13 101 10 [3,1,0,0,5,0,9,7,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step94680 : Forces 13 101 10 [3,1,0,0,5,0,0,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step46157 : Forces 13 101 9 [3,1,0,0,5,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step94675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94676⟩, step94677⟩, True.intro⟩, step94678⟩, step94679⟩, True.intro⟩, step94680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20280 : Forces 13 101 8 [3,1,0,0,5,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step46151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46152⟩, step46153⟩, True.intro⟩, step46154⟩, step46155⟩, True.intro⟩, step46156⟩, True.intro⟩, step46157⟩, True.intro⟩
  decide +kernel

theorem step46158 : Forces 13 101 9 [3,1,0,0,5,0,0,0,7,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step46159 : Forces 13 101 9 [3,1,8,0,5,0,0,0,7,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x64c5a862d26554c831468a41852082902),(444,p 0x64c5a862d255344731468a41852082902),(1000,p 0xc5ac79a318a)] ?_
  decide +kernel

theorem step46160 : Forces 13 101 9 [3,1,0,8,5,0,0,0,7,6,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step46161 : Forces 13 101 9 [3,1,0,0,5,8,0,0,7,6,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step94681 : Forces 13 101 10 [3,1,0,0,5,0,8,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94682 : Forces 13 101 10 [3,1,9,0,5,0,8,0,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step94683 : Forces 13 101 10 [3,1,0,9,5,0,8,0,7,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316932520e4c831439882c518828c2),(444,p 0x3262d431692a4a0e44731439882c518828c2),(889,p 0xb5ac318c)] ?_
  decide +kernel

theorem step158931 : Forces 13 101 11 [3,1,0,0,5,9,8,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step158932 : Forces 13 101 11 [3,1,10,0,5,9,8,0,7,6,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step158933 : Forces 13 101 11 [3,1,0,10,5,9,8,0,7,6,0,2] [] Required := by
  refine priced 10001 [(556,p 0xc98b50c5a4c948389418420a2c518828c2),(370,p 0x64c5a862d254941c420c2c518828c2),(555,p 0x3262d4316926420e1c318818c2)] ?_
  decide +kernel

theorem step158934 : Forces 13 101 11 [3,1,0,0,5,9,8,10,7,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step158935 : Forces 13 101 11 [3,1,0,0,5,9,8,0,7,6,10,2] [] Required := by
  refine priced 10000 [(1667,p 0x990838d1c318818c2),(1666,p 0x12840d1c318818c2),(1667,p 0x4210)] ?_
  decide +kernel

theorem step94684 : Forces 13 101 10 [3,1,0,0,5,9,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step158931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158932⟩, step158933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158934⟩, True.intro⟩, True.intro⟩, step158935⟩, True.intro⟩
  decide +kernel

theorem step94685 : Forces 13 101 10 [3,1,0,0,5,0,8,9,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step94686 : Forces 13 101 10 [3,1,0,0,5,0,8,0,7,6,9,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d24418818c2)] ?_
  decide +kernel

theorem step46162 : Forces 13 101 9 [3,1,0,0,5,0,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step94681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94682⟩, step94683⟩, True.intro⟩, step94684⟩, True.intro⟩, step94685⟩, True.intro⟩, True.intro⟩, step94686⟩, True.intro⟩
  decide +kernel

theorem step46163 : Forces 13 101 9 [3,1,0,0,5,0,0,8,7,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step46164 : Forces 13 101 9 [3,1,0,0,5,0,0,0,7,6,8,2] [] Required := by
  refine priced 5 [(1,p 0xaa678e628d24418818c2)] ?_
  decide +kernel

theorem step20281 : Forces 13 101 8 [3,1,0,0,5,0,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step46158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46159⟩, step46160⟩, True.intro⟩, step46161⟩, step46162⟩, step46163⟩, True.intro⟩, True.intro⟩, step46164⟩, True.intro⟩
  decide +kernel

theorem step46165 : Forces 13 101 9 [3,1,0,0,5,0,0,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step46166 : Forces 13 101 9 [3,1,8,0,5,0,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step46167 : Forces 13 101 9 [3,1,0,8,5,0,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step46168 : Forces 13 101 9 [3,1,0,0,5,8,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step158936 : Forces 13 101 11 [3,1,0,0,5,0,8,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step158937 : Forces 13 101 11 [3,1,10,0,5,0,8,0,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e3463142908)] ?_
  decide +kernel

theorem step158938 : Forces 13 101 11 [3,1,0,10,5,0,8,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step158939 : Forces 13 101 11 [3,1,0,0,5,10,8,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step242734 : Forces 13 101 12 [3,1,0,0,5,0,8,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step242735 : Forces 13 101 12 [3,1,11,0,5,0,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338487 : Forces 13 101 13 [3,1,0,11,5,0,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338488 : Forces 13 101 13 [3,1,12,11,5,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429865 : Forces 13 101 15 [3,1,0,11,5,12,8,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429866 : Forces 13 101 15 [3,1,14,11,5,12,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429867 : Forces 13 101 15 [3,1,0,11,5,12,8,10,14,6,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step398045 : Forces 13 101 14 [3,1,0,11,5,12,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step429865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338489 : Forces 13 101 13 [3,1,0,11,5,12,8,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step398045
  decide +kernel

theorem step338490 : Forces 13 101 13 [3,1,0,11,5,0,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242736 : Forces 13 101 12 [3,1,0,11,5,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step338487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338488⟩, True.intro⟩, True.intro⟩, step338489⟩, True.intro⟩, True.intro⟩, step338490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338491 : Forces 13 101 13 [3,1,0,0,5,11,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step338492 : Forces 13 101 13 [3,1,12,0,5,11,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429868 : Forces 13 101 15 [3,1,0,12,5,11,8,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429869 : Forces 13 101 15 [3,1,14,12,5,11,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429870 : Forces 13 101 15 [3,1,0,12,5,11,8,10,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step398046 : Forces 13 101 14 [3,1,0,12,5,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step429868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338493 : Forces 13 101 13 [3,1,0,12,5,11,8,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step398046
  decide +kernel

theorem step338494 : Forces 13 101 13 [3,1,0,0,5,11,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242737 : Forces 13 101 12 [3,1,0,0,5,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step338491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338492⟩, step338493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242738 : Forces 13 101 12 [3,1,0,0,5,0,8,10,11,6,7,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step158940 : Forces 13 101 11 [3,1,0,0,5,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step242734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242735⟩, step242736⟩, True.intro⟩, step242737⟩, True.intro⟩, True.intro⟩, step242738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242739 : Forces 13 101 12 [3,1,0,0,5,0,8,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step242740 : Forces 13 101 12 [3,1,11,0,5,0,8,0,10,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step242741 : Forces 13 101 12 [3,1,0,11,5,0,8,0,10,6,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step242742 : Forces 13 101 12 [3,1,0,0,5,11,8,0,10,6,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step242743 : Forces 13 101 12 [3,1,0,0,5,0,8,11,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step158941 : Forces 13 101 11 [3,1,0,0,5,0,8,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step242739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242740⟩, step242741⟩, True.intro⟩, step242742⟩, True.intro⟩, step242743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94687 : Forces 13 101 10 [3,1,0,0,5,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step158936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158937⟩, step158938⟩, True.intro⟩, step158939⟩, True.intro⟩, step158940⟩, step158941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46169 : Forces 13 101 9 [3,1,0,0,5,0,8,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step94687
  decide +kernel

theorem step158942 : Forces 13 101 11 [3,1,0,0,5,0,0,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step158943 : Forces 13 101 11 [3,1,10,0,5,0,0,8,0,6,7,2] [] Required := by
  refine priced 10003 [(417,p 0xc98941344731468a41852082902),(1250,p 0xa92940f3463142908),(1250,p 0x12948f3463142908),(1250,p 0x12948f3463142108)] ?_
  decide +kernel

theorem step158944 : Forces 13 101 11 [3,1,0,10,5,0,0,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step158945 : Forces 13 101 11 [3,1,0,0,5,10,0,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step242744 : Forces 13 101 12 [3,1,0,0,5,0,10,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step242745 : Forces 13 101 12 [3,1,11,0,5,0,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step338495 : Forces 13 101 13 [3,1,0,11,5,0,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338496 : Forces 13 101 13 [3,1,12,11,5,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429871 : Forces 13 101 15 [3,1,0,11,5,12,10,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429872 : Forces 13 101 15 [3,1,14,11,5,12,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429873 : Forces 13 101 15 [3,1,0,11,5,12,10,8,14,6,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step398047 : Forces 13 101 14 [3,1,0,11,5,12,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step429871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338497 : Forces 13 101 13 [3,1,0,11,5,12,10,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step398047
  decide +kernel

theorem step338498 : Forces 13 101 13 [3,1,0,11,5,0,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242746 : Forces 13 101 12 [3,1,0,11,5,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step338495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338496⟩, True.intro⟩, True.intro⟩, step338497⟩, True.intro⟩, True.intro⟩, step338498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338499 : Forces 13 101 13 [3,1,0,0,5,11,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step338500 : Forces 13 101 13 [3,1,12,0,5,11,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429874 : Forces 13 101 15 [3,1,0,12,5,11,10,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429875 : Forces 13 101 15 [3,1,14,12,5,11,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429876 : Forces 13 101 15 [3,1,0,12,5,11,10,8,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step398048 : Forces 13 101 14 [3,1,0,12,5,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step429874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338501 : Forces 13 101 13 [3,1,0,12,5,11,10,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step398048
  decide +kernel

theorem step338502 : Forces 13 101 13 [3,1,0,0,5,11,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242747 : Forces 13 101 12 [3,1,0,0,5,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step338499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338500⟩, step338501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242748 : Forces 13 101 12 [3,1,0,0,5,0,10,8,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step158946 : Forces 13 101 11 [3,1,0,0,5,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step242744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242745⟩, step242746⟩, True.intro⟩, step242747⟩, True.intro⟩, True.intro⟩, step242748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158947 : Forces 13 101 11 [3,1,0,0,5,0,0,8,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step94688 : Forces 13 101 10 [3,1,0,0,5,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step158942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158943⟩, step158944⟩, True.intro⟩, step158945⟩, step158946⟩, True.intro⟩, step158947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46170 : Forces 13 101 9 [3,1,0,0,5,0,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step94688
  decide +kernel

theorem step46171 : Forces 13 101 9 [3,1,0,0,5,0,0,0,8,6,7,2] [] Required := by
  refine priced 5 [(1,p 0xaa678e628d24418818c2)] ?_
  decide +kernel

theorem step20282 : Forces 13 101 8 [3,1,0,0,5,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step46165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46166⟩, step46167⟩, True.intro⟩, step46168⟩, step46169⟩, step46170⟩, step46171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
