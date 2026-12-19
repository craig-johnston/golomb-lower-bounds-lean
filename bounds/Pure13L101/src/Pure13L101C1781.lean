import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19776 : Forces 13 101 8 [2,1,0,0,5,0,0,0,0,6,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19777 : Forces 13 101 8 [2,1,7,0,5,0,0,0,0,6,0,4] [] Required := by
  refine priced 10000 [(556,p 0xc98b5195d344831468a41852082902),(555,p 0xc98b51955344731468a41852082902),(556,p 0xc5ac9a279a318a),(1666,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step19778 : Forces 13 101 8 [2,1,0,7,5,0,0,0,0,6,0,4] [] Required := by
  refine priced 10000 [(270,p 0xc98b519655448314398834518828c2),(541,p 0xc98b5195d544831439882c518828c2),(203,p 0xc98b51955344831439882c518828c2),(67,p 0xc98b51955344731439882c518828c2),(541,p 0x64c5a89a279a318a),(67,p 0x64c5a889e318c)] ?_
  decide +kernel

theorem step44479 : Forces 13 101 9 [2,1,0,0,5,7,0,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step44480 : Forces 13 101 9 [2,1,8,0,5,7,0,0,0,6,0,4] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8cb2a92730839478c41862083102),(715,p 0x3262d45513c73982108),(357,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step44481 : Forces 13 101 9 [2,1,0,8,5,7,0,0,0,6,0,4] [] Required := by
  refine priced 10002 [(533,p 0x64c5a8cb2a94730839441c834618830c2),(134,p 0x64c5a8caa990730739439c82c518828c2),(266,p 0x64c5a8caa990730739439c824418820c2),(134,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step44482 : Forces 13 101 9 [2,1,0,0,5,7,8,0,0,6,0,4] [] Required := by
  refine priced 10003 [(115,p 0x64c5a8cb2620e31061682933c718838c2),(345,p 0x64c5a8cb25a0e29061482913c718838c2),(1034,p 0x19316a2a890838b1c318818c2),(460,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step91673 : Forces 13 101 10 [2,1,0,0,5,7,0,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91674 : Forces 13 101 10 [2,1,9,0,5,7,0,8,0,6,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step91675 : Forces 13 101 10 [2,1,0,9,5,7,0,8,0,6,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step91676 : Forces 13 101 10 [2,1,0,0,5,7,9,8,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step91677 : Forces 13 101 10 [2,1,0,0,5,7,0,8,9,6,0,4] [] Required := by
  refine priced 10000 [(833,p 0x3262d4316918b41324e610728f2c518828c2),(834,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step155119 : Forces 13 101 11 [2,1,0,0,5,7,0,8,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155120 : Forces 13 101 11 [2,1,10,0,5,7,0,8,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155121 : Forces 13 101 11 [2,1,0,10,5,7,0,8,0,6,9,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step155122 : Forces 13 101 11 [2,1,0,0,5,7,10,8,0,6,9,4] [] Required := by
  refine priced 10006 [(139,p 0x64c4a0624e292612929134618830c2),(417,p 0x326250292712931134618830c2),(1111,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step155123 : Forces 13 101 11 [2,1,0,0,5,7,0,8,10,6,9,4] [] Required := by
  refine priced 3 [(1,p 0x88e730d1c318818c2)] ?_
  decide +kernel

theorem step91678 : Forces 13 101 10 [2,1,0,0,5,7,0,8,0,6,9,4] [] Required := by
  refine splitGap ?_ step155119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155120⟩, step155121⟩, True.intro⟩, True.intro⟩, step155122⟩, True.intro⟩, step155123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44483 : Forces 13 101 9 [2,1,0,0,5,7,0,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step91673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91674⟩, step91675⟩, True.intro⟩, True.intro⟩, step91676⟩, True.intro⟩, step91677⟩, True.intro⟩, step91678⟩, True.intro⟩
  decide +kernel

theorem step44484 : Forces 13 101 9 [2,1,0,0,5,7,0,0,8,6,0,4] [] Required := by
  refine priced 10005 [(556,p 0x64c5a862d265524e612728f34618830c2),(555,p 0x64c5a862d24d11ce60e728d1c318818c2),(556,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step44485 : Forces 13 101 9 [2,1,0,0,5,7,0,0,0,6,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step19779 : Forces 13 101 8 [2,1,0,0,5,7,0,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step44479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44480⟩, step44481⟩, True.intro⟩, True.intro⟩, step44482⟩, step44483⟩, step44484⟩, True.intro⟩, step44485⟩, True.intro⟩
  decide +kernel

theorem step44486 : Forces 13 101 9 [2,1,0,0,5,0,7,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44487 : Forces 13 101 9 [2,1,8,0,5,0,7,0,0,6,0,4] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c73142908),(2,p 0x62d64c8420318c)] ?_
  decide +kernel

theorem step44488 : Forces 13 101 9 [2,1,0,8,5,0,7,0,0,6,0,4] [] Required := by
  refine priced 51 [(3,p 0x64c5a8cae520e4c831441882c518828c2),(2,p 0x64c5a8caa4a0e44731439882c518828c2),(1,p 0x64c5a8caa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step44489 : Forces 13 101 9 [2,1,0,0,5,8,7,0,0,6,0,4] [] Required := by
  refine priced 10003 [(115,p 0x64c5a8cb2620e31061682933c718838c2),(345,p 0x64c5a8cb25a0e29061482913c718838c2),(1034,p 0x19316a2a890838b1c318818c2),(460,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step91679 : Forces 13 101 10 [2,1,0,0,5,0,7,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91680 : Forces 13 101 10 [2,1,9,0,5,0,7,8,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step91681 : Forces 13 101 10 [2,1,0,9,5,0,7,8,0,6,0,4] [] Required := by
  refine priced 10005 [(152,p 0x3262d464c4a0524e4c8314418834618830c2),(606,p 0x3262d464c4a04a4e4c831439882c518828c2),(151,p 0x3262d464b4a04a4e4c831439882c518828c2),(152,p 0x3262d45ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step91682 : Forces 13 101 10 [2,1,0,0,5,9,7,8,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step91683 : Forces 13 101 10 [2,1,0,0,5,0,7,8,9,6,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step91684 : Forces 13 101 10 [2,1,0,0,5,0,7,8,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step44490 : Forces 13 101 9 [2,1,0,0,5,0,7,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step91679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91680⟩, step91681⟩, True.intro⟩, step91682⟩, True.intro⟩, True.intro⟩, step91683⟩, True.intro⟩, step91684⟩, True.intro⟩
  decide +kernel

theorem step44491 : Forces 13 101 9 [2,1,0,0,5,0,7,0,8,6,0,4] [] Required := by
  refine priced 10001 [(702,p 0x64c5a862d25ca41c990628f2c518828c2),(175,p 0x64c5a862d254941c78e628d2c518828c2),(702,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step91685 : Forces 13 101 10 [2,1,0,0,5,0,7,0,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91686 : Forces 13 101 10 [2,1,9,0,5,0,7,0,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91687 : Forces 13 101 10 [2,1,0,9,5,0,7,0,0,6,8,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step91688 : Forces 13 101 10 [2,1,0,0,5,9,7,0,0,6,8,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step155124 : Forces 13 101 11 [2,1,0,0,5,0,7,9,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155125 : Forces 13 101 11 [2,1,10,0,5,0,7,9,0,6,8,4] [] Required := by
  refine priced 33 [(2,p 0x64c4a0524e44831478a41852082902),(4,p 0x2a4a503c63142908),(1,p 0x4a523463142908),(3,p 0x63182108)] ?_
  decide +kernel

theorem step155126 : Forces 13 101 11 [2,1,0,10,5,0,7,9,0,6,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step236947 : Forces 13 101 12 [2,1,0,0,5,10,7,9,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step236948 : Forces 13 101 12 [2,1,11,0,5,10,7,9,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step236949 : Forces 13 101 12 [2,1,0,11,5,10,7,9,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step236950 : Forces 13 101 12 [2,1,0,0,5,10,7,9,11,6,8,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step155127 : Forces 13 101 11 [2,1,0,0,5,10,7,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step236947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236948⟩, step236949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155128 : Forces 13 101 11 [2,1,0,0,5,0,7,9,10,6,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step91689 : Forces 13 101 10 [2,1,0,0,5,0,7,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step155124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155125⟩, step155126⟩, True.intro⟩, step155127⟩, True.intro⟩, True.intro⟩, step155128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91690 : Forces 13 101 10 [2,1,0,0,5,0,7,0,9,6,8,4] [] Required := by
  refine priced 10001 [(417,p 0x5ca41c990628f2c518828c2),(416,p 0x5ca41c88e628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step44492 : Forces 13 101 9 [2,1,0,0,5,0,7,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step91685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91686⟩, step91687⟩, True.intro⟩, step91688⟩, True.intro⟩, step91689⟩, step91690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19780 : Forces 13 101 8 [2,1,0,0,5,0,7,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step44486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44487⟩, step44488⟩, True.intro⟩, step44489⟩, True.intro⟩, step44490⟩, step44491⟩, True.intro⟩, step44492⟩, True.intro⟩
  decide +kernel

theorem step44493 : Forces 13 101 9 [2,1,0,0,5,0,0,7,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step44494 : Forces 13 101 9 [2,1,8,0,5,0,0,7,0,6,0,4] [] Required := by
  refine priced 10003 [(625,p 0x64c5a8c9894154c831468a41852082902),(417,p 0x64c5a8b94941344831468a41852082902),(625,p 0x192d6a12948f3463142108),(833,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step44495 : Forces 13 101 9 [2,1,0,8,5,0,0,7,0,6,0,4] [] Required := by
  refine priced 10000 [(370,p 0x64c5a8c9894134c831441882c518828c2),(371,p 0x64c5a8c9894134c831439882c518828c2),(370,p 0x64c5a8c94941344831439882c518828c2)] ?_
  decide +kernel

theorem step91691 : Forces 13 101 10 [2,1,0,0,5,8,0,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91692 : Forces 13 101 10 [2,1,9,0,5,8,0,7,0,6,0,4] [] Required := by
  refine priced 10002 [(172,p 0x3262d464c4a0a94730939478c41862083102),(345,p 0x3262d464c4a0a92730839478c41862083102),(173,p 0x3262d464c4a0a92730839468c41862082902),(689,p 0x19316a2a4a504473982908),(862,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step91693 : Forces 13 101 10 [2,1,0,9,5,8,0,7,0,6,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step91694 : Forces 13 101 10 [2,1,0,0,5,8,9,7,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step91695 : Forces 13 101 10 [2,1,0,0,5,8,0,7,9,6,0,4] [] Required := by
  refine priced 10002 [(75,p 0x3262d4316918b41524e610728f34518828c2),(298,p 0x3262d4316918b41524e610728f2c518828c2),(75,p 0x3262d4316918b41324e610728f2c518828c2),(74,p 0x3262d4316918b41320e610728f2c518828c2),(299,p 0x3262d4316918b41320e610728d2c518828c2),(75,p 0x19316a18b49120e610728d2c518818c2),(149,p 0xc98b5111ce60e728d1c318818c2),(373,p 0xc98b5111ce60e728b1c318818c2),(149,p 0x64c5a878e730b1c318818c2),(75,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step91696 : Forces 13 101 10 [2,1,0,0,5,8,0,7,0,6,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44496 : Forces 13 101 9 [2,1,0,0,5,8,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step91691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91692⟩, step91693⟩, True.intro⟩, True.intro⟩, step91694⟩, True.intro⟩, step91695⟩, True.intro⟩, step91696⟩, True.intro⟩
  decide +kernel

theorem step91697 : Forces 13 101 10 [2,1,0,0,5,0,8,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91698 : Forces 13 101 10 [2,1,9,0,5,0,8,7,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step91699 : Forces 13 101 10 [2,1,0,9,5,0,8,7,0,6,0,4] [] Required := by
  refine priced 10005 [(152,p 0x3262d464c4a0524e4c8314418834618830c2),(606,p 0x3262d464c4a04a4e4c831439882c518828c2),(151,p 0x3262d464b4a04a4e4c831439882c518828c2),(152,p 0x3262d45ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step91700 : Forces 13 101 10 [2,1,0,0,5,9,8,7,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step91701 : Forces 13 101 10 [2,1,0,0,5,0,8,7,9,6,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step91702 : Forces 13 101 10 [2,1,0,0,5,0,8,7,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step44497 : Forces 13 101 9 [2,1,0,0,5,0,8,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step91697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91698⟩, step91699⟩, True.intro⟩, step91700⟩, True.intro⟩, True.intro⟩, step91701⟩, True.intro⟩, step91702⟩, True.intro⟩
  decide +kernel

theorem step44498 : Forces 13 101 9 [2,1,0,0,5,0,0,7,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step91703 : Forces 13 101 10 [2,1,0,0,5,0,0,7,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step91704 : Forces 13 101 10 [2,1,9,0,5,0,0,7,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91705 : Forces 13 101 10 [2,1,0,9,5,0,0,7,0,6,8,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step91706 : Forces 13 101 10 [2,1,0,0,5,9,0,7,0,6,8,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step155129 : Forces 13 101 11 [2,1,0,0,5,0,9,7,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155130 : Forces 13 101 11 [2,1,10,0,5,0,9,7,0,6,8,4] [] Required := by
  refine priced 33 [(2,p 0x64c4a0524e44831478a41852082902),(4,p 0x2a4a503c63142908),(1,p 0x4a523463142908),(3,p 0x63182108)] ?_
  decide +kernel

theorem step155131 : Forces 13 101 11 [2,1,0,10,5,0,9,7,0,6,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step236951 : Forces 13 101 12 [2,1,0,0,5,10,9,7,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step236952 : Forces 13 101 12 [2,1,11,0,5,10,9,7,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step236953 : Forces 13 101 12 [2,1,0,11,5,10,9,7,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step236954 : Forces 13 101 12 [2,1,0,0,5,10,9,7,11,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step155132 : Forces 13 101 11 [2,1,0,0,5,10,9,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step236951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236952⟩, step236953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155133 : Forces 13 101 11 [2,1,0,0,5,0,9,7,10,6,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step91707 : Forces 13 101 10 [2,1,0,0,5,0,9,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step155129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155130⟩, step155131⟩, True.intro⟩, step155132⟩, True.intro⟩, True.intro⟩, step155133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91708 : Forces 13 101 10 [2,1,0,0,5,0,0,7,9,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step44499 : Forces 13 101 9 [2,1,0,0,5,0,0,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step91703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91704⟩, step91705⟩, True.intro⟩, step91706⟩, step91707⟩, True.intro⟩, step91708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19781 : Forces 13 101 8 [2,1,0,0,5,0,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step44493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44494⟩, step44495⟩, True.intro⟩, step44496⟩, step44497⟩, True.intro⟩, step44498⟩, True.intro⟩, step44499⟩, True.intro⟩
  decide +kernel

theorem step19782 : Forces 13 101 8 [2,1,0,0,5,0,0,0,7,6,0,4] [] Required := by
  refine priced 10000 [(263,p 0xc98b50c5a4caa990628f34618828c2),(263,p 0xc98b50c5a4caa990628f2c518828c2),(527,p 0xc98b50c5a4aa678e628d24418820c2),(526,p 0xc98b50b5a49a278e628b1c318818c2)] ?_
  decide +kernel

theorem step44500 : Forces 13 101 9 [2,1,0,0,5,0,0,0,0,6,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step44501 : Forces 13 101 9 [2,1,8,0,5,0,0,0,0,6,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44502 : Forces 13 101 9 [2,1,0,8,5,0,0,0,0,6,7,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step44503 : Forces 13 101 9 [2,1,0,0,5,8,0,0,0,6,7,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step91709 : Forces 13 101 10 [2,1,0,0,5,0,8,0,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91710 : Forces 13 101 10 [2,1,9,0,5,0,8,0,0,6,7,4] [] Required := by
  refine priced 9999 [(833,p 0xcaa4a0e44731458a41852082902),(1667,p 0xaa2420e3c63142908),(833,p 0x4c8420318c)] ?_
  decide +kernel

theorem step91711 : Forces 13 101 10 [2,1,0,9,5,0,8,0,0,6,7,4] [] Required := by
  refine priced 10000 [(833,p 0xcae520e44831439882c518828c2),(278,p 0xcaa4a0e44831439882c518828c2),(556,p 0x1321081a318a)] ?_
  decide +kernel

theorem step91712 : Forces 13 101 10 [2,1,0,0,5,9,8,0,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step91713 : Forces 13 101 10 [2,1,0,0,5,0,8,9,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step91714 : Forces 13 101 10 [2,1,0,0,5,0,8,0,9,6,7,4] [] Required := by
  refine priced 10001 [(417,p 0x5ca41c990628f2c518828c2),(416,p 0x5ca41c88e628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step44504 : Forces 13 101 9 [2,1,0,0,5,0,8,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step91709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91710⟩, step91711⟩, True.intro⟩, step91712⟩, True.intro⟩, step91713⟩, step91714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91715 : Forces 13 101 10 [2,1,0,0,5,0,0,8,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step91716 : Forces 13 101 10 [2,1,9,0,5,0,0,8,0,6,7,4] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step91717 : Forces 13 101 10 [2,1,0,9,5,0,0,8,0,6,7,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step155134 : Forces 13 101 11 [2,1,0,0,5,9,0,8,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155135 : Forces 13 101 11 [2,1,10,0,5,9,0,8,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332469 : Forces 13 101 13 [2,1,0,10,5,9,0,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332470 : Forces 13 101 13 [2,1,12,10,5,9,0,8,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step448904 : Forces 13 101 17 [2,1,0,10,5,9,12,8,0,6,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448905 : Forces 13 101 17 [2,1,16,10,5,9,12,8,0,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step448906 : Forces 13 101 17 [2,1,0,10,5,9,12,8,16,6,7,4] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step443188 : Forces 13 101 16 [2,1,0,10,5,9,12,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step448904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428978 : Forces 13 101 15 [2,1,0,10,5,9,12,8,0,6,7,4] [] Required := by
  refine advance 3 5 ?_ step443188
  decide +kernel

theorem step395714 : Forces 13 101 14 [2,1,0,10,5,9,12,8,0,6,7,4] [] Required := by
  refine advance 4 6 ?_ step428978
  decide +kernel

theorem step332471 : Forces 13 101 13 [2,1,0,10,5,9,12,8,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395714
  decide +kernel

theorem step332472 : Forces 13 101 13 [2,1,0,10,5,9,0,8,12,6,7,4] [] Required := by
  refine priced 9 [(1,p 0xa90730839439c82c518828c2)] ?_
  decide +kernel

theorem step236955 : Forces 13 101 12 [2,1,0,10,5,9,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step332469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332471⟩, True.intro⟩, step332472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155136 : Forces 13 101 11 [2,1,0,10,5,9,0,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step236955
  decide +kernel

theorem step332473 : Forces 13 101 13 [2,1,0,0,5,9,10,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step332474 : Forces 13 101 13 [2,1,12,0,5,9,10,8,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332475 : Forces 13 101 13 [2,1,0,12,5,9,10,8,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step332476 : Forces 13 101 13 [2,1,0,0,5,9,10,8,12,6,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step236956 : Forces 13 101 12 [2,1,0,0,5,9,10,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step332473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332474⟩, step332475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155137 : Forces 13 101 11 [2,1,0,0,5,9,10,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step236956
  decide +kernel

theorem step155138 : Forces 13 101 11 [2,1,0,0,5,9,0,8,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step91718 : Forces 13 101 10 [2,1,0,0,5,9,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step155134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155135⟩, step155136⟩, True.intro⟩, True.intro⟩, step155137⟩, True.intro⟩, step155138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91719 : Forces 13 101 10 [2,1,0,0,5,0,9,8,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step91720 : Forces 13 101 10 [2,1,0,0,5,0,0,8,9,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step44505 : Forces 13 101 9 [2,1,0,0,5,0,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step91715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91716⟩, step91717⟩, True.intro⟩, step91718⟩, step91719⟩, True.intro⟩, step91720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44506 : Forces 13 101 9 [2,1,0,0,5,0,0,0,8,6,7,4] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19783 : Forces 13 101 8 [2,1,0,0,5,0,0,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step44500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44501⟩, step44502⟩, True.intro⟩, step44503⟩, step44504⟩, step44505⟩, step44506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8991 : Forces 13 101 7 [2,1,0,0,5,0,0,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step19776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19777⟩, step19778⟩, True.intro⟩, step19779⟩, step19780⟩, step19781⟩, step19782⟩, True.intro⟩, step19783⟩, True.intro⟩
  decide +kernel

theorem step19784 : Forces 13 101 8 [2,1,0,0,5,0,0,0,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19785 : Forces 13 101 8 [2,1,7,0,5,0,0,0,0,0,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step19786 : Forces 13 101 8 [2,1,0,7,5,0,0,0,0,0,6,4] [] Required := by
  refine priced 10001 [(556,p 0x6596534c831439882c518828c2),(555,p 0x65955344831439882c518828c2),(556,p 0xba689e318c)] ?_
  decide +kernel

end Pure13L101
