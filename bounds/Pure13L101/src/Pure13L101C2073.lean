import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20865 : Forces 13 101 8 [4,1,0,0,6,0,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20866 : Forces 13 101 8 [4,1,7,0,6,0,0,0,0,3,0,2] [] Required := by
  refine priced 10003 [(1053,p 0xc98b51955544831468a41852082902),(526,p 0xc98b51544f3463142108),(526,p 0xc5ac9a279a318a),(527,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step20867 : Forces 13 101 8 [4,1,0,7,6,0,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(556,p 0xc98b51965544831439882c518828c2),(555,p 0xc98b51955344831439882c518828c2),(556,p 0x64c5a89a279a318a)] ?_
  decide +kernel

theorem step47793 : Forces 13 101 9 [4,1,0,0,6,7,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step47794 : Forces 13 101 9 [4,1,8,0,6,7,0,0,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step47795 : Forces 13 101 9 [4,1,0,8,6,7,0,0,0,3,0,2] [] Required := by
  refine priced 10003 [(556,p 0x64c5a8cb2a92730839441c834618830c2),(370,p 0x64c5a8caa990730839439c82c518828c2),(185,p 0x19316a2a89e39cc),(370,p 0x64c5a8aa239ce),(186,p 0x64c5a89a239ce)] ?_
  decide +kernel

theorem step47796 : Forces 13 101 9 [4,1,0,0,6,7,8,0,0,3,0,2] [] Required := by
  refine priced 9998 [(256,p 0x64c5a8cb2620e2d061482913c718838c2),(257,p 0x64c5a8caa4a0e210610828f24418820c2),(256,p 0x3262d4655250710830f24418820c2),(1026,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step97817 : Forces 13 101 10 [4,1,0,0,6,7,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97818 : Forces 13 101 10 [4,1,9,0,6,7,0,8,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0a92730839468c41862082902),(1,p 0x19316a2a525044839839ca2c420c2104),(1,p 0x19316a12948839c2108)] ?_
  decide +kernel

theorem step97819 : Forces 13 101 10 [4,1,0,9,6,7,0,8,0,3,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97820 : Forces 13 101 10 [4,1,0,0,6,7,9,8,0,3,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97821 : Forces 13 101 10 [4,1,0,0,6,7,0,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step163805 : Forces 13 101 11 [4,1,0,0,6,7,0,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163806 : Forces 13 101 11 [4,1,10,0,6,7,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163807 : Forces 13 101 11 [4,1,0,10,6,7,0,8,0,3,9,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step163808 : Forces 13 101 11 [4,1,0,0,6,7,10,8,0,3,9,2] [] Required := by
  refine priced 10002 [(667,p 0x19312814938d2c518820c2),(666,p 0xa92940b1c318818c2),(1334,p 0x94a448e18c4),(2000,p 0x2108)] ?_
  decide +kernel

theorem step163809 : Forces 13 101 11 [4,1,0,0,6,7,0,8,10,3,9,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step97822 : Forces 13 101 10 [4,1,0,0,6,7,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step163805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163806⟩, step163807⟩, True.intro⟩, True.intro⟩, step163808⟩, True.intro⟩, step163809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47797 : Forces 13 101 9 [4,1,0,0,6,7,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step97817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97818⟩, step97819⟩, True.intro⟩, True.intro⟩, step97820⟩, True.intro⟩, step97821⟩, True.intro⟩, step97822⟩, True.intro⟩
  decide +kernel

theorem step47798 : Forces 13 101 9 [4,1,0,0,6,7,0,0,8,3,0,2] [] Required := by
  refine priced 10000 [(526,p 0x64c5a862d265528e612728f34618830c2),(263,p 0x64c5a862d255120e60e728d24418818c2),(264,p 0x64c5a862d254f1ce60e728d1c318818c2),(263,p 0x64c5a862d24cf1ce60e728d1c318818c2),(263,p 0x3262d44cf1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step47799 : Forces 13 101 9 [4,1,0,0,6,7,0,0,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step20868 : Forces 13 101 8 [4,1,0,0,6,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step47793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47794⟩, step47795⟩, True.intro⟩, True.intro⟩, step47796⟩, step47797⟩, step47798⟩, True.intro⟩, step47799⟩, True.intro⟩
  decide +kernel

theorem step20869 : Forces 13 101 8 [4,1,0,0,6,0,7,0,0,3,0,2] [] Required := by
  refine priced 10002 [(278,p 0xc98b51964a41c990628f2c518828c2),(278,p 0xc98b51964a41c890628f2c518828c2),(277,p 0xc98b51954a41c890628f2c518820c2),(139,p 0xc98b51544841c78e628b1c318818c2),(695,p 0xc98b51544841c78c628b1c318818c2),(139,p 0x64c5a8aa2420e3c631458e18c4)] ?_
  decide +kernel

theorem step47800 : Forces 13 101 9 [4,1,0,0,6,0,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step47801 : Forces 13 101 9 [4,1,8,0,6,0,0,7,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941544831468c41862082902),(834,p 0x19316a1494913c63142108)] ?_
  decide +kernel

theorem step47802 : Forces 13 101 9 [4,1,0,8,6,0,0,7,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step97823 : Forces 13 101 10 [4,1,0,0,6,8,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97824 : Forces 13 101 10 [4,1,9,0,6,8,0,7,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step97825 : Forces 13 101 10 [4,1,0,9,6,8,0,7,0,3,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97826 : Forces 13 101 10 [4,1,0,0,6,8,9,7,0,3,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97827 : Forces 13 101 10 [4,1,0,0,6,8,0,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step97828 : Forces 13 101 10 [4,1,0,0,6,8,0,7,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step47803 : Forces 13 101 9 [4,1,0,0,6,8,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step97823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97824⟩, step97825⟩, True.intro⟩, True.intro⟩, step97826⟩, True.intro⟩, step97827⟩, True.intro⟩, step97828⟩, True.intro⟩
  decide +kernel

theorem step47804 : Forces 13 101 9 [4,1,0,0,6,0,8,7,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98940a49c890628f2c518828c2),(417,p 0xc98b50a4a488e628b1c318818c2),(417,p 0xc98b50a4a478c628b1c318818c2)] ?_
  decide +kernel

theorem step47805 : Forces 13 101 9 [4,1,0,0,6,0,0,7,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97829 : Forces 13 101 10 [4,1,0,0,6,0,0,7,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step97830 : Forces 13 101 10 [4,1,9,0,6,0,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97831 : Forces 13 101 10 [4,1,0,9,6,0,0,7,0,3,8,2] [] Required := by
  refine priced 20 [(1,p 0xc989415448314418834618828c2),(1,p 0xc98941544831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step347717 : Forces 13 101 13 [4,1,0,0,6,9,0,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step347718 : Forces 13 101 13 [4,1,12,0,6,9,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step431720 : Forces 13 101 15 [4,1,0,12,6,9,0,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step431721 : Forces 13 101 15 [4,1,14,12,6,9,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step449171 : Forces 13 101 17 [4,1,0,12,6,9,14,7,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449172 : Forces 13 101 17 [4,1,16,12,6,9,14,7,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step449173 : Forces 13 101 17 [4,1,0,12,6,9,14,7,16,3,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step444342 : Forces 13 101 16 [4,1,0,12,6,9,14,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step449171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431722 : Forces 13 101 15 [4,1,0,12,6,9,14,7,0,3,8,2] [] Required := by
  refine advance 4 6 ?_ step444342
  decide +kernel

theorem step431723 : Forces 13 101 15 [4,1,0,12,6,9,0,7,14,3,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step403133 : Forces 13 101 14 [4,1,0,12,6,9,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step431720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431722⟩, True.intro⟩, step431723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347719 : Forces 13 101 13 [4,1,0,12,6,9,0,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step403133
  decide +kernel

theorem step347720 : Forces 13 101 13 [4,1,0,0,6,9,12,7,0,3,8,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step347721 : Forces 13 101 13 [4,1,0,0,6,9,0,7,12,3,8,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step250864 : Forces 13 101 12 [4,1,0,0,6,9,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step347717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347718⟩, step347719⟩, True.intro⟩, True.intro⟩, step347720⟩, True.intro⟩, step347721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163810 : Forces 13 101 11 [4,1,0,0,6,9,0,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step250864
  decide +kernel

theorem step97832 : Forces 13 101 10 [4,1,0,0,6,9,0,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step163810
  decide +kernel

theorem step97833 : Forces 13 101 10 [4,1,0,0,6,0,9,7,0,3,8,2] [] Required := by
  refine priced 9999 [(588,p 0xc98940a49c890628f2c518828c2),(1177,p 0x5494a078c628b1c318818c2),(588,p 0x4a5234631458e18c4),(588,p 0x63182108)] ?_
  decide +kernel

theorem step97834 : Forces 13 101 10 [4,1,0,0,6,0,0,7,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step47806 : Forces 13 101 9 [4,1,0,0,6,0,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step97829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97830⟩, step97831⟩, True.intro⟩, step97832⟩, step97833⟩, True.intro⟩, step97834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20870 : Forces 13 101 8 [4,1,0,0,6,0,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step47800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47801⟩, step47802⟩, True.intro⟩, step47803⟩, step47804⟩, True.intro⟩, step47805⟩, True.intro⟩, step47806⟩, True.intro⟩
  decide +kernel

theorem step20871 : Forces 13 101 8 [4,1,0,0,6,0,0,0,7,3,0,2] [] Required := by
  refine priced 10000 [(263,p 0xc98b50c5a4caa990628f34618828c2),(263,p 0xc98b50c5a4caa990628f2c518828c2),(527,p 0xc98b50c5a4aa678e628d24418820c2),(526,p 0xc98b50b5a49a278e628b1c318818c2)] ?_
  decide +kernel

theorem step20872 : Forces 13 101 8 [4,1,0,0,6,0,0,0,0,3,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a8a268c628b1c318818c2),(3334,p 0x4d13c63182108)] ?_
  decide +kernel

theorem step9280 : Forces 13 101 7 [4,1,0,0,6,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step20865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20866⟩, step20867⟩, True.intro⟩, step20868⟩, step20869⟩, step20870⟩, step20871⟩, True.intro⟩, step20872⟩, True.intro⟩
  decide +kernel

end Pure13L101
