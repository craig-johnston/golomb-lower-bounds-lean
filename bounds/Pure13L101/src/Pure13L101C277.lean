import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11697 : Forces 13 101 8 [1,4,0,0,2,0,0,0,0,6,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step25833 : Forces 13 101 9 [1,4,7,0,2,0,0,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step25834 : Forces 13 101 9 [1,4,7,8,2,0,0,0,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step25835 : Forces 13 101 9 [1,4,7,0,2,8,0,0,0,6,0,3] [] Required := by
  refine priced 10000 [(476,p 0x64c5a8cb2a92730939478c41862083102),(286,p 0x64c5a8caa990730839468c41852082902),(476,p 0x64c5a8aa688e73073942908),(857,p 0x64b5a89a239ce)] ?_
  decide +kernel

theorem step25836 : Forces 13 101 9 [1,4,7,0,2,0,8,0,0,6,0,3] [] Required := by
  refine priced 9999 [(833,p 0x64c5a8caa520e44831468a41852082902),(834,p 0x64c5a8aa6420e3c73142908),(416,p 0x64c5a8aa2420e3463142908)] ?_
  decide +kernel

theorem step56873 : Forces 13 101 10 [1,4,7,0,2,0,0,8,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step56874 : Forces 13 101 10 [1,4,7,9,2,0,0,8,0,6,0,3] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step56875 : Forces 13 101 10 [1,4,7,0,2,9,0,8,0,6,0,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step56876 : Forces 13 101 10 [1,4,7,0,2,0,9,8,0,6,0,3] [] Required := by
  refine priced 20 [(1,p 0x3262d464b4a0524e44831468a41852082902),(1,p 0x3262d464a4a04a4e44831468a41852082902),(1,p 0x19316a2a4a503c73142908),(1,p 0x325ad425291a318a)] ?_
  decide +kernel

theorem step56877 : Forces 13 101 10 [1,4,7,0,2,0,0,8,9,6,0,3] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(556,p 0xc5ac89a318a)] ?_
  decide +kernel

theorem step56878 : Forces 13 101 10 [1,4,7,0,2,0,0,8,0,6,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step25837 : Forces 13 101 9 [1,4,7,0,2,0,0,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step56873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56874⟩, True.intro⟩, step56875⟩, step56876⟩, True.intro⟩, step56877⟩, True.intro⟩, step56878⟩, True.intro⟩
  decide +kernel

theorem step25838 : Forces 13 101 9 [1,4,7,0,2,0,0,0,8,6,0,3] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d255544831468a41852082902),(1,p 0x316b2279a318a)] ?_
  decide +kernel

theorem step25839 : Forces 13 101 9 [1,4,7,0,2,0,0,0,0,6,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step11698 : Forces 13 101 8 [1,4,7,0,2,0,0,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step25833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25834⟩, True.intro⟩, step25835⟩, step25836⟩, step25837⟩, step25838⟩, True.intro⟩, step25839⟩, True.intro⟩
  decide +kernel

theorem step11699 : Forces 13 101 8 [1,4,0,7,2,0,0,0,0,6,0,3] [] Required := by
  refine priced 10002 [(256,p 0xc98b5196554c8314418834618830c2),(513,p 0xc98b5195d544831439882c518828c2),(257,p 0xc98b51955344731439882c518828c2),(769,p 0x192d6a2689e318c)] ?_
  decide +kernel

theorem step25840 : Forces 13 101 9 [1,4,0,0,2,7,0,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step25841 : Forces 13 101 9 [1,4,8,0,2,7,0,0,0,6,0,3] [] Required := by
  refine priced 10000 [(476,p 0x64c5a8cb2a92730939478c41862083102),(286,p 0x64c5a8caa990730839468c41852082902),(476,p 0x64c5a8aa688e73073942908),(857,p 0x64b5a89a239ce)] ?_
  decide +kernel

theorem step25842 : Forces 13 101 9 [1,4,0,8,2,7,0,0,0,6,0,3] [] Required := by
  refine priced 10000 [(294,p 0x64c5a8cb2a92730939439c834518828c2),(294,p 0x64c5a8cae990730839439c82c518828c2),(294,p 0x3262d46574c839841ca2c518828c2),(589,p 0x3262d455344739839ca1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step25843 : Forces 13 101 9 [1,4,0,0,2,7,8,0,0,6,0,3] [] Required := by
  refine priced 4998 [(90,p 0x64c5a8cb2620e31061882933c718838c2),(135,p 0x64c5a8cb25a0e29061482913c718838c2),(158,p 0x19316a2a990838b1c318818c2),(225,p 0x64c5a8a90840b1c318818c2),(158,p 0x64c5a8990840b1c318818c2)] ?_
  decide +kernel

theorem step108953 : Forces 13 101 11 [1,4,0,0,2,7,0,8,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step108954 : Forces 13 101 11 [1,4,10,0,2,7,0,8,0,6,0,3] [] Required := by
  refine priced 10003 [(667,p 0x3262d464c4a0a92730939478c41862083102),(666,p 0x3262d45494a088e73073942908)] ?_
  decide +kernel

theorem step108955 : Forces 13 101 11 [1,4,0,10,2,7,0,8,0,6,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step108956 : Forces 13 101 11 [1,4,0,0,2,7,10,8,0,6,0,3] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e292614929134618830c2),(769,p 0x64c5a8a92940d24318818c2),(769,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step108957 : Forces 13 101 11 [1,4,0,0,2,7,0,8,10,6,0,3] [] Required := by
  refine priced 9999 [(128,p 0x3262d4316918b41928e614729134618830c2),(513,p 0x3262d4316918b41524e612728f34618830c2),(769,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step175583 : Forces 13 101 12 [1,4,0,0,2,7,0,8,0,6,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step175584 : Forces 13 101 12 [1,4,11,0,2,7,0,8,0,6,10,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step175585 : Forces 13 101 12 [1,4,0,11,2,7,0,8,0,6,10,3] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step175586 : Forces 13 101 12 [1,4,0,0,2,7,11,8,0,6,10,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step175587 : Forces 13 101 12 [1,4,0,0,2,7,0,8,11,6,10,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step108958 : Forces 13 101 11 [1,4,0,0,2,7,0,8,0,6,10,3] [] Required := by
  refine splitGap ?_ step175583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175584⟩, step175585⟩, True.intro⟩, True.intro⟩, step175586⟩, True.intro⟩, step175587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56879 : Forces 13 101 10 [1,4,0,0,2,7,0,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step108953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108954⟩, step108955⟩, True.intro⟩, True.intro⟩, step108956⟩, True.intro⟩, step108957⟩, True.intro⟩, step108958⟩, True.intro⟩
  decide +kernel

theorem step25844 : Forces 13 101 9 [1,4,0,0,2,7,0,8,0,6,0,3] [] Required := by
  refine advance 4 6 ?_ step56879
  decide +kernel

theorem step25845 : Forces 13 101 9 [1,4,0,0,2,7,0,0,8,6,0,3] [] Required := by
  refine priced 10003 [(667,p 0x64c5a862d265528e612728f34618830c2),(666,p 0x64c5a85ad24cf1ce60e728b1c318818c2),(1334,p 0x5ad6)] ?_
  decide +kernel

theorem step108959 : Forces 13 101 11 [1,4,0,0,2,7,0,0,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step108960 : Forces 13 101 11 [1,4,10,0,2,7,0,0,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108961 : Forces 13 101 11 [1,4,0,10,2,7,0,0,0,6,8,3] [] Required := by
  refine priced 9998 [(833,p 0xcae990730839439c834618830c2),(3334,p 0x9a239ce)] ?_
  decide +kernel

theorem step108962 : Forces 13 101 11 [1,4,0,0,2,7,10,0,0,6,8,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step263654 : Forces 13 101 13 [1,4,0,0,2,7,0,10,0,6,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step263655 : Forces 13 101 13 [1,4,12,0,2,7,0,10,0,6,8,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step263656 : Forces 13 101 13 [1,4,0,12,2,7,0,10,0,6,8,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step263657 : Forces 13 101 13 [1,4,0,0,2,7,12,10,0,6,8,3] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step353809 : Forces 13 101 14 [1,4,0,0,2,7,0,10,12,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353810 : Forces 13 101 14 [1,4,13,0,2,7,0,10,12,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step353811 : Forces 13 101 14 [1,4,0,13,2,7,0,10,12,6,8,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step353812 : Forces 13 101 14 [1,4,0,0,2,7,13,10,12,6,8,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step263658 : Forces 13 101 13 [1,4,0,0,2,7,0,10,12,6,8,3] [] Required := by
  refine splitGap ?_ step353809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353810⟩, step353811⟩, True.intro⟩, True.intro⟩, step353812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175588 : Forces 13 101 12 [1,4,0,0,2,7,0,10,0,6,8,3] [] Required := by
  refine splitGap ?_ step263654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263655⟩, step263656⟩, True.intro⟩, True.intro⟩, step263657⟩, True.intro⟩, step263658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108963 : Forces 13 101 11 [1,4,0,0,2,7,0,10,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step175588
  decide +kernel

theorem step108964 : Forces 13 101 11 [1,4,0,0,2,7,0,0,10,6,8,3] [] Required := by
  refine priced 10005 [(556,p 0x65524e612728f34618830c2),(555,p 0x5511ce60e728d1c318818c2),(556,p 0x4cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step56880 : Forces 13 101 10 [1,4,0,0,2,7,0,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step108959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108960⟩, step108961⟩, True.intro⟩, True.intro⟩, step108962⟩, step108963⟩, step108964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25846 : Forces 13 101 9 [1,4,0,0,2,7,0,0,0,6,8,3] [] Required := by
  refine advance 4 6 ?_ step56880
  decide +kernel

theorem step11700 : Forces 13 101 8 [1,4,0,0,2,7,0,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step25840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25841⟩, step25842⟩, True.intro⟩, True.intro⟩, step25843⟩, step25844⟩, step25845⟩, True.intro⟩, step25846⟩, True.intro⟩
  decide +kernel

theorem step25847 : Forces 13 101 9 [1,4,0,0,2,0,7,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step25848 : Forces 13 101 9 [1,4,8,0,2,0,7,0,0,6,0,3] [] Required := by
  refine priced 9999 [(833,p 0x64c5a8caa520e44831468a41852082902),(834,p 0x64c5a8aa6420e3c73142908),(416,p 0x64c5a8aa2420e3463142908)] ?_
  decide +kernel

theorem step25849 : Forces 13 101 9 [1,4,0,8,2,0,7,0,0,6,0,3] [] Required := by
  refine priced 10001 [(182,p 0x64c5a8cae520e448314398834518828c2),(727,p 0x64c5a8cae520e44831439882c518828c2),(182,p 0x64c5a8caa4a0e44831439882c518828c2),(545,p 0x18b59321081a318a)] ?_
  decide +kernel

theorem step25850 : Forces 13 101 9 [1,4,0,0,2,8,7,0,0,6,0,3] [] Required := by
  refine priced 9998 [(376,p 0x64c5a8cb2620e29061482913c718838c2),(215,p 0x64c5a8caa4a0e210610828d1c318818c2),(189,p 0x19316a2a990838d1c318818c2),(295,p 0x19316a2a890838d1c318818c2),(188,p 0x19316a2a890838b1c318818c2),(377,p 0x64c5a8a90840b1c318818c2),(188,p 0x64c5a8990840b1c318818c2)] ?_
  decide +kernel

theorem step56881 : Forces 13 101 10 [1,4,0,0,2,0,7,8,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step108965 : Forces 13 101 11 [1,4,9,0,2,0,7,8,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step108966 : Forces 13 101 11 [1,4,9,10,2,0,7,8,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step108967 : Forces 13 101 11 [1,4,9,0,2,10,7,8,0,6,0,3] [] Required := by
  refine priced 10005 [(385,p 0x19316a326250312714930a49488c41862083102),(769,p 0xc98b51525281a2106),(769,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step108968 : Forces 13 101 11 [1,4,9,0,2,0,7,8,10,6,0,3] [] Required := by
  refine priced 10002 [(75,p 0xc98b50c5a462d04c831478c41852082902),(373,p 0xc98b50c5a462d04c831478a41852082902),(74,p 0xc98b50c5a462d044831478a41852082902),(299,p 0xc98b50c5a462d044831468a41852082902),(75,p 0x3262d4316922418a34520c2904),(149,p 0x3262d43c73143108),(373,p 0x3262d43c73142908),(149,p 0x3262d43c63142908),(75,p 0x3262d4)] ?_
  decide +kernel

theorem step108969 : Forces 13 101 11 [1,4,9,0,2,0,7,8,0,6,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step56882 : Forces 13 101 10 [1,4,9,0,2,0,7,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step108965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108966⟩, True.intro⟩, step108967⟩, True.intro⟩, True.intro⟩, step108968⟩, True.intro⟩, step108969⟩, True.intro⟩
  decide +kernel

theorem step56883 : Forces 13 101 10 [1,4,0,9,2,0,7,8,0,6,0,3] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step56884 : Forces 13 101 10 [1,4,0,0,2,9,7,8,0,6,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step56885 : Forces 13 101 10 [1,4,0,0,2,0,7,8,9,6,0,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step56886 : Forces 13 101 10 [1,4,0,0,2,0,7,8,0,6,9,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step25851 : Forces 13 101 9 [1,4,0,0,2,0,7,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step56881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56882⟩, step56883⟩, True.intro⟩, step56884⟩, True.intro⟩, True.intro⟩, step56885⟩, True.intro⟩, step56886⟩, True.intro⟩
  decide +kernel

theorem step56887 : Forces 13 101 10 [1,4,0,0,2,0,7,0,8,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step56888 : Forces 13 101 10 [1,4,9,0,2,0,7,0,8,6,0,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step56889 : Forces 13 101 10 [1,4,0,9,2,0,7,0,8,6,0,3] [] Required := by
  refine priced 49 [(1,p 0x3262d4316932620e54a31441883c618830c2),(4,p 0x3262d431692a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step56890 : Forces 13 101 10 [1,4,0,0,2,9,7,0,8,6,0,3] [] Required := by
  refine priced 9999 [(286,p 0x3262d4316932520e250612828f3c618830c2),(285,p 0x3262d431692e520e250612828f34518828c2),(572,p 0xc98b50c5a4990838d1c318818c2),(571,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step56891 : Forces 13 101 10 [1,4,0,0,2,0,7,9,8,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step56892 : Forces 13 101 10 [1,4,0,0,2,0,7,0,8,6,9,3] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step25852 : Forces 13 101 9 [1,4,0,0,2,0,7,0,8,6,0,3] [] Required := by
  refine splitGap ?_ step56887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56888⟩, step56889⟩, True.intro⟩, step56890⟩, True.intro⟩, step56891⟩, True.intro⟩, True.intro⟩, step56892⟩, True.intro⟩
  decide +kernel

theorem step56893 : Forces 13 101 10 [1,4,0,0,2,0,7,0,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step56894 : Forces 13 101 10 [1,4,9,0,2,0,7,0,0,6,8,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step56895 : Forces 13 101 10 [1,4,0,9,2,0,7,0,0,6,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56896 : Forces 13 101 10 [1,4,0,0,2,9,7,0,0,6,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step108970 : Forces 13 101 11 [1,4,0,0,2,0,7,9,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step108971 : Forces 13 101 11 [1,4,10,0,2,0,7,9,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108972 : Forces 13 101 11 [1,4,0,10,2,0,7,9,0,6,8,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step108973 : Forces 13 101 11 [1,4,0,0,2,10,7,9,0,6,8,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step108974 : Forces 13 101 11 [1,4,0,0,2,0,7,9,10,6,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56897 : Forces 13 101 10 [1,4,0,0,2,0,7,9,0,6,8,3] [] Required := by
  refine splitGap ?_ step108970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108971⟩, step108972⟩, True.intro⟩, step108973⟩, True.intro⟩, True.intro⟩, step108974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108975 : Forces 13 101 11 [1,4,0,0,2,0,7,0,9,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108976 : Forces 13 101 11 [1,4,10,0,2,0,7,0,9,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108977 : Forces 13 101 11 [1,4,0,10,2,0,7,0,9,6,8,3] [] Required := by
  refine priced 10001 [(952,p 0x2e520e44831439882c518828c2),(477,p 0x26420e3c731431881c318818c2)] ?_
  decide +kernel

theorem step108978 : Forces 13 101 11 [1,4,0,0,2,10,7,0,9,6,8,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step108979 : Forces 13 101 11 [1,4,0,0,2,0,7,10,9,6,8,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step56898 : Forces 13 101 10 [1,4,0,0,2,0,7,0,9,6,8,3] [] Required := by
  refine splitGap ?_ step108975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108976⟩, step108977⟩, True.intro⟩, step108978⟩, True.intro⟩, step108979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25853 : Forces 13 101 9 [1,4,0,0,2,0,7,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step56893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56894⟩, step56895⟩, True.intro⟩, step56896⟩, True.intro⟩, step56897⟩, step56898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11701 : Forces 13 101 8 [1,4,0,0,2,0,7,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step25847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25848⟩, step25849⟩, True.intro⟩, step25850⟩, True.intro⟩, step25851⟩, step25852⟩, True.intro⟩, step25853⟩, True.intro⟩
  decide +kernel

theorem step25854 : Forces 13 101 9 [1,4,0,0,2,0,0,7,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step56899 : Forces 13 101 10 [1,4,8,0,2,0,0,7,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step56900 : Forces 13 101 10 [1,4,8,9,2,0,0,7,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step56901 : Forces 13 101 10 [1,4,8,0,2,9,0,7,0,6,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464c4a0a92730939478c41862083102),(277,p 0x3262d464a4a0990730839468c41852082902),(1389,p 0x18b5894a439ce),(556,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step108980 : Forces 13 101 11 [1,4,8,0,2,0,9,7,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step108981 : Forces 13 101 11 [1,4,8,10,2,0,9,7,0,6,0,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step108982 : Forces 13 101 11 [1,4,8,0,2,10,9,7,0,6,0,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step108983 : Forces 13 101 11 [1,4,8,0,2,0,9,7,10,6,0,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step108984 : Forces 13 101 11 [1,4,8,0,2,0,9,7,0,6,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step56902 : Forces 13 101 10 [1,4,8,0,2,0,9,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step108980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108981⟩, True.intro⟩, step108982⟩, True.intro⟩, True.intro⟩, step108983⟩, True.intro⟩, step108984⟩, True.intro⟩
  decide +kernel

theorem step56903 : Forces 13 101 10 [1,4,8,0,2,0,0,7,9,6,0,3] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(556,p 0xc5ac89a318a)] ?_
  decide +kernel

theorem step56904 : Forces 13 101 10 [1,4,8,0,2,0,0,7,0,6,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step25855 : Forces 13 101 9 [1,4,8,0,2,0,0,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step56899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56900⟩, True.intro⟩, step56901⟩, step56902⟩, True.intro⟩, step56903⟩, True.intro⟩, step56904⟩, True.intro⟩
  decide +kernel

theorem step25856 : Forces 13 101 9 [1,4,0,8,2,0,0,7,0,6,0,3] [] Required := by
  refine priced 10002 [(256,p 0x64c5a8c9894154c8314418834618830c2),(513,p 0x64c5a8c98941544831441882c518828c2),(257,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step56905 : Forces 13 101 10 [1,4,0,0,2,8,0,7,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step56906 : Forces 13 101 10 [1,4,9,0,2,8,0,7,0,6,0,3] [] Required := by
  refine priced 10003 [(667,p 0x3262d464c4a0a92730939478c41862083102),(666,p 0x3262d45494a088e73073942908),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step56907 : Forces 13 101 10 [1,4,0,9,2,8,0,7,0,6,0,3] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a92730939439c834518828c2),(294,p 0x3262d464b4a0990730839439c82c518828c2),(294,p 0x19316a325a504c839841ca2c518828c2),(589,p 0x19316a2a4a5044739839ca1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step56908 : Forces 13 101 10 [1,4,0,0,2,8,9,7,0,6,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step56909 : Forces 13 101 10 [1,4,0,0,2,8,0,7,9,6,0,3] [] Required := by
  refine priced 10002 [(513,p 0x3262d4316918b41524e612728f34618830c2),(769,p 0x19316a16b4911ce60e728d1c318818c2),(256,p 0xc98b50f1ce60e728b1c318818c2),(257,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step175589 : Forces 13 101 12 [1,4,0,0,2,8,0,7,0,6,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step175590 : Forces 13 101 12 [1,4,11,0,2,8,0,7,0,6,9,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step175591 : Forces 13 101 12 [1,4,0,11,2,8,0,7,0,6,9,3] [] Required := by
  refine priced 9997 [(500,p 0x64c4a0a92730939441c834618830c2),(333,p 0x64c4a0990730839439c834618830c2),(1000,p 0x94a439ce)] ?_
  decide +kernel

theorem step175592 : Forces 13 101 12 [1,4,0,0,2,8,11,7,0,6,9,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step175593 : Forces 13 101 12 [1,4,0,0,2,8,0,7,11,6,9,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step108985 : Forces 13 101 11 [1,4,0,0,2,8,0,7,0,6,9,3] [] Required := by
  refine splitGap ?_ step175589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175590⟩, step175591⟩, True.intro⟩, True.intro⟩, step175592⟩, True.intro⟩, step175593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56910 : Forces 13 101 10 [1,4,0,0,2,8,0,7,0,6,9,3] [] Required := by
  refine advance 4 6 ?_ step108985
  decide +kernel

theorem step25857 : Forces 13 101 9 [1,4,0,0,2,8,0,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step56905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56906⟩, step56907⟩, True.intro⟩, True.intro⟩, step56908⟩, True.intro⟩, step56909⟩, True.intro⟩, step56910⟩, True.intro⟩
  decide +kernel

theorem step56911 : Forces 13 101 10 [1,4,0,0,2,0,8,7,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step108986 : Forces 13 101 11 [1,4,9,0,2,0,8,7,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step108987 : Forces 13 101 11 [1,4,9,10,2,0,8,7,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step108988 : Forces 13 101 11 [1,4,9,0,2,10,8,7,0,6,0,3] [] Required := by
  refine priced 10001 [(185,p 0x19316a326250312714930a49489041872083902),(93,p 0x19316a326250312714930a49488c41862083102),(185,p 0x19316a3262502d2714930a49488c41862083102),(1389,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step108989 : Forces 13 101 11 [1,4,9,0,2,0,8,7,10,6,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step108990 : Forces 13 101 11 [1,4,9,0,2,0,8,7,0,6,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step56912 : Forces 13 101 10 [1,4,9,0,2,0,8,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step108986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108987⟩, True.intro⟩, step108988⟩, True.intro⟩, True.intro⟩, step108989⟩, True.intro⟩, step108990⟩, True.intro⟩
  decide +kernel

theorem step56913 : Forces 13 101 10 [1,4,0,9,2,0,8,7,0,6,0,3] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step56914 : Forces 13 101 10 [1,4,0,0,2,9,8,7,0,6,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step56915 : Forces 13 101 10 [1,4,0,0,2,0,8,7,9,6,0,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step56916 : Forces 13 101 10 [1,4,0,0,2,0,8,7,0,6,9,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step25858 : Forces 13 101 9 [1,4,0,0,2,0,8,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step56911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56912⟩, step56913⟩, True.intro⟩, step56914⟩, True.intro⟩, True.intro⟩, step56915⟩, True.intro⟩, step56916⟩, True.intro⟩
  decide +kernel

theorem step25859 : Forces 13 101 9 [1,4,0,0,2,0,0,7,8,6,0,3] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step56917 : Forces 13 101 10 [1,4,0,0,2,0,0,7,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step56918 : Forces 13 101 10 [1,4,9,0,2,0,0,7,0,6,8,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step56919 : Forces 13 101 10 [1,4,0,9,2,0,0,7,0,6,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56920 : Forces 13 101 10 [1,4,0,0,2,9,0,7,0,6,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step108991 : Forces 13 101 11 [1,4,0,0,2,0,9,7,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step108992 : Forces 13 101 11 [1,4,10,0,2,0,9,7,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108993 : Forces 13 101 11 [1,4,0,10,2,0,9,7,0,6,8,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step108994 : Forces 13 101 11 [1,4,0,0,2,10,9,7,0,6,8,3] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step108995 : Forces 13 101 11 [1,4,0,0,2,0,9,7,10,6,8,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step56921 : Forces 13 101 10 [1,4,0,0,2,0,9,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step108991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108992⟩, step108993⟩, True.intro⟩, step108994⟩, True.intro⟩, True.intro⟩, step108995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56922 : Forces 13 101 10 [1,4,0,0,2,0,0,7,9,6,8,3] [] Required := by
  refine priced 10002 [(75,p 0x2a990628f34518828c2),(298,p 0x2a990628f2c518828c2),(75,p 0x26990628f2c518828c2),(74,p 0x26890628f2c518828c2),(299,p 0x26890628d2c518828c2),(75,p 0x22890628d2c518818c2),(149,p 0x2278e628d1c318818c2),(373,p 0x2278e628b1c318818c2),(149,p 0x1e78c628b1c318818c2),(75,p 0x39ce)] ?_
  decide +kernel

theorem step25860 : Forces 13 101 9 [1,4,0,0,2,0,0,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step56917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56918⟩, step56919⟩, True.intro⟩, step56920⟩, step56921⟩, True.intro⟩, step56922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11702 : Forces 13 101 8 [1,4,0,0,2,0,0,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step25854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25855⟩, step25856⟩, True.intro⟩, step25857⟩, step25858⟩, True.intro⟩, step25859⟩, True.intro⟩, step25860⟩, True.intro⟩
  decide +kernel

theorem step25861 : Forces 13 101 9 [1,4,0,0,2,0,0,0,7,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step25862 : Forces 13 101 9 [1,4,8,0,2,0,0,0,7,6,0,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step25863 : Forces 13 101 9 [1,4,0,8,2,0,0,0,7,6,0,3] [] Required := by
  refine priced 10000 [(889,p 0x64c5a862d26534c831439882c518828c2),(222,p 0x64c5a862d25533c731439882c518828c2),(333,p 0xc5ac79a318a)] ?_
  decide +kernel

theorem step25864 : Forces 13 101 9 [1,4,0,0,2,8,0,0,7,6,0,3] [] Required := by
  refine priced 9997 [(65,p 0x64c5a862d265528e614728f3c618830c2),(519,p 0x64c5a862d265524e612728f34618830c2),(390,p 0x64c5a862d25511ce60e728d1c318818c2),(65,p 0x64c5a862d25511ce60e728b1c318818c2),(519,p 0x64c5a85ad24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step56923 : Forces 13 101 10 [1,4,0,0,2,0,8,0,7,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step56924 : Forces 13 101 10 [1,4,9,0,2,0,8,0,7,6,0,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step56925 : Forces 13 101 10 [1,4,0,9,2,0,8,0,7,6,0,3] [] Required := by
  refine priced 49 [(1,p 0x3262d4316932620e54a31441883c618830c2),(4,p 0x3262d431692a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step56926 : Forces 13 101 10 [1,4,0,0,2,9,8,0,7,6,0,3] [] Required := by
  refine priced 9999 [(286,p 0x3262d4316932520e250612828f3c618830c2),(285,p 0x3262d431692e520e250612828f34518828c2),(572,p 0xc98b50c5a4990838d1c318818c2),(571,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step56927 : Forces 13 101 10 [1,4,0,0,2,0,8,9,7,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step56928 : Forces 13 101 10 [1,4,0,0,2,0,8,0,7,6,9,3] [] Required := by
  refine priced 10002 [(741,p 0x64a41c88e628f2c518828c2),(370,p 0x4c841c78e628d1c318818c2),(741,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step25865 : Forces 13 101 9 [1,4,0,0,2,0,8,0,7,6,0,3] [] Required := by
  refine splitGap ?_ step56923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56924⟩, step56925⟩, True.intro⟩, step56926⟩, True.intro⟩, step56927⟩, True.intro⟩, True.intro⟩, step56928⟩, True.intro⟩
  decide +kernel

theorem step25866 : Forces 13 101 9 [1,4,0,0,2,0,0,8,7,6,0,3] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step25867 : Forces 13 101 9 [1,4,0,0,2,0,0,0,7,6,8,3] [] Required := by
  refine priced 10003 [(541,p 0xcaa890628f2c518828c2),(540,p 0xaa278e628d2c318818c2),(270,p 0x9a278e628d1c318818c2),(541,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11703 : Forces 13 101 8 [1,4,0,0,2,0,0,0,7,6,0,3] [] Required := by
  refine splitGap ?_ step25861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25862⟩, step25863⟩, True.intro⟩, step25864⟩, step25865⟩, step25866⟩, True.intro⟩, True.intro⟩, step25867⟩, True.intro⟩
  decide +kernel

end Pure13L101
