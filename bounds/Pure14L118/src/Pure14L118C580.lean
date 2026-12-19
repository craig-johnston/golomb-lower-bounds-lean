import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18051 : Forces 14 118 10 [1,4,0,0,3,0,0,0,0,7,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x36baa890628f2c518828c2),(834,p 0x2a8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step18052 : Forces 14 118 10 [1,4,0,0,3,0,0,0,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa990628f34518828c2),(2,p 0xdaaaa688e628d24418820c2),(2,p 0xaa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step18053 : Forces 14 118 10 [1,4,9,0,3,0,0,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step18054 : Forces 14 118 10 [1,4,0,9,3,0,0,0,0,0,7,6,2] [] Required := by
  refine priced 20 [(1,p 0x6db5d344831439882c518828c2),(1,p 0x6d955344731431882c518828c2),(2,p 0x55344f34631418c6),(2,p 0x2689e318c),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step18055 : Forces 14 118 10 [1,4,0,0,3,9,0,0,0,0,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x6db6d524e612729134618830c2),(1,p 0x6554d11ce60e728d1c318818c2),(1,p 0x5d54d11ce60e728b1c318818c2),(2,p 0x2e9a678e730b1c318818c2),(1,p 0x154d11ce71618c6)] ?_
  decide +kernel

theorem step33955 : Forces 14 118 11 [1,4,0,0,3,0,9,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step33956 : Forces 14 118 11 [1,4,10,0,3,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step33957 : Forces 14 118 11 [1,4,0,10,3,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step33958 : Forces 14 118 11 [1,4,0,0,3,10,9,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step64941 : Forces 14 118 12 [1,4,0,0,3,0,9,10,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step64942 : Forces 14 118 12 [1,4,11,0,3,0,9,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64943 : Forces 14 118 12 [1,4,0,11,3,0,9,10,0,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b6ca4a04a4e44831439882c518828c2),(1,p 0x2a4a5234631418c6)] ?_
  decide +kernel

theorem step64944 : Forces 14 118 12 [1,4,0,0,3,11,9,10,0,0,7,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cb4a0524e252612929134518828c2),(1,p 0x6d5252812938d24318818c2),(2,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step111923 : Forces 14 118 13 [1,4,0,0,3,0,9,10,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step111924 : Forces 14 118 13 [1,4,12,0,3,0,9,10,11,0,7,6,2] [] Required := by
  refine priced 9998 [(526,p 0xd9aa48b520528e44831468a41852082902),(1053,p 0x5a943463142908),(1053,p 0x52943463142908),(1052,p 0x52943463142108)] ?_
  decide +kernel

theorem step111925 : Forces 14 118 13 [1,4,0,12,3,0,9,10,11,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111926 : Forces 14 118 13 [1,4,0,0,3,12,9,10,11,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step111927 : Forces 14 118 13 [1,4,0,0,3,0,9,10,11,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step64945 : Forces 14 118 12 [1,4,0,0,3,0,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step111923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111924⟩, step111925⟩, True.intro⟩, step111926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64946 : Forces 14 118 12 [1,4,0,0,3,0,9,10,0,11,7,6,2] [] Required := by
  refine priced 10000 [(625,p 0xd96940a49c890628f2c518828c2),(208,p 0xb94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step33959 : Forces 14 118 11 [1,4,0,0,3,0,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step64941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64942⟩, step64943⟩, True.intro⟩, step64944⟩, True.intro⟩, True.intro⟩, step64945⟩, step64946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64947 : Forces 14 118 12 [1,4,0,0,3,0,9,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step64948 : Forces 14 118 12 [1,4,11,0,3,0,9,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64949 : Forces 14 118 12 [1,4,0,11,3,0,9,0,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step64950 : Forces 14 118 12 [1,4,0,0,3,11,9,0,10,0,7,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b35492e4a0e250612828f34518828c2),(1,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step111928 : Forces 14 118 13 [1,4,0,0,3,0,9,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step111929 : Forces 14 118 13 [1,4,12,0,3,0,9,11,10,0,7,6,2] [] Required := by
  refine priced 9998 [(526,p 0xd9aa48b520528e44831468a41852082902),(1053,p 0x5a943463142908),(1053,p 0x52943463142908),(1052,p 0x52943463142108)] ?_
  decide +kernel

theorem step111930 : Forces 14 118 13 [1,4,0,12,3,0,9,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111931 : Forces 14 118 13 [1,4,0,0,3,12,9,11,10,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step111932 : Forces 14 118 13 [1,4,0,0,3,0,9,11,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step64951 : Forces 14 118 12 [1,4,0,0,3,0,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step111928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111929⟩, step111930⟩, True.intro⟩, step111931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64952 : Forces 14 118 12 [1,4,0,0,3,0,9,0,10,11,7,6,2] [] Required := by
  refine priced 10000 [(571,p 0x5ca41c990628f34518828c2),(286,p 0x5ca41c890628d2c518828c2),(572,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step33960 : Forces 14 118 11 [1,4,0,0,3,0,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step64947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64948⟩, step64949⟩, True.intro⟩, step64950⟩, True.intro⟩, step64951⟩, True.intro⟩, step64952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33961 : Forces 14 118 11 [1,4,0,0,3,0,9,0,0,10,7,6,2] [] Required := by
  refine priced 10000 [(625,p 0x1b5ca41c890628f2c518828c2),(208,p 0x1754941c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step18056 : Forces 14 118 10 [1,4,0,0,3,0,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step33955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33956⟩, step33957⟩, True.intro⟩, step33958⟩, True.intro⟩, step33959⟩, step33960⟩, step33961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33962 : Forces 14 118 11 [1,4,0,0,3,0,0,9,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step33963 : Forces 14 118 11 [1,4,10,0,3,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step33964 : Forces 14 118 11 [1,4,0,10,3,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step33965 : Forces 14 118 11 [1,4,0,0,3,10,0,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step64953 : Forces 14 118 12 [1,4,0,0,3,0,10,9,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step64954 : Forces 14 118 12 [1,4,11,0,3,0,10,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64955 : Forces 14 118 12 [1,4,0,11,3,0,10,9,0,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b6ca4a04a4e44831439882c518828c2),(1,p 0x2a4a5234631418c6)] ?_
  decide +kernel

theorem step64956 : Forces 14 118 12 [1,4,0,0,3,11,10,9,0,0,7,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cb4a0524e252612929134518828c2),(1,p 0x6d5252812938d24318818c2),(2,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step111933 : Forces 14 118 13 [1,4,0,0,3,0,10,9,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step111934 : Forces 14 118 13 [1,4,12,0,3,0,10,9,11,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cc524529044831468a41852082902),(2,p 0x52943463142108),(1,p 0x5294)] ?_
  decide +kernel

theorem step111935 : Forces 14 118 13 [1,4,0,12,3,0,10,9,11,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111936 : Forces 14 118 13 [1,4,0,0,3,12,10,9,11,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step111937 : Forces 14 118 13 [1,4,0,0,3,0,10,9,11,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step64957 : Forces 14 118 12 [1,4,0,0,3,0,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step111933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111934⟩, step111935⟩, True.intro⟩, step111936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64958 : Forces 14 118 12 [1,4,0,0,3,0,10,9,0,11,7,6,2] [] Required := by
  refine priced 10000 [(625,p 0xd96940a49c890628f2c518828c2),(208,p 0xb94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step33966 : Forces 14 118 11 [1,4,0,0,3,0,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step64953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64954⟩, step64955⟩, True.intro⟩, step64956⟩, True.intro⟩, True.intro⟩, step64957⟩, step64958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64959 : Forces 14 118 12 [1,4,0,0,3,0,0,9,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step64960 : Forces 14 118 12 [1,4,11,0,3,0,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64961 : Forces 14 118 12 [1,4,0,11,3,0,0,9,10,0,7,6,2] [] Required := by
  refine priced 10000 [(417,p 0x1b35491aa4154c9314418834618830c2),(416,p 0x1b354916a41344831439882c518828c2),(417,p 0xa52889a318a1c318818c2)] ?_
  decide +kernel

theorem step111938 : Forces 14 118 13 [1,4,0,0,3,11,0,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step111939 : Forces 14 118 13 [1,4,12,0,3,11,0,9,10,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x5a944473982908),(1111,p 0x16a50739c2908),(2222,p 0x16a50739c2108),(1112,p 0x14a50739c2108),(2222,p 0x739c2108)] ?_
  decide +kernel

theorem step111940 : Forces 14 118 13 [1,4,0,12,3,11,0,9,10,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111941 : Forces 14 118 13 [1,4,0,0,3,11,12,9,10,0,7,6,2] [] Required := by
  refine priced 10006 [(556,p 0x366a92354816a39134618830c2),(1111,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step111942 : Forces 14 118 13 [1,4,0,0,3,11,0,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64962 : Forces 14 118 12 [1,4,0,0,3,11,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step111938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111939⟩, step111940⟩, True.intro⟩, True.intro⟩, step111941⟩, True.intro⟩, True.intro⟩, step111942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111943 : Forces 14 118 13 [1,4,0,0,3,0,11,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step111944 : Forces 14 118 13 [1,4,12,0,3,0,11,9,10,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cc524529044831468a41852082902),(2,p 0x52943463142108),(1,p 0x5294)] ?_
  decide +kernel

theorem step111945 : Forces 14 118 13 [1,4,0,12,3,0,11,9,10,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111946 : Forces 14 118 13 [1,4,0,0,3,12,11,9,10,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step111947 : Forces 14 118 13 [1,4,0,0,3,0,11,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64963 : Forces 14 118 12 [1,4,0,0,3,0,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step111943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111944⟩, step111945⟩, True.intro⟩, step111946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64964 : Forces 14 118 12 [1,4,0,0,3,0,0,9,10,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step33967 : Forces 14 118 11 [1,4,0,0,3,0,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step64959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64960⟩, step64961⟩, True.intro⟩, step64962⟩, step64963⟩, True.intro⟩, True.intro⟩, step64964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33968 : Forces 14 118 11 [1,4,0,0,3,0,0,9,0,10,7,6,2] [] Required := by
  refine priced 10003 [(667,p 0x1b2d2826890628f2c518828c2),(1333,p 0x1525282278c628b1c318818c2),(667,p 0x3c63182108)] ?_
  decide +kernel

theorem step18057 : Forces 14 118 10 [1,4,0,0,3,0,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step33962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33963⟩, step33964⟩, True.intro⟩, step33965⟩, step33966⟩, True.intro⟩, step33967⟩, step33968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33969 : Forces 14 118 11 [1,4,0,0,3,0,0,0,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step33970 : Forces 14 118 11 [1,4,10,0,3,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step33971 : Forces 14 118 11 [1,4,0,10,3,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step33972 : Forces 14 118 11 [1,4,0,0,3,10,0,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step64965 : Forces 14 118 12 [1,4,0,0,3,0,10,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step64966 : Forces 14 118 12 [1,4,11,0,3,0,10,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64967 : Forces 14 118 12 [1,4,0,11,3,0,10,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step64968 : Forces 14 118 12 [1,4,0,0,3,11,10,0,9,0,7,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b35492e4a0e250612828f34518828c2),(1,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step111948 : Forces 14 118 13 [1,4,0,0,3,0,10,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step111949 : Forces 14 118 13 [1,4,12,0,3,0,10,11,9,0,7,6,2] [] Required := by
  refine priced 9998 [(526,p 0xd9aa48b520528e44831468a41852082902),(1053,p 0x5a943463142908),(1053,p 0x52943463142908),(1052,p 0x52943463142108)] ?_
  decide +kernel

theorem step111950 : Forces 14 118 13 [1,4,0,12,3,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111951 : Forces 14 118 13 [1,4,0,0,3,12,10,11,9,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step111952 : Forces 14 118 13 [1,4,0,0,3,0,10,11,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step64969 : Forces 14 118 12 [1,4,0,0,3,0,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step111948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111949⟩, step111950⟩, True.intro⟩, step111951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64970 : Forces 14 118 12 [1,4,0,0,3,0,10,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step33973 : Forces 14 118 11 [1,4,0,0,3,0,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step64965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64966⟩, step64967⟩, True.intro⟩, step64968⟩, True.intro⟩, step64969⟩, True.intro⟩, step64970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64971 : Forces 14 118 12 [1,4,0,0,3,0,0,10,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step64972 : Forces 14 118 12 [1,4,11,0,3,0,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64973 : Forces 14 118 12 [1,4,0,11,3,0,0,10,9,0,7,6,2] [] Required := by
  refine priced 10000 [(417,p 0x1b35491aa4154c9314418834618830c2),(416,p 0x1b354916a41344831439882c518828c2),(417,p 0xa52889a318a1c318818c2)] ?_
  decide +kernel

theorem step111953 : Forces 14 118 13 [1,4,0,0,3,11,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step111954 : Forces 14 118 13 [1,4,12,0,3,11,0,10,9,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x5a944473982908),(1111,p 0x16a50739c2908),(2222,p 0x16a50739c2108),(1112,p 0x14a50739c2108),(2222,p 0x739c2108)] ?_
  decide +kernel

theorem step111955 : Forces 14 118 13 [1,4,0,12,3,11,0,10,9,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step183182 : Forces 14 118 17 [1,4,0,0,3,11,12,10,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step183183 : Forces 14 118 17 [1,4,16,0,3,11,12,10,9,0,7,6,2] [] Required := by
  refine priced 10000 [(833,p 0x6ca5242908),(1667,p 0xb5282908),(2500,p 0xa5282908)] ?_
  decide +kernel

theorem step183184 : Forces 14 118 17 [1,4,0,16,3,11,12,10,9,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step183185 : Forces 14 118 17 [1,4,0,0,3,11,12,10,9,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step177517 : Forces 14 118 16 [1,4,0,0,3,11,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step183182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183183⟩, step183184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167889 : Forces 14 118 15 [1,4,0,0,3,11,12,10,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177517
  decide +kernel

theorem step149953 : Forces 14 118 14 [1,4,0,0,3,11,12,10,9,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step167889
  decide +kernel

theorem step111956 : Forces 14 118 13 [1,4,0,0,3,11,12,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149953
  decide +kernel

theorem step111957 : Forces 14 118 13 [1,4,0,0,3,11,0,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64974 : Forces 14 118 12 [1,4,0,0,3,11,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step111953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111954⟩, step111955⟩, True.intro⟩, True.intro⟩, step111956⟩, True.intro⟩, True.intro⟩, step111957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111958 : Forces 14 118 13 [1,4,0,0,3,0,11,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step111959 : Forces 14 118 13 [1,4,12,0,3,0,11,10,9,0,7,6,2] [] Required := by
  refine priced 9998 [(526,p 0xd9aa48b520528e44831468a41852082902),(1053,p 0x5a943463142908),(1053,p 0x52943463142908),(1052,p 0x52943463142108)] ?_
  decide +kernel

theorem step111960 : Forces 14 118 13 [1,4,0,12,3,0,11,10,9,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111961 : Forces 14 118 13 [1,4,0,0,3,12,11,10,9,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step111962 : Forces 14 118 13 [1,4,0,0,3,0,11,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64975 : Forces 14 118 12 [1,4,0,0,3,0,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step111958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111959⟩, step111960⟩, True.intro⟩, step111961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64976 : Forces 14 118 12 [1,4,0,0,3,0,0,10,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step33974 : Forces 14 118 11 [1,4,0,0,3,0,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step64971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64972⟩, step64973⟩, True.intro⟩, step64974⟩, step64975⟩, True.intro⟩, True.intro⟩, step64976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33975 : Forces 14 118 11 [1,4,0,0,3,0,0,0,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step18058 : Forces 14 118 10 [1,4,0,0,3,0,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step33969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33970⟩, step33971⟩, True.intro⟩, step33972⟩, step33973⟩, step33974⟩, True.intro⟩, step33975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18059 : Forces 14 118 10 [1,4,0,0,3,0,0,0,0,9,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x36baa890628f2c518828c2),(834,p 0x2a8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step8846 : Forces 14 118 9 [1,4,0,0,3,0,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18053⟩, step18054⟩, True.intro⟩, step18055⟩, step18056⟩, step18057⟩, step18058⟩, step18059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3683 : Forces 14 118 8 [1,4,0,0,3,0,0,0,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step8846
  decide +kernel

theorem step767 : Forces 14 118 6 [1,0,4,0,3,0,0,0,0,0,0,0,2] [5] Required := by
  refine priced 58 [(4,p 0xdb6db6baa990628f1883162882),(2,p 0xdb6daaaa688e628d1083122082),(2,p 0x36daa9a689e318a10840e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step768 : Forces 14 118 6 [1,5,4,0,3,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(308,p 0x6db6db5d54c831478c41852082902),(230,p 0x6db6d755544831468c41852082902),(231,p 0x6db6d755344831468c41852082902),(231,p 0x6db6d755344831458a41852082902),(154,p 0x6db5534d13c63142108),(1384,p 0xdaeaa689e318c)] ?_
  decide +kernel

theorem step769 : Forces 14 118 6 [1,0,4,5,3,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0x6db6db5d54c8314398818c3162882),(2,p 0x36db6aaa9a2398a18c4122082),(2,p 0x1b6d54d344f18c50e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step770 : Forces 14 118 6 [1,0,4,0,3,5,0,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(218,p 0x6db6db6d528e61472911c831a3082),(363,p 0x6db6db5d324e612728f18831a3082),(54,p 0x6db6d555120e610728d14830e1882),(236,p 0x6db6d54d120e60e728d10830e1882),(399,p 0x1b6d755344739839ca14840e1882),(400,p 0x6d755321080a1082),(18,p 0x365ad621080a1082),(299,p 0x358c0a1082)] ?_
  decide +kernel

theorem step771 : Forces 14 118 6 [1,0,4,0,3,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 100 [(3,p 0x6db6db5ca41c992628f1883162882),(1,p 0x6db6db54a41c990628f1883162882),(4,p 0x6db6d754a41c890628b1483162882),(1,p 0x6db5d54c941c78e628b10830e1882),(7,p 0x6db5d54c841c78e628b10830e1882),(1,p 0xdaeaa6421018c60e1882)] ?_
  decide +kernel

theorem step772 : Forces 14 118 6 [1,0,4,0,3,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10000 [(754,p 0x6db6d92d282a990628d1883162882),(188,p 0x6db6d5292826890628d1883162882),(138,p 0x6db6d5292826890628b14830e1882),(26,p 0x1b6d74c94a089a318a10840e1882),(351,p 0xdb6aa64a5044d18c50e1882),(25,p 0x36baa4a5244d18c50e1882),(51,p 0xdaea92949118c60e1882),(25,p 0x36b94a50f18c60e1882)] ?_
  decide +kernel

theorem step773 : Forces 14 118 6 [1,0,4,0,3,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(909,p 0x6db6cd524baa992628f1883162882),(909,p 0x1b2d6b0a1082),(455,p 0x358c0a1082)] ?_
  decide +kernel

theorem step774 : Forces 14 118 6 [1,0,4,0,3,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(618,p 0x6db356a36baa990628f1883162882),(29,p 0x6db356a2eaaa890628d1483162882),(191,p 0x6db356a2eaaa890628b1483162882),(30,p 0x6db356a2eaa6890628b1483122082),(29,p 0x6db356a2eaa6890628b14830e1882),(29,p 0x6db356a2eaa2890628b14830e1882),(162,p 0x6db356a2eaa278e628b14830e1882),(88,p 0x6db356a2aaa278e628b14830e1882),(471,p 0x1ac6113cd18c50e1882)] ?_
  decide +kernel

theorem step775 : Forces 14 118 6 [1,0,4,0,3,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x6cd62cdb6ba6990628f1483162882),(834,p 0x1b358b2e9a689e318a14840e1882)] ?_
  decide +kernel

theorem step1651 : Forces 14 118 7 [1,0,4,0,3,0,0,0,0,0,0,5,2] [6] Required := by
  refine priced 58 [(4,p 0x36db6baa990628f1883162882),(2,p 0x36daaaa688e628d1083122082),(2,p 0xdaa9a689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1652 : Forces 14 118 7 [1,6,4,0,3,0,0,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 11 13 7 ?_
  decide +kernel

theorem step1653 : Forces 14 118 7 [1,0,4,6,3,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5d54c8314398818c3162882),(2,p 0xdb6aaa9a2398a18c4122082),(2,p 0x6d54d344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1654 : Forces 14 118 7 [1,0,4,0,3,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(541,p 0x1b6db65524e612728f18831a3082),(135,p 0x1b6d755320e610728d1883162882),(135,p 0x1b6d555120e610728d1883122082),(540,p 0x6d755344739839ca10840e1882),(135,p 0xb94a5111ce70e1882)] ?_
  decide +kernel

theorem step8847 : Forces 14 118 9 [1,0,4,0,3,0,6,0,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step33976 : Forces 14 118 11 [1,8,4,0,3,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step33977 : Forces 14 118 11 [1,8,4,10,3,0,6,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step33978 : Forces 14 118 11 [1,8,4,0,3,10,6,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step33979 : Forces 14 118 11 [1,8,4,0,3,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x6db5ca4a0524e44831468a41852082902),(769,p 0x1b5d5252812938f1cc5162906),(1539,p 0x175494a4318c)] ?_
  decide +kernel

theorem step33980 : Forces 14 118 11 [1,8,4,0,3,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x6db35492a520e4c831478c41852082902),(666,p 0x1b5ca524992838f1cc5162906),(667,p 0xb94a508420318c),(667,p 0x5ca5284210)] ?_
  decide +kernel

theorem step33981 : Forces 14 118 11 [1,8,4,0,3,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 99 [(1,p 0x6cd5a8daa520e4c931478e41862083102),(2,p 0x6cd5a8caa520e44831478c41852082902),(5,p 0x6cd5a8caa520e44831468a41852082902),(2,p 0x6cd5a8caa4a0e44831468a41852082902),(18,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step33982 : Forces 14 118 11 [1,8,4,0,3,0,6,0,0,0,10,5,2] [] Required := by
  refine priced 10001 [(345,p 0x36ba64a0e44831468a41852082902),(1379,p 0xdaa992838f1cc5162906),(345,p 0xaa6990838f1cc5162906),(690,p 0x55344841c318c)] ?_
  decide +kernel

theorem step18060 : Forces 14 118 10 [1,8,4,0,3,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step33976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33977⟩, True.intro⟩, step33978⟩, True.intro⟩, step33979⟩, step33980⟩, step33981⟩, step33982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8848 : Forces 14 118 9 [1,8,4,0,3,0,6,0,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step18060
  decide +kernel

theorem step8849 : Forces 14 118 9 [1,0,4,8,3,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step8850 : Forces 14 118 9 [1,0,4,0,3,8,6,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0xdb6daa520e250612828f1c83162882),(834,p 0x6d54d121070e1882)] ?_
  decide +kernel

theorem step8851 : Forces 14 118 9 [1,0,4,0,3,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(339,p 0xdb6c94940a49c990628d1483162882),(339,p 0xdb6b94940a49c890628b1483162882),(85,p 0xdb6b94940949c890628b1483122082),(254,p 0xdb6a94940949c88e628b14830e1882),(678,p 0xdaea92940949c88e628b14830e1882),(85,p 0xbaa4a5218c60e1882)] ?_
  decide +kernel

theorem step8852 : Forces 14 118 9 [1,0,4,0,3,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0xdb66a925ca41c990628f1883162882),(715,p 0xdae52924c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step8853 : Forces 14 118 9 [1,0,4,0,3,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(606,p 0xd9ab51b54a41c990628f1883162882),(455,p 0xd9ab51754941c890628b1483122082),(151,p 0xd9ab51554941c88e628b14830e1882),(455,p 0x2d6b26421018c60e1882)] ?_
  decide +kernel

theorem step8854 : Forces 14 118 9 [1,0,4,0,3,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0x6db5ca41c990628f1883162882),(833,p 0x6d54c941c78e628b14830e1882),(417,p 0x5d34c841c78c628b14830e1882),(416,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step3684 : Forces 14 118 8 [1,0,4,0,3,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8848⟩, True.intro⟩, step8849⟩, True.intro⟩, step8850⟩, True.intro⟩, step8851⟩, step8852⟩, step8853⟩, step8854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1655 : Forces 14 118 7 [1,0,4,0,3,0,6,0,0,0,0,5,2] [] Required := by
  refine advance 11 13 ?_ step3684
  decide +kernel

theorem step8855 : Forces 14 118 9 [1,0,4,0,3,0,0,6,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step8856 : Forces 14 118 9 [1,8,4,0,3,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(267,p 0xdb6d9894154c931468c41852082902),(800,p 0xdb6b94941344831468a41852082902),(133,p 0xdaa99294113463142108),(400,p 0x5d54c94a089a318a),(667,p 0x5d525291e318c)] ?_
  decide +kernel

theorem step8857 : Forces 14 118 9 [1,0,4,8,3,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step8858 : Forces 14 118 9 [1,0,4,0,3,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10005 [(341,p 0xdb6d9a941528e61272911c831a3082),(114,p 0xdb6d9a941524e612728f1c831a3082),(369,p 0xdb6b94941320e610728d1883122082),(71,p 0xdb6a94941120e610728b14830e1882),(57,p 0x1b55325282239cc10840e1882),(682,p 0xcaa4a521ce70e1882)] ?_
  decide +kernel

theorem step8859 : Forces 14 118 9 [1,0,4,0,3,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0xdb6d96940a49c992628d1883162882),(312,p 0xdb6b94940a49c990628d1483162882),(625,p 0xdb6a94940949c890628b1483122082),(313,p 0x1b55325281a318a10840e1882)] ?_
  decide +kernel

theorem step8860 : Forces 14 118 9 [1,0,4,0,3,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xdb66a9235482a992628f1883162882),(273,p 0xdb66a922d482a992628f1883162882),(181,p 0xdb66a922d482a990628d1883162882),(273,p 0xdb65a9229482a990628d1883162882),(455,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step8861 : Forces 14 118 9 [1,0,4,0,3,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 10001 [(522,p 0xd9ab51b2d282a990628d1883162882),(80,p 0xd9ab51729282a990628d1883162882),(61,p 0xd9ab517292826890628d1483162882),(180,p 0xd9ab517292826890628d1483122082),(362,p 0xd9ab515292826890628b1483122082),(361,p 0xb5ac4a523cd18c50e1882)] ?_
  decide +kernel

theorem step8862 : Forces 14 118 9 [1,0,4,0,3,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(244,p 0x6db31282a990628f1883162882),(213,p 0x6db2d282a990628f1883162882),(244,p 0x6db2d282a890628d1883162882),(92,p 0x6d525282288e628b14830e1882),(579,p 0x5d325282278c628b10830e1882),(427,p 0x154c94a089e318a10840e1882)] ?_
  decide +kernel

theorem step3685 : Forces 14 118 8 [1,0,4,0,3,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8856⟩, True.intro⟩, step8857⟩, True.intro⟩, step8858⟩, step8859⟩, True.intro⟩, step8860⟩, step8861⟩, step8862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1656 : Forces 14 118 7 [1,0,4,0,3,0,0,6,0,0,0,5,2] [] Required := by
  refine advance 11 13 ?_ step3685
  decide +kernel

theorem step1657 : Forces 14 118 7 [1,0,4,0,3,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(294,p 0x1b6cd524baa992628d1883162882),(588,p 0x1b6cd524aaa990628d1883162882),(294,p 0x1b54a5249a278e628b10830e1882),(295,p 0x1b294a2679a318a10840e1882),(294,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step1658 : Forces 14 118 7 [1,0,4,0,3,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 200 [(6,p 0x1b356a36baa990628f1883162882),(11,p 0x1b356a36aaa890628d1883162882),(6,p 0x1b356a2aaa6890628b14830e1882),(5,p 0x5ad64d13cd18c50e1882),(3,p 0x113cd18c50e1882),(2,p 0x111ce70e1882)] ?_
  decide +kernel

theorem step1659 : Forces 14 118 7 [1,0,4,0,3,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(455,p 0xdb6baa990628f1883162882),(259,p 0xdb6aa6890628d1883162882),(260,p 0xdaeaa688e628b1483122082),(32,p 0xdaa9a278e628b14830e1882),(33,p 0xba69a278c628b10830e1882),(584,p 0x2a9a689e318a10840e1882),(33,p 0x2a9a289e318a10840e1882)] ?_
  decide +kernel

theorem step776 : Forces 14 118 6 [1,0,4,0,3,0,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step1651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1652⟩, True.intro⟩, step1653⟩, True.intro⟩, step1654⟩, step1655⟩, step1656⟩, step1657⟩, step1658⟩, step1659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349 : Forces 14 118 5 [1,0,4,0,3,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step768⟩, True.intro⟩, step769⟩, True.intro⟩, step770⟩, step771⟩, step772⟩, step773⟩, step774⟩, step775⟩, step776⟩, True.intro⟩
  decide +kernel

theorem step350 : Forces 14 118 5 [1,0,0,4,3,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(108,p 0xdb6db6baa99062883106962882),(731,p 0xdb6db6baa99062873106962882),(107,p 0xdb6daa9a689062873105962882),(43,p 0xdb6ba69a278c628631058e1882),(22,p 0x6db5d34d13c631458e1882),(107,p 0x6db5534d13c631438e1882),(43,p 0xd9ab59144d18c50a1082),(22,p 0xd9ab59120e70a1082),(43,p 0x366ad621080a1082),(763,p 0x358c0a1082)] ?_
  decide +kernel

theorem step351 : Forces 14 118 5 [1,0,0,0,3,4,0,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(218,p 0xdb6db6daa51cc28e52279a3082),(363,p 0xdb6db6ba649cc24e51e69a3082),(54,p 0xdb6daaaa241cc20e51a58e1882),(236,p 0xdb6daa9a241cc1ce51a48e1882),(399,p 0xdb6baa9a239cc1ce51638e1882),(400,p 0x1b5d54c842038a1082),(18,p 0x365ad621080a1082),(299,p 0x358c0a1082)] ?_
  decide +kernel

end Pure14L118
