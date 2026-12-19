import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30843 : Forces 13 101 9 [1,0,0,0,4,7,0,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step120075 : Forces 13 101 11 [1,8,0,0,4,7,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step279097 : Forces 13 101 13 [1,8,10,0,4,7,0,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step279098 : Forces 13 101 13 [1,8,10,12,4,7,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step279099 : Forces 13 101 13 [1,8,10,0,4,7,12,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step279100 : Forces 13 101 13 [1,8,10,0,4,7,0,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step279101 : Forces 13 101 13 [1,8,10,0,4,7,0,0,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step191145 : Forces 13 101 12 [1,8,10,0,4,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279098⟩, True.intro⟩, True.intro⟩, step279099⟩, step279100⟩, True.intro⟩, step279101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120076 : Forces 13 101 11 [1,8,10,0,4,7,0,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step191145
  decide +kernel

theorem step279102 : Forces 13 101 13 [1,8,0,10,4,7,0,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step279103 : Forces 13 101 13 [1,8,12,10,4,7,0,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step363094 : Forces 13 101 14 [1,8,0,10,4,7,12,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363095 : Forces 13 101 14 [1,8,13,10,4,7,12,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step363096 : Forces 13 101 14 [1,8,0,10,4,7,12,13,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step363097 : Forces 13 101 14 [1,8,0,10,4,7,12,0,6,13,2,3] [] Required := by
  refine collision 3 6 8 11 21 ?_
  decide +kernel

theorem step279104 : Forces 13 101 13 [1,8,0,10,4,7,12,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step363094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363096⟩, True.intro⟩, step363097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279105 : Forces 13 101 13 [1,8,0,10,4,7,0,12,6,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c834518828c2),(1,p 0xc98a48c520992730839439c834518828c2),(1,p 0x325a923c739818c6)] ?_
  decide +kernel

theorem step279106 : Forces 13 101 13 [1,8,0,10,4,7,0,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step191146 : Forces 13 101 12 [1,8,0,10,4,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279104⟩, step279105⟩, True.intro⟩, step279106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120077 : Forces 13 101 11 [1,8,0,10,4,7,0,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step191146
  decide +kernel

theorem step279107 : Forces 13 101 13 [1,8,0,0,4,7,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step279108 : Forces 13 101 13 [1,8,12,0,4,7,10,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step363098 : Forces 13 101 14 [1,8,0,12,4,7,10,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363099 : Forces 13 101 14 [1,8,13,12,4,7,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step363100 : Forces 13 101 14 [1,8,0,12,4,7,10,13,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step363101 : Forces 13 101 14 [1,8,0,12,4,7,10,0,6,13,2,3] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step279109 : Forces 13 101 13 [1,8,0,12,4,7,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step363098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363100⟩, True.intro⟩, step363101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363102 : Forces 13 101 14 [1,8,0,0,4,7,10,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363103 : Forces 13 101 14 [1,8,13,0,4,7,10,12,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step363104 : Forces 13 101 14 [1,8,0,13,4,7,10,12,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step363105 : Forces 13 101 14 [1,8,0,0,4,7,10,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step279110 : Forces 13 101 13 [1,8,0,0,4,7,10,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step363102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363103⟩, step363104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279111 : Forces 13 101 13 [1,8,0,0,4,7,10,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step191147 : Forces 13 101 12 [1,8,0,0,4,7,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279108⟩, step279109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279110⟩, True.intro⟩, step279111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120078 : Forces 13 101 11 [1,8,0,0,4,7,10,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step191147
  decide +kernel

theorem step279112 : Forces 13 101 13 [1,8,0,0,4,7,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step363106 : Forces 13 101 14 [1,8,12,0,4,7,0,10,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363107 : Forces 13 101 14 [1,8,12,13,4,7,0,10,6,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step363108 : Forces 13 101 14 [1,8,12,0,4,7,13,10,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step363109 : Forces 13 101 14 [1,8,12,0,4,7,0,10,6,13,2,3] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step279113 : Forces 13 101 13 [1,8,12,0,4,7,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step363106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363107⟩, True.intro⟩, True.intro⟩, step363108⟩, True.intro⟩, True.intro⟩, step363109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279114 : Forces 13 101 13 [1,8,0,12,4,7,0,10,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step363110 : Forces 13 101 14 [1,8,0,0,4,7,12,10,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363111 : Forces 13 101 14 [1,8,13,0,4,7,12,10,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step363112 : Forces 13 101 14 [1,8,0,13,4,7,12,10,6,0,2,3] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step363113 : Forces 13 101 14 [1,8,0,0,4,7,12,10,6,13,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step279115 : Forces 13 101 13 [1,8,0,0,4,7,12,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step363110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363111⟩, step363112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279116 : Forces 13 101 13 [1,8,0,0,4,7,0,10,6,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x111ce60e728d24318818c2),(1,p 0x111ce60e728d1c318818c2),(1,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step191148 : Forces 13 101 12 [1,8,0,0,4,7,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step279112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279113⟩, step279114⟩, True.intro⟩, True.intro⟩, step279115⟩, True.intro⟩, True.intro⟩, step279116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120079 : Forces 13 101 11 [1,8,0,0,4,7,0,10,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step191148
  decide +kernel

theorem step120080 : Forces 13 101 11 [1,8,0,0,4,7,0,0,6,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step65281 : Forces 13 101 10 [1,8,0,0,4,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120076⟩, step120077⟩, True.intro⟩, True.intro⟩, step120078⟩, step120079⟩, True.intro⟩, step120080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30844 : Forces 13 101 9 [1,8,0,0,4,7,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65281
  decide +kernel

theorem step65282 : Forces 13 101 10 [1,0,8,0,4,7,0,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step279117 : Forces 13 101 13 [1,9,8,0,4,7,0,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step279118 : Forces 13 101 13 [1,9,8,12,4,7,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step363114 : Forces 13 101 14 [1,9,8,0,4,7,12,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step363115 : Forces 13 101 14 [1,9,8,13,4,7,12,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step363116 : Forces 13 101 14 [1,9,8,0,4,7,12,13,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step363117 : Forces 13 101 14 [1,9,8,0,4,7,12,0,6,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step279119 : Forces 13 101 13 [1,9,8,0,4,7,12,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step363114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363116⟩, True.intro⟩, step363117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279120 : Forces 13 101 13 [1,9,8,0,4,7,0,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step279121 : Forces 13 101 13 [1,9,8,0,4,7,0,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191149 : Forces 13 101 12 [1,9,8,0,4,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279118⟩, True.intro⟩, True.intro⟩, step279119⟩, step279120⟩, True.intro⟩, step279121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120081 : Forces 13 101 11 [1,9,8,0,4,7,0,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step191149
  decide +kernel

theorem step65283 : Forces 13 101 10 [1,9,8,0,4,7,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120081
  decide +kernel

theorem step65284 : Forces 13 101 10 [1,0,8,9,4,7,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step120082 : Forces 13 101 11 [1,0,8,0,4,7,9,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step120083 : Forces 13 101 11 [1,10,8,0,4,7,9,0,6,0,2,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step120084 : Forces 13 101 11 [1,0,8,10,4,7,9,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step120085 : Forces 13 101 11 [1,0,8,0,4,7,9,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step120086 : Forces 13 101 11 [1,0,8,0,4,7,9,0,6,10,2,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step65285 : Forces 13 101 10 [1,0,8,0,4,7,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120083⟩, True.intro⟩, step120084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120085⟩, True.intro⟩, step120086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65286 : Forces 13 101 10 [1,0,8,0,4,7,0,9,6,0,2,3] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41524e612728d1883162882),(357,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e612728d1883122082),(1072,p 0xa1082)] ?_
  decide +kernel

theorem step65287 : Forces 13 101 10 [1,0,8,0,4,7,0,0,6,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step30845 : Forces 13 101 9 [1,0,8,0,4,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65283⟩, True.intro⟩, step65284⟩, True.intro⟩, True.intro⟩, step65285⟩, step65286⟩, True.intro⟩, step65287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30846 : Forces 13 101 9 [1,0,0,8,4,7,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(864,p 0x32629265324e61072873906962882),(124,p 0x3262924d320e60e72873905922082),(247,p 0x1931492688e730739448a1082),(370,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step65288 : Forces 13 101 10 [1,0,0,0,4,7,8,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step279122 : Forces 13 101 13 [1,9,0,0,4,7,8,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step363118 : Forces 13 101 14 [1,9,12,0,4,7,8,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411165 : Forces 13 101 15 [1,9,12,13,4,7,8,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411166 : Forces 13 101 15 [1,9,12,13,4,7,8,14,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step411167 : Forces 13 101 15 [1,9,12,13,4,7,8,0,6,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step363119 : Forces 13 101 14 [1,9,12,13,4,7,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411166⟩, True.intro⟩, step411167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363120 : Forces 13 101 14 [1,9,12,0,4,7,8,13,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step363121 : Forces 13 101 14 [1,9,12,0,4,7,8,0,6,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279123 : Forces 13 101 13 [1,9,12,0,4,7,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step363118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363120⟩, True.intro⟩, step363121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363122 : Forces 13 101 14 [1,9,0,12,4,7,8,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363123 : Forces 13 101 14 [1,9,13,12,4,7,8,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step363124 : Forces 13 101 14 [1,9,0,12,4,7,8,13,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step363125 : Forces 13 101 14 [1,9,0,12,4,7,8,0,6,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279124 : Forces 13 101 13 [1,9,0,12,4,7,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step363122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363124⟩, True.intro⟩, step363125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279125 : Forces 13 101 13 [1,9,0,0,4,7,8,12,6,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f34518828c2)] ?_
  decide +kernel

theorem step279126 : Forces 13 101 13 [1,9,0,0,4,7,8,0,6,12,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step191150 : Forces 13 101 12 [1,9,0,0,4,7,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279123⟩, step279124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279125⟩, True.intro⟩, step279126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120087 : Forces 13 101 11 [1,9,0,0,4,7,8,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step191150
  decide +kernel

theorem step65289 : Forces 13 101 10 [1,9,0,0,4,7,8,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120087
  decide +kernel

theorem step120088 : Forces 13 101 11 [1,0,9,0,4,7,8,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step120089 : Forces 13 101 11 [1,10,9,0,4,7,8,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step120090 : Forces 13 101 11 [1,0,9,10,4,7,8,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step120091 : Forces 13 101 11 [1,0,9,0,4,7,8,10,6,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step120092 : Forces 13 101 11 [1,0,9,0,4,7,8,0,6,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step65290 : Forces 13 101 10 [1,0,9,0,4,7,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120089⟩, True.intro⟩, step120090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120091⟩, True.intro⟩, step120092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65291 : Forces 13 101 10 [1,0,0,9,4,7,8,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65292 : Forces 13 101 10 [1,0,0,0,4,7,8,9,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step65293 : Forces 13 101 10 [1,0,0,0,4,7,8,0,6,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step30847 : Forces 13 101 9 [1,0,0,0,4,7,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65289⟩, step65290⟩, step65291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65292⟩, True.intro⟩, step65293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30848 : Forces 13 101 9 [1,0,0,0,4,7,0,8,6,0,2,3] [] Required := by
  refine priced 10001 [(741,p 0x32629231482649cc24e51e6962882),(370,p 0x32629231482641cc20e51a58e1882),(741,p 0x38a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step30849 : Forces 13 101 9 [1,0,0,0,4,7,0,0,6,8,2,3] [] Required := by
  refine priced 10000 [(714,p 0xca649cc20e51e5962882),(179,p 0x9a239cc1ce51a58e1882),(714,p 0x4d11ce61638e1882),(179,p 0x44f1ce61638e1882)] ?_
  decide +kernel

theorem step14091 : Forces 13 101 8 [1,0,0,0,4,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step30843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30844⟩, step30845⟩, step30846⟩, True.intro⟩, True.intro⟩, step30847⟩, step30848⟩, True.intro⟩, step30849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30850 : Forces 13 101 9 [1,0,0,0,4,0,7,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step120093 : Forces 13 101 11 [1,8,0,0,4,0,7,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step191151 : Forces 13 101 12 [1,8,10,0,4,0,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step279127 : Forces 13 101 13 [1,8,10,11,4,0,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step279128 : Forces 13 101 13 [1,8,10,11,4,12,7,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step279129 : Forces 13 101 13 [1,8,10,11,4,0,7,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step279130 : Forces 13 101 13 [1,8,10,11,4,0,7,0,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step191152 : Forces 13 101 12 [1,8,10,11,4,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279128⟩, True.intro⟩, step279129⟩, True.intro⟩, step279130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191153 : Forces 13 101 12 [1,8,10,0,4,11,7,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step191154 : Forces 13 101 12 [1,8,10,0,4,0,7,11,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step191155 : Forces 13 101 12 [1,8,10,0,4,0,7,0,6,11,2,3] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step120094 : Forces 13 101 11 [1,8,10,0,4,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191152⟩, True.intro⟩, step191153⟩, True.intro⟩, step191154⟩, True.intro⟩, step191155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191156 : Forces 13 101 12 [1,8,0,10,4,0,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step279131 : Forces 13 101 13 [1,8,11,10,4,0,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step279132 : Forces 13 101 13 [1,8,11,10,4,12,7,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step279133 : Forces 13 101 13 [1,8,11,10,4,0,7,12,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step279134 : Forces 13 101 13 [1,8,11,10,4,0,7,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step191157 : Forces 13 101 12 [1,8,11,10,4,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279132⟩, True.intro⟩, step279133⟩, True.intro⟩, step279134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279135 : Forces 13 101 13 [1,8,0,10,4,11,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279136 : Forces 13 101 13 [1,8,12,10,4,11,7,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step279137 : Forces 13 101 13 [1,8,0,10,4,11,7,12,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step279138 : Forces 13 101 13 [1,8,0,10,4,11,7,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step191158 : Forces 13 101 12 [1,8,0,10,4,11,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279137⟩, True.intro⟩, step279138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279139 : Forces 13 101 13 [1,8,0,10,4,0,7,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step363126 : Forces 13 101 14 [1,8,12,10,4,0,7,11,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step363127 : Forces 13 101 14 [1,8,12,10,4,13,7,11,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step363128 : Forces 13 101 14 [1,8,12,10,4,0,7,11,6,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step279140 : Forces 13 101 13 [1,8,12,10,4,0,7,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step363126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279141 : Forces 13 101 13 [1,8,0,10,4,12,7,11,6,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step279142 : Forces 13 101 13 [1,8,0,10,4,0,7,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191159 : Forces 13 101 12 [1,8,0,10,4,0,7,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step279139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279140⟩, True.intro⟩, True.intro⟩, step279141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191160 : Forces 13 101 12 [1,8,0,10,4,0,7,0,6,11,2,3] [] Required := by
  refine priced 10001 [(345,p 0x32620e4c831439882c518828c2),(1379,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step120095 : Forces 13 101 11 [1,8,0,10,4,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191157⟩, True.intro⟩, True.intro⟩, step191158⟩, True.intro⟩, step191159⟩, True.intro⟩, step191160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191161 : Forces 13 101 12 [1,8,0,0,4,10,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step279143 : Forces 13 101 13 [1,8,11,0,4,10,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step279144 : Forces 13 101 13 [1,8,11,12,4,10,7,0,6,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step279145 : Forces 13 101 13 [1,8,11,0,4,10,7,12,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step279146 : Forces 13 101 13 [1,8,11,0,4,10,7,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step191162 : Forces 13 101 12 [1,8,11,0,4,10,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279145⟩, True.intro⟩, step279146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279147 : Forces 13 101 13 [1,8,0,11,4,10,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279148 : Forces 13 101 13 [1,8,12,11,4,10,7,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step279149 : Forces 13 101 13 [1,8,0,11,4,10,7,12,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step279150 : Forces 13 101 13 [1,8,0,11,4,10,7,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step191163 : Forces 13 101 12 [1,8,0,11,4,10,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279149⟩, True.intro⟩, step279150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191164 : Forces 13 101 12 [1,8,0,0,4,10,7,11,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step191165 : Forces 13 101 12 [1,8,0,0,4,10,7,0,6,11,2,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step120096 : Forces 13 101 11 [1,8,0,0,4,10,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191162⟩, step191163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191164⟩, True.intro⟩, step191165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120097 : Forces 13 101 11 [1,8,0,0,4,0,7,10,6,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step120098 : Forces 13 101 11 [1,8,0,0,4,0,7,0,6,10,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step65294 : Forces 13 101 10 [1,8,0,0,4,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120094⟩, step120095⟩, True.intro⟩, step120096⟩, True.intro⟩, step120097⟩, True.intro⟩, step120098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30851 : Forces 13 101 9 [1,8,0,0,4,0,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65294
  decide +kernel

theorem step65295 : Forces 13 101 10 [1,0,8,0,4,0,7,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step191166 : Forces 13 101 12 [1,9,8,0,4,0,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step191167 : Forces 13 101 12 [1,9,8,11,4,0,7,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step191168 : Forces 13 101 12 [1,9,8,0,4,11,7,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step191169 : Forces 13 101 12 [1,9,8,0,4,0,7,11,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step191170 : Forces 13 101 12 [1,9,8,0,4,0,7,0,6,11,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step120099 : Forces 13 101 11 [1,9,8,0,4,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191167⟩, True.intro⟩, step191168⟩, True.intro⟩, step191169⟩, True.intro⟩, step191170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65296 : Forces 13 101 10 [1,9,8,0,4,0,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120099
  decide +kernel

theorem step65297 : Forces 13 101 10 [1,0,8,9,4,0,7,0,6,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step120100 : Forces 13 101 11 [1,0,8,0,4,9,7,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step279151 : Forces 13 101 13 [1,10,8,0,4,9,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step279152 : Forces 13 101 13 [1,10,8,12,4,9,7,0,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step279153 : Forces 13 101 13 [1,10,8,0,4,9,7,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step279154 : Forces 13 101 13 [1,10,8,0,4,9,7,0,6,12,2,3] [] Required := by
  refine collision 4 7 8 11 20 ?_
  decide +kernel

theorem step191171 : Forces 13 101 12 [1,10,8,0,4,9,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279153⟩, True.intro⟩, step279154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120101 : Forces 13 101 11 [1,10,8,0,4,9,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step191171
  decide +kernel

theorem step120102 : Forces 13 101 11 [1,0,8,10,4,9,7,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step120103 : Forces 13 101 11 [1,0,8,0,4,9,7,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step120104 : Forces 13 101 11 [1,0,8,0,4,9,7,0,6,10,2,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step65298 : Forces 13 101 10 [1,0,8,0,4,9,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120101⟩, True.intro⟩, step120102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120103⟩, True.intro⟩, step120104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65299 : Forces 13 101 10 [1,0,8,0,4,0,7,9,6,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step65300 : Forces 13 101 10 [1,0,8,0,4,0,7,0,6,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30852 : Forces 13 101 9 [1,0,8,0,4,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65296⟩, True.intro⟩, step65297⟩, True.intro⟩, step65298⟩, True.intro⟩, step65299⟩, True.intro⟩, step65300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65301 : Forces 13 101 10 [1,0,0,8,4,0,7,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step191172 : Forces 13 101 12 [1,9,0,8,4,0,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step191173 : Forces 13 101 12 [1,9,11,8,4,0,7,0,6,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x32629264b41c99262873103986),(1,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step191174 : Forces 13 101 12 [1,9,0,8,4,11,7,0,6,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0xc98a499310712830941442083c618830c2),(151,p 0x3262924c941c420c2c418820c2),(606,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step191175 : Forces 13 101 12 [1,9,0,8,4,0,7,11,6,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step191176 : Forces 13 101 12 [1,9,0,8,4,0,7,0,6,11,2,3] [] Required := by
  refine priced 10001 [(345,p 0x32620e4c831439882c518828c2),(1379,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step120105 : Forces 13 101 11 [1,9,0,8,4,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191173⟩, True.intro⟩, True.intro⟩, step191174⟩, True.intro⟩, step191175⟩, True.intro⟩, step191176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65302 : Forces 13 101 10 [1,9,0,8,4,0,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120105
  decide +kernel

theorem step65303 : Forces 13 101 10 [1,0,9,8,4,0,7,0,6,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step65304 : Forces 13 101 10 [1,0,0,8,4,9,7,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65305 : Forces 13 101 10 [1,0,0,8,4,0,7,9,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step65306 : Forces 13 101 10 [1,0,0,8,4,0,7,0,6,9,2,3] [] Required := by
  refine priced 7 [(1,p 0x5c941c88e62873105922082)] ?_
  decide +kernel

theorem step30853 : Forces 13 101 9 [1,0,0,8,4,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65302⟩, step65303⟩, True.intro⟩, True.intro⟩, step65304⟩, True.intro⟩, step65305⟩, True.intro⟩, step65306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65307 : Forces 13 101 10 [1,0,0,0,4,8,7,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step191177 : Forces 13 101 12 [1,9,0,0,4,8,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step363129 : Forces 13 101 14 [1,9,11,0,4,8,7,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step363130 : Forces 13 101 14 [1,9,11,13,4,8,7,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step363131 : Forces 13 101 14 [1,9,11,0,4,8,7,13,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step363132 : Forces 13 101 14 [1,9,11,0,4,8,7,0,6,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279155 : Forces 13 101 13 [1,9,11,0,4,8,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step363129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363131⟩, True.intro⟩, step363132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191178 : Forces 13 101 12 [1,9,11,0,4,8,7,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279155
  decide +kernel

theorem step191179 : Forces 13 101 12 [1,9,0,11,4,8,7,0,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step191180 : Forces 13 101 12 [1,9,0,0,4,8,7,11,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step191181 : Forces 13 101 12 [1,9,0,0,4,8,7,0,6,11,2,3] [] Required := by
  refine collision 4 7 8 11 19 ?_
  decide +kernel

theorem step120106 : Forces 13 101 11 [1,9,0,0,4,8,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191178⟩, step191179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191180⟩, True.intro⟩, step191181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65308 : Forces 13 101 10 [1,9,0,0,4,8,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120106
  decide +kernel

theorem step120107 : Forces 13 101 11 [1,0,9,0,4,8,7,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step120108 : Forces 13 101 11 [1,10,9,0,4,8,7,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step120109 : Forces 13 101 11 [1,0,9,10,4,8,7,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step120110 : Forces 13 101 11 [1,0,9,0,4,8,7,10,6,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step120111 : Forces 13 101 11 [1,0,9,0,4,8,7,0,6,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step65309 : Forces 13 101 10 [1,0,9,0,4,8,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120108⟩, True.intro⟩, step120109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120110⟩, True.intro⟩, step120111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65310 : Forces 13 101 10 [1,0,0,9,4,8,7,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65311 : Forces 13 101 10 [1,0,0,0,4,8,7,9,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step65312 : Forces 13 101 10 [1,0,0,0,4,8,7,0,6,9,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step30854 : Forces 13 101 9 [1,0,0,0,4,8,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65308⟩, step65309⟩, step65310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65311⟩, True.intro⟩, step65312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30855 : Forces 13 101 9 [1,0,0,0,4,0,7,8,6,0,2,3] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step30856 : Forces 13 101 9 [1,0,0,0,4,0,7,0,6,8,2,3] [] Required := by
  refine priced 10000 [(357,p 0xc9883911cc51e5962882),(714,p 0x992838f1cc51e58e1882),(1072,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step14092 : Forces 13 101 8 [1,0,0,0,4,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step30850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30851⟩, step30852⟩, step30853⟩, True.intro⟩, step30854⟩, True.intro⟩, step30855⟩, True.intro⟩, step30856⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
