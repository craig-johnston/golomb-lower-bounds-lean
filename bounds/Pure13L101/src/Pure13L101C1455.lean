import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40532 : Forces 13 101 9 [1,0,0,0,0,6,4,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step223625 : Forces 13 101 12 [1,8,0,0,0,6,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step317030 : Forces 13 101 13 [1,8,11,0,0,6,4,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step317031 : Forces 13 101 13 [1,8,11,12,0,6,4,0,3,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3948)] ?_
  decide +kernel

theorem step386461 : Forces 13 101 14 [1,8,11,0,12,6,4,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423456 : Forces 13 101 15 [1,8,11,13,12,6,4,0,3,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step423457 : Forces 13 101 15 [1,8,11,13,12,6,4,14,3,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step423458 : Forces 13 101 15 [1,8,11,13,12,6,4,0,3,14,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step386462 : Forces 13 101 14 [1,8,11,13,12,6,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step423456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423457⟩, True.intro⟩, step423458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386463 : Forces 13 101 14 [1,8,11,0,12,6,4,13,3,0,5,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step386464 : Forces 13 101 14 [1,8,11,0,12,6,4,0,3,13,5,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step317032 : Forces 13 101 13 [1,8,11,0,12,6,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386463⟩, True.intro⟩, step386464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317033 : Forces 13 101 13 [1,8,11,0,0,6,4,12,3,0,5,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step317034 : Forces 13 101 13 [1,8,11,0,0,6,4,0,3,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step223626 : Forces 13 101 12 [1,8,11,0,0,6,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step317030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317031⟩, step317032⟩, True.intro⟩, True.intro⟩, step317033⟩, True.intro⟩, step317034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223627 : Forces 13 101 12 [1,8,0,11,0,6,4,0,3,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step317035 : Forces 13 101 13 [1,8,0,0,11,6,4,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step317036 : Forces 13 101 13 [1,8,12,0,11,6,4,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step317037 : Forces 13 101 13 [1,8,0,12,11,6,4,0,3,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step317038 : Forces 13 101 13 [1,8,0,0,11,6,4,12,3,0,5,2] [] Required := by
  refine priced 40 [(2,p 0xc98a48c520628e314614a2933c718838c2),(1,p 0x19314916a40d24318818c2),(6,p 0x18c6)] ?_
  decide +kernel

theorem step317039 : Forces 13 101 13 [1,8,0,0,11,6,4,0,3,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step223628 : Forces 13 101 12 [1,8,0,0,11,6,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step317035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317036⟩, step317037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317038⟩, True.intro⟩, step317039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223629 : Forces 13 101 12 [1,8,0,0,0,6,4,11,3,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c5205a8e4cf2c418820c2),(588,p 0x3262923cd24418820c2),(1765,p 0x59218c6)] ?_
  decide +kernel

theorem step223630 : Forces 13 101 12 [1,8,0,0,0,6,4,0,3,11,5,2] [] Required := by
  refine priced 10000 [(455,p 0x54941c4a0c3cd24418820c2),(909,p 0x4c941c420c3cd24418820c2),(454,p 0x4c941c420c3cd24318818c2)] ?_
  decide +kernel

theorem step145058 : Forces 13 101 11 [1,8,0,0,0,6,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223626⟩, step223627⟩, step223628⟩, True.intro⟩, True.intro⟩, step223629⟩, True.intro⟩, step223630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84110 : Forces 13 101 10 [1,8,0,0,0,6,4,0,3,0,5,2] [] Required := by
  refine advance 5 7 ?_ step145058
  decide +kernel

theorem step40533 : Forces 13 101 9 [1,8,0,0,0,6,4,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step84110
  decide +kernel

theorem step84111 : Forces 13 101 10 [1,0,8,0,0,6,4,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step84112 : Forces 13 101 10 [1,9,8,0,0,6,4,0,3,0,5,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step84113 : Forces 13 101 10 [1,0,8,9,0,6,4,0,3,0,5,2] [] Required := by
  refine priced 10000 [(161,p 0x19314932520e25062639481ca3162882),(162,p 0x1931492a4a0e25061e314814a3122082),(483,p 0x193149264a0e25061e314814a3122082),(323,p 0xc98a493250710830f18a4122082),(484,p 0xc96a493250710830f18a4122082)] ?_
  decide +kernel

theorem step84114 : Forces 13 101 10 [1,0,8,0,9,6,4,0,3,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a493250712830f1483122082),(834,p 0xc98a493250712830d10830e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step84115 : Forces 13 101 10 [1,0,8,0,0,6,4,9,3,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520528e4cd1883122082),(555,p 0x64c52452903cd1483122082),(556,p 0x529434910830e1882),(277,p 0x34910830e1882)] ?_
  decide +kernel

theorem step84116 : Forces 13 101 10 [1,0,8,0,0,6,4,0,3,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step40534 : Forces 13 101 9 [1,0,8,0,0,6,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step84111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84112⟩, True.intro⟩, step84113⟩, step84114⟩, True.intro⟩, True.intro⟩, step84115⟩, True.intro⟩, step84116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40535 : Forces 13 101 9 [1,0,0,8,0,6,4,0,3,0,5,2] [] Required := by
  refine priced 10002 [(714,p 0x3262925c941c4a0c3c72906922082),(715,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step40536 : Forces 13 101 9 [1,0,0,0,8,6,4,0,3,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58e1882),(1666,p 0x38a1082)] ?_
  decide +kernel

theorem step40537 : Forces 13 101 9 [1,0,0,0,0,6,4,8,3,0,5,2] [] Required := by
  refine priced 9999 [(86,p 0x326292314818a38c518ca68a24082),(29,p 0x326292314818a38c5189a68a24082),(86,p 0x326292314818a38c51899e79e3882),(891,p 0x64c52479a4922082),(431,p 0xc52869638e1882)] ?_
  decide +kernel

theorem step40538 : Forces 13 101 9 [1,0,0,0,0,6,4,0,3,8,5,2] [] Required := by
  refine priced 10001 [(417,p 0xa92838941879e4922082),(625,p 0x992838841879a4922082),(416,p 0x992838841879a48e1882),(209,p 0x4c841c79a48e1882),(208,p 0x4c841c69638e1882),(208,p 0x4c841c69638a1082)] ?_
  decide +kernel

theorem step18321 : Forces 13 101 8 [1,0,0,0,0,6,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40533⟩, step40534⟩, step40535⟩, step40536⟩, True.intro⟩, True.intro⟩, step40537⟩, True.intro⟩, step40538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8478 : Forces 13 101 7 [1,0,0,0,0,6,4,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18321
  decide +kernel

theorem step8479 : Forces 13 101 7 [1,0,0,0,0,0,4,6,3,0,5,2] [] Required := by
  refine priced 10000 [(282,p 0x64c52462903147329a26962882),(234,p 0x64c524629031472699e5962882),(94,p 0x32629231482689e5962882),(235,p 0x32629231482689a5962882),(704,p 0x1a59238e1882)] ?_
  decide +kernel

theorem step8480 : Forces 13 101 7 [1,0,0,0,0,0,4,0,3,6,5,2] [] Required := by
  refine priced 10002 [(455,p 0x192d072279e5922082),(454,p 0x1325071e79658e1882),(909,p 0x1321071e69648e1882),(909,p 0x21081e59638a1082)] ?_
  decide +kernel

theorem step976 : Forces 13 101 5 [1,0,0,0,0,0,0,4,3,0,0,2] [] Required := by
  refine priced 10000 [(74,p 0x32c98a48c520baa9a669a3082),(148,p 0x32c98a48c520aa699a6962882),(297,p 0x32c98a48c520aa689a5962882),(148,p 0x32c98a48c5209a689a5962882),(370,p 0x32c98a48c5209a689a5922082),(222,p 0xc5ac79a59238e1882),(371,p 0xc5ac79a59238a1082),(222,p 0xc5ac318c10840a1082)] ?_
  decide +kernel

theorem step977 : Forces 13 101 5 [1,0,0,0,0,0,0,0,3,4,0,2] [] Required := by
  refine priced 10000 [(312,p 0x3262d4316932caa99e79a3082),(147,p 0x3262d431692ea9e79a4922082),(607,p 0x3262d431692a99e79a4922082),(148,p 0x3262d431692a99e79a48e1882),(147,p 0x3262d431692a79e79648e1882),(74,p 0x3262d42d692279e69238e1882),(6,p 0x2d6b0e738529438e1882),(62,p 0xb5ac39ce14a50a1082),(6,p 0x39ce14a50a1082),(360,p 0xa1082)] ?_
  decide +kernel

theorem step3235 : Forces 13 101 6 [1,0,0,0,0,0,0,0,3,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x193149329a689e5962882),(1,p 0x193149269a279a4922082),(1,p 0x314a2689e69638e1882)] ?_
  decide +kernel

theorem step3236 : Forces 13 101 6 [1,5,0,0,0,0,0,0,3,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step18322 : Forces 13 101 8 [1,0,5,0,0,0,0,0,3,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step84117 : Forces 13 101 10 [1,7,5,0,0,0,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a278a41852082902),(1,p 0x64c5249a689e68841842082102),(1,p 0xc5289a279a2908)] ?_
  decide +kernel

theorem step84118 : Forces 13 101 10 [1,7,5,9,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 33 [(3,p 0x3262925534cf18a40a51852882942),(2,p 0xc98a4934d13452902946),(1,p 0x2679a294a)] ?_
  decide +kernel

theorem step145059 : Forces 13 101 11 [1,7,5,0,9,0,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step145060 : Forces 13 101 11 [1,7,5,10,9,0,0,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step223631 : Forces 13 101 12 [1,7,5,0,9,10,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223632 : Forces 13 101 12 [1,7,5,11,9,10,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step423459 : Forces 13 101 15 [1,7,5,0,9,10,11,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423460 : Forces 13 101 15 [1,7,5,14,9,10,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step440761 : Forces 13 101 16 [1,7,5,0,9,10,11,14,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440762 : Forces 13 101 16 [1,7,5,15,9,10,11,14,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step440763 : Forces 13 101 16 [1,7,5,0,9,10,11,14,3,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step423461 : Forces 13 101 15 [1,7,5,0,9,10,11,14,3,0,4,2] [] Required := by
  refine splitGap ?_ step440761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423462 : Forces 13 101 15 [1,7,5,0,9,10,11,0,3,14,4,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step386465 : Forces 13 101 14 [1,7,5,0,9,10,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423461⟩, True.intro⟩, step423462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317040 : Forces 13 101 13 [1,7,5,0,9,10,11,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step386465
  decide +kernel

theorem step223633 : Forces 13 101 12 [1,7,5,0,9,10,11,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step317040
  decide +kernel

theorem step440764 : Forces 13 101 16 [1,7,5,0,9,10,0,11,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step440765 : Forces 13 101 16 [1,7,5,15,9,10,0,11,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step447987 : Forces 13 101 17 [1,7,5,0,9,10,15,11,3,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447988 : Forces 13 101 17 [1,7,5,16,9,10,15,11,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step447989 : Forces 13 101 17 [1,7,5,0,9,10,15,11,3,16,4,2] [] Required := by
  refine collision 5 7 8 12 25 ?_
  decide +kernel

theorem step440766 : Forces 13 101 16 [1,7,5,0,9,10,15,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step447987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440767 : Forces 13 101 16 [1,7,5,0,9,10,0,11,3,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step423463 : Forces 13 101 15 [1,7,5,0,9,10,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step440764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440765⟩, True.intro⟩, True.intro⟩, step440766⟩, True.intro⟩, True.intro⟩, step440767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386466 : Forces 13 101 14 [1,7,5,0,9,10,0,11,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step423463
  decide +kernel

theorem step317041 : Forces 13 101 13 [1,7,5,0,9,10,0,11,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step386466
  decide +kernel

theorem step223634 : Forces 13 101 12 [1,7,5,0,9,10,0,11,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step317041
  decide +kernel

theorem step223635 : Forces 13 101 12 [1,7,5,0,9,10,0,0,3,11,4,2] [] Required := by
  refine priced 2 [(1,p 0x2508122106)] ?_
  decide +kernel

theorem step145061 : Forces 13 101 11 [1,7,5,0,9,10,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223632⟩, True.intro⟩, True.intro⟩, step223633⟩, step223634⟩, True.intro⟩, step223635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223636 : Forces 13 101 12 [1,7,5,0,9,0,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223637 : Forces 13 101 12 [1,7,5,11,9,0,10,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step423464 : Forces 13 101 15 [1,7,5,0,9,11,10,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440768 : Forces 13 101 16 [1,7,5,14,9,11,10,0,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440769 : Forces 13 101 16 [1,7,5,14,9,11,10,15,3,0,4,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step440770 : Forces 13 101 16 [1,7,5,14,9,11,10,0,3,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step423465 : Forces 13 101 15 [1,7,5,14,9,11,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step440768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440769⟩, True.intro⟩, step440770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440771 : Forces 13 101 16 [1,7,5,0,9,11,10,14,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440772 : Forces 13 101 16 [1,7,5,15,9,11,10,14,3,0,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step440773 : Forces 13 101 16 [1,7,5,0,9,11,10,14,3,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step423466 : Forces 13 101 15 [1,7,5,0,9,11,10,14,3,0,4,2] [] Required := by
  refine splitGap ?_ step440771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423467 : Forces 13 101 15 [1,7,5,0,9,11,10,0,3,14,4,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step386467 : Forces 13 101 14 [1,7,5,0,9,11,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423466⟩, True.intro⟩, step423467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317042 : Forces 13 101 13 [1,7,5,0,9,11,10,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step386467
  decide +kernel

theorem step223638 : Forces 13 101 12 [1,7,5,0,9,11,10,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step317042
  decide +kernel

theorem step223639 : Forces 13 101 12 [1,7,5,0,9,0,10,11,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262923c631458a41842082102),(5000,p 0x318c)] ?_
  decide +kernel

theorem step223640 : Forces 13 101 12 [1,7,5,0,9,0,10,0,3,11,4,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step145062 : Forces 13 101 11 [1,7,5,0,9,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223637⟩, True.intro⟩, step223638⟩, True.intro⟩, step223639⟩, True.intro⟩, step223640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145063 : Forces 13 101 11 [1,7,5,0,9,0,0,10,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step145064 : Forces 13 101 11 [1,7,5,0,9,0,0,0,3,10,4,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step84119 : Forces 13 101 10 [1,7,5,0,9,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145060⟩, True.intro⟩, step145061⟩, step145062⟩, step145063⟩, True.intro⟩, step145064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145065 : Forces 13 101 11 [1,7,5,0,0,9,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step145066 : Forces 13 101 11 [1,7,5,10,0,9,0,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249a639cc3452902946),(1666,p 0x4c739c294a),(1667,p 0x739c294a)] ?_
  decide +kernel

theorem step223641 : Forces 13 101 12 [1,7,5,0,10,9,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223642 : Forces 13 101 12 [1,7,5,11,10,9,0,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0xc98a4954c939839ca)] ?_
  decide +kernel

theorem step423468 : Forces 13 101 15 [1,7,5,0,10,9,11,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423469 : Forces 13 101 15 [1,7,5,14,10,9,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step440774 : Forces 13 101 16 [1,7,5,0,10,9,11,14,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440775 : Forces 13 101 16 [1,7,5,15,10,9,11,14,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step440776 : Forces 13 101 16 [1,7,5,0,10,9,11,14,3,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step423470 : Forces 13 101 15 [1,7,5,0,10,9,11,14,3,0,4,2] [] Required := by
  refine splitGap ?_ step440774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423471 : Forces 13 101 15 [1,7,5,0,10,9,11,0,3,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step386468 : Forces 13 101 14 [1,7,5,0,10,9,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423470⟩, True.intro⟩, step423471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317043 : Forces 13 101 13 [1,7,5,0,10,9,11,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step386468
  decide +kernel

theorem step223643 : Forces 13 101 12 [1,7,5,0,10,9,11,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step317043
  decide +kernel

theorem step440777 : Forces 13 101 16 [1,7,5,0,10,9,0,11,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step440778 : Forces 13 101 16 [1,7,5,15,10,9,0,11,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step447990 : Forces 13 101 17 [1,7,5,0,10,9,15,11,3,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447991 : Forces 13 101 17 [1,7,5,16,10,9,15,11,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step447992 : Forces 13 101 17 [1,7,5,0,10,9,15,11,3,16,4,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step440779 : Forces 13 101 16 [1,7,5,0,10,9,15,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step447990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440780 : Forces 13 101 16 [1,7,5,0,10,9,0,11,3,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step423472 : Forces 13 101 15 [1,7,5,0,10,9,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step440777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440778⟩, True.intro⟩, True.intro⟩, step440779⟩, True.intro⟩, True.intro⟩, step440780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386469 : Forces 13 101 14 [1,7,5,0,10,9,0,11,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step423472
  decide +kernel

theorem step317044 : Forces 13 101 13 [1,7,5,0,10,9,0,11,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step386469
  decide +kernel

theorem step223644 : Forces 13 101 12 [1,7,5,0,10,9,0,11,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step317044
  decide +kernel

theorem step223645 : Forces 13 101 12 [1,7,5,0,10,9,0,0,3,11,4,2] [] Required := by
  refine priced 2 [(1,p 0x2508122106)] ?_
  decide +kernel

theorem step145067 : Forces 13 101 11 [1,7,5,0,10,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223642⟩, True.intro⟩, True.intro⟩, step223643⟩, step223644⟩, True.intro⟩, step223645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223646 : Forces 13 101 12 [1,7,5,0,0,9,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step223647 : Forces 13 101 12 [1,7,5,11,0,9,10,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3452902946),(3333,p 0x8420294a)] ?_
  decide +kernel

theorem step423473 : Forces 13 101 15 [1,7,5,0,11,9,10,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423474 : Forces 13 101 15 [1,7,5,14,11,9,10,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step440781 : Forces 13 101 16 [1,7,5,0,11,9,10,14,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440782 : Forces 13 101 16 [1,7,5,15,11,9,10,14,3,0,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step440783 : Forces 13 101 16 [1,7,5,0,11,9,10,14,3,15,4,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step423475 : Forces 13 101 15 [1,7,5,0,11,9,10,14,3,0,4,2] [] Required := by
  refine splitGap ?_ step440781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423476 : Forces 13 101 15 [1,7,5,0,11,9,10,0,3,14,4,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step386470 : Forces 13 101 14 [1,7,5,0,11,9,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423475⟩, True.intro⟩, step423476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317045 : Forces 13 101 13 [1,7,5,0,11,9,10,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step386470
  decide +kernel

theorem step223648 : Forces 13 101 12 [1,7,5,0,11,9,10,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step317045
  decide +kernel

theorem step223649 : Forces 13 101 12 [1,7,5,0,0,9,10,11,3,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e58841842082102),(2857,p 0x162108),(1428,p 0x294a)] ?_
  decide +kernel

theorem step223650 : Forces 13 101 12 [1,7,5,0,0,9,10,0,3,11,4,2] [] Required := by
  refine priced 2 [(1,p 0x94206922106)] ?_
  decide +kernel

theorem step145068 : Forces 13 101 11 [1,7,5,0,0,9,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223647⟩, step223648⟩, True.intro⟩, True.intro⟩, step223649⟩, True.intro⟩, step223650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145069 : Forces 13 101 11 [1,7,5,0,0,9,0,10,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step145070 : Forces 13 101 11 [1,7,5,0,0,9,0,0,3,10,4,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step84120 : Forces 13 101 10 [1,7,5,0,0,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145066⟩, step145067⟩, True.intro⟩, step145068⟩, step145069⟩, True.intro⟩, step145070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145071 : Forces 13 101 11 [1,7,5,0,0,0,9,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step145072 : Forces 13 101 11 [1,7,5,10,0,0,9,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c524992838f3452902946),(3333,p 0x21081a294a)] ?_
  decide +kernel

theorem step223651 : Forces 13 101 12 [1,7,5,0,10,0,9,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223652 : Forces 13 101 12 [1,7,5,11,10,0,9,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step423477 : Forces 13 101 15 [1,7,5,0,10,11,9,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440784 : Forces 13 101 16 [1,7,5,14,10,11,9,0,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440785 : Forces 13 101 16 [1,7,5,14,10,11,9,15,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step440786 : Forces 13 101 16 [1,7,5,14,10,11,9,0,3,15,4,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step423478 : Forces 13 101 15 [1,7,5,14,10,11,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step440784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440785⟩, True.intro⟩, step440786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440787 : Forces 13 101 16 [1,7,5,0,10,11,9,14,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440788 : Forces 13 101 16 [1,7,5,15,10,11,9,14,3,0,4,2] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step440789 : Forces 13 101 16 [1,7,5,0,10,11,9,14,3,15,4,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step423479 : Forces 13 101 15 [1,7,5,0,10,11,9,14,3,0,4,2] [] Required := by
  refine splitGap ?_ step440787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423480 : Forces 13 101 15 [1,7,5,0,10,11,9,0,3,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step386471 : Forces 13 101 14 [1,7,5,0,10,11,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423479⟩, True.intro⟩, step423480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317046 : Forces 13 101 13 [1,7,5,0,10,11,9,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step386471
  decide +kernel

theorem step223653 : Forces 13 101 12 [1,7,5,0,10,11,9,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step317046
  decide +kernel

theorem step223654 : Forces 13 101 12 [1,7,5,0,10,0,9,11,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262923c631458a41842082102),(5000,p 0x318c)] ?_
  decide +kernel

theorem step223655 : Forces 13 101 12 [1,7,5,0,10,0,9,0,3,11,4,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step145073 : Forces 13 101 11 [1,7,5,0,10,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223652⟩, True.intro⟩, step223653⟩, True.intro⟩, step223654⟩, True.intro⟩, step223655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223656 : Forces 13 101 12 [1,7,5,0,0,10,9,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step223657 : Forces 13 101 12 [1,7,5,11,0,10,9,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3452902946),(3333,p 0x8420294a)] ?_
  decide +kernel

theorem step423481 : Forces 13 101 15 [1,7,5,0,11,10,9,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423482 : Forces 13 101 15 [1,7,5,14,11,10,9,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step440790 : Forces 13 101 16 [1,7,5,0,11,10,9,14,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440791 : Forces 13 101 16 [1,7,5,15,11,10,9,14,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step440792 : Forces 13 101 16 [1,7,5,0,11,10,9,14,3,15,4,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step423483 : Forces 13 101 15 [1,7,5,0,11,10,9,14,3,0,4,2] [] Required := by
  refine splitGap ?_ step440790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423484 : Forces 13 101 15 [1,7,5,0,11,10,9,0,3,14,4,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step386472 : Forces 13 101 14 [1,7,5,0,11,10,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423483⟩, True.intro⟩, step423484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317047 : Forces 13 101 13 [1,7,5,0,11,10,9,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step386472
  decide +kernel

theorem step223658 : Forces 13 101 12 [1,7,5,0,11,10,9,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step317047
  decide +kernel

theorem step223659 : Forces 13 101 12 [1,7,5,0,0,10,9,11,3,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e58841842082102),(2857,p 0x162108),(1428,p 0x294a)] ?_
  decide +kernel

theorem step223660 : Forces 13 101 12 [1,7,5,0,0,10,9,0,3,11,4,2] [] Required := by
  refine priced 2 [(1,p 0x94206922106)] ?_
  decide +kernel

theorem step145074 : Forces 13 101 11 [1,7,5,0,0,10,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223657⟩, step223658⟩, True.intro⟩, True.intro⟩, step223659⟩, True.intro⟩, step223660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145075 : Forces 13 101 11 [1,7,5,0,0,0,9,10,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step145076 : Forces 13 101 11 [1,7,5,0,0,0,9,0,3,10,4,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step84121 : Forces 13 101 10 [1,7,5,0,0,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145072⟩, step145073⟩, step145074⟩, True.intro⟩, step145075⟩, True.intro⟩, step145076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84122 : Forces 13 101 10 [1,7,5,0,0,0,0,9,3,0,4,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step84123 : Forces 13 101 10 [1,7,5,0,0,0,0,0,3,9,4,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step40539 : Forces 13 101 9 [1,7,5,0,0,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84118⟩, step84119⟩, step84120⟩, step84121⟩, step84122⟩, True.intro⟩, step84123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18323 : Forces 13 101 8 [1,7,5,0,0,0,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step40539
  decide +kernel

theorem step18324 : Forces 13 101 8 [1,0,5,7,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 10003 [(308,p 0x64c524ca699e394818a3162882),(230,p 0x64c524aa699e394818a3162882),(539,p 0x64c524aa699e314814a3122082),(308,p 0x64c5249a689a294814a3122082),(153,p 0x133cd14a50e1882)] ?_
  decide +kernel

end Pure13L101
