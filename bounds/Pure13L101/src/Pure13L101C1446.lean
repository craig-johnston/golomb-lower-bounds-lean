import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8400 : Forces 13 101 7 [1,0,5,0,0,4,0,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f1483162882),(1,p 0x1964c5249a641cc3cd1083122082),(1,p 0x19314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step8401 : Forces 13 101 7 [1,6,5,0,0,4,0,0,3,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step8402 : Forces 13 101 7 [1,0,5,6,0,4,0,0,3,0,0,2] [] Required := by
  refine priced 10002 [(96,p 0xcb2629255324e61e394818a3162882),(1173,p 0xcb2629255324e61e314818a3122082),(116,p 0x659314926990730f18a4122082),(38,p 0x1954a5249a239cc14a5122082),(173,p 0x65529492639ce14a5122082),(39,p 0x316b2639ce14a5122082)] ?_
  decide +kernel

theorem step18209 : Forces 13 101 8 [1,0,5,0,6,4,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step18210 : Forces 13 101 8 [1,7,5,0,6,4,0,0,3,0,0,2] [] Required := by
  refine priced 9998 [(526,p 0x65931492a992730739468c41852082902),(1579,p 0xcaa52924cf1ce6122106),(1316,p 0x32a94a4933c73982108),(263,p 0xcaa52924c739c2108),(263,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step18211 : Forces 13 101 8 [1,0,5,7,6,4,0,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939841ca1ce4162882),(1,p 0x1964c5249a641cc1ce5122082),(1,p 0x3262944d11ce60e1882)] ?_
  decide +kernel

theorem step18212 : Forces 13 101 8 [1,0,5,0,6,4,7,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18213 : Forces 13 101 8 [1,0,5,0,6,4,0,7,3,0,0,2] [] Required := by
  refine collision 4 6 7 9 10 ?_
  decide +kernel

theorem step18214 : Forces 13 101 8 [1,0,5,0,6,4,0,0,3,7,0,2] [] Required := by
  refine collision 4 6 8 10 10 ?_
  decide +kernel

theorem step40367 : Forces 13 101 9 [1,0,5,0,6,4,0,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step40368 : Forces 13 101 9 [1,8,5,0,6,4,0,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40369 : Forces 13 101 9 [1,0,5,8,6,4,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step40370 : Forces 13 101 9 [1,0,5,0,6,4,8,0,3,0,7,2] [] Required := by
  refine priced 10005 [(663,p 0x193149325a0e290612828f1c831a3082),(241,p 0x64c524990838b10830e1882),(602,p 0x294a0e1882)] ?_
  decide +kernel

theorem step40371 : Forces 13 101 9 [1,0,5,0,6,4,0,8,3,0,7,2] [] Required := by
  refine priced 9999 [(622,p 0x19314918a41324e612728f1883162882),(400,p 0x19314918a41324e612728d1483122082),(89,p 0x326292314810738d10830e1882),(622,p 0xa1082)] ?_
  decide +kernel

theorem step40372 : Forces 13 101 9 [1,0,5,0,6,4,0,0,3,8,7,2] [] Required := by
  refine priced 10002 [(179,p 0x6551ce60e728d1883162882),(357,p 0x5531ce60e728d18830e1882),(893,p 0x5531ce60e728b14830e1882),(357,p 0x4d11ce60e728b14830e1882),(178,p 0x9a239cc14840e1882),(357,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step18215 : Forces 13 101 8 [1,0,5,0,6,4,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40368⟩, True.intro⟩, step40369⟩, True.intro⟩, True.intro⟩, step40370⟩, step40371⟩, True.intro⟩, step40372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8403 : Forces 13 101 7 [1,0,5,0,6,4,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18210⟩, True.intro⟩, step18211⟩, True.intro⟩, True.intro⟩, step18212⟩, step18213⟩, True.intro⟩, step18214⟩, step18215⟩, True.intro⟩
  decide +kernel

theorem step18216 : Forces 13 101 8 [1,0,5,0,0,4,6,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step18217 : Forces 13 101 8 [1,7,5,0,0,4,6,0,3,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x6593149264a0e25061e68a41842082102),(1,p 0xcaa529225081a2108)] ?_
  decide +kernel

theorem step18218 : Forces 13 101 8 [1,0,5,7,0,4,6,0,3,0,0,2] [] Required := by
  refine priced 10002 [(566,p 0x65931492a4a0e25061e39481ca3122082),(94,p 0x32c98a493250712830f18a4122082),(868,p 0x32c98a493250710830f18a4122082),(95,p 0xcaa52924c941c420c14a5122082),(37,p 0x6552949264a0e21060a1082),(95,p 0x316b264a0e21060a1082)] ?_
  decide +kernel

theorem step18219 : Forces 13 101 8 [1,0,5,0,7,4,6,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18220 : Forces 13 101 8 [1,0,5,0,0,4,6,7,3,0,0,2] [] Required := by
  refine collision 5 7 7 9 10 ?_
  decide +kernel

theorem step18221 : Forces 13 101 8 [1,0,5,0,0,4,6,0,3,7,0,2] [] Required := by
  refine collision 5 7 8 10 10 ?_
  decide +kernel

theorem step40373 : Forces 13 101 9 [1,0,5,0,0,4,6,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step40374 : Forces 13 101 9 [1,8,5,0,0,4,6,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40375 : Forces 13 101 9 [1,0,5,8,0,4,6,0,3,0,7,2] [] Required := by
  refine priced 10001 [(469,p 0x19314932520e25061e394818a3162882),(156,p 0x1931492a4a0e25061e394818a3162882),(469,p 0x1931492a4a0e25061e314814a3122082),(156,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step40376 : Forces 13 101 9 [1,0,5,0,8,4,6,0,3,0,7,2] [] Required := by
  refine priced 10005 [(663,p 0x193149325a0e290612828f1c831a3082),(241,p 0x64c524990838b10830e1882),(602,p 0x294a0e1882)] ?_
  decide +kernel

theorem step40377 : Forces 13 101 9 [1,0,5,0,0,4,6,8,3,0,7,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c5a8c4d120831a3082),(909,p 0x629434910830e1882),(227,p 0x62942c910830e1882),(227,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step40378 : Forces 13 101 9 [1,0,5,0,0,4,6,0,3,8,7,2] [] Required := by
  refine priced 10002 [(1000,p 0x4c941c4a0c3cf1483122082),(667,p 0x4c941c4a0c3cb10830e1882),(333,p 0x14a50a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step18222 : Forces 13 101 8 [1,0,5,0,0,4,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40374⟩, True.intro⟩, step40375⟩, step40376⟩, True.intro⟩, True.intro⟩, step40377⟩, True.intro⟩, step40378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8404 : Forces 13 101 7 [1,0,5,0,0,4,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18217⟩, True.intro⟩, step18218⟩, step18219⟩, True.intro⟩, True.intro⟩, step18220⟩, True.intro⟩, step18221⟩, step18222⟩, True.intro⟩
  decide +kernel

theorem step8405 : Forces 13 101 7 [1,0,5,0,0,4,0,6,3,0,0,2] [] Required := by
  refine priced 10002 [(182,p 0xcb2629231482a49cc4cd18831a3082),(909,p 0xcb2629231482649cc44d1883122082),(364,p 0xc5ac78e730b10840e1882),(181,p 0xc5ac39ce10840e1882)] ?_
  decide +kernel

theorem step8406 : Forces 13 101 7 [1,0,5,0,0,4,0,0,3,6,0,2] [] Required := by
  refine priced 10001 [(137,p 0xc98b50c5a4cae51cc54f1c831a3082),(411,p 0xc98b50c5a4aaa49cc44d1883122082),(342,p 0xc98b50c5a4aa641cc3cd1883122082),(69,p 0xc98b50c5a4aa239cc3c910830e1882),(959,p 0x64c5a899e39cc34910830e1882)] ?_
  decide +kernel

theorem step18223 : Forces 13 101 8 [1,0,5,0,0,4,0,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step18224 : Forces 13 101 8 [1,7,5,0,0,4,0,0,3,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18225 : Forces 13 101 8 [1,0,5,7,0,4,0,0,3,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629255324e61e314818a3122082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step83876 : Forces 13 101 10 [1,0,5,0,7,4,0,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step316818 : Forces 13 101 13 [1,9,5,0,7,4,0,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step316819 : Forces 13 101 13 [1,9,5,12,7,4,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step386326 : Forces 13 101 14 [1,9,5,0,7,4,12,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386327 : Forces 13 101 14 [1,9,5,13,7,4,12,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386328 : Forces 13 101 14 [1,9,5,0,7,4,12,13,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386329 : Forces 13 101 14 [1,9,5,0,7,4,12,0,3,13,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step316820 : Forces 13 101 13 [1,9,5,0,7,4,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step386326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386328⟩, True.intro⟩, step386329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316821 : Forces 13 101 13 [1,9,5,0,7,4,0,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316822 : Forces 13 101 13 [1,9,5,0,7,4,0,0,3,12,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step223347 : Forces 13 101 12 [1,9,5,0,7,4,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316819⟩, True.intro⟩, True.intro⟩, step316820⟩, step316821⟩, True.intro⟩, step316822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144834 : Forces 13 101 11 [1,9,5,0,7,4,0,0,3,0,6,2] [] Required := by
  refine advance 4 6 ?_ step223347
  decide +kernel

theorem step83877 : Forces 13 101 10 [1,9,5,0,7,4,0,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144834
  decide +kernel

theorem step83878 : Forces 13 101 10 [1,0,5,9,7,4,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step144835 : Forces 13 101 11 [1,0,5,0,7,4,9,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144836 : Forces 13 101 11 [1,10,5,0,7,4,9,0,3,0,6,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step144837 : Forces 13 101 11 [1,0,5,10,7,4,9,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144838 : Forces 13 101 11 [1,0,5,0,7,4,9,10,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144839 : Forces 13 101 11 [1,0,5,0,7,4,9,0,3,10,6,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step83879 : Forces 13 101 10 [1,0,5,0,7,4,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144836⟩, True.intro⟩, step144837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144838⟩, True.intro⟩, step144839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83880 : Forces 13 101 10 [1,0,5,0,7,4,0,9,3,0,6,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step83881 : Forces 13 101 10 [1,0,5,0,7,4,0,0,3,9,6,2] [] Required := by
  refine priced 10000 [(714,p 0x5d324e60e728f1883122082),(238,p 0x4d11ce60e728d14830e1882),(953,p 0x9a239cc14840e1882),(238,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step40379 : Forces 13 101 9 [1,0,5,0,7,4,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83877⟩, True.intro⟩, step83878⟩, True.intro⟩, True.intro⟩, step83879⟩, step83880⟩, True.intro⟩, step83881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18226 : Forces 13 101 8 [1,0,5,0,7,4,0,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40379
  decide +kernel

theorem step83882 : Forces 13 101 10 [1,0,5,0,0,4,7,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step316823 : Forces 13 101 13 [1,9,5,0,0,4,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step316824 : Forces 13 101 13 [1,9,5,12,0,4,7,0,3,0,6,2] [] Required := by
  refine priced 10000 [(870,p 0x3262924c941c4a0c3c72902946),(434,p 0x193149264a0e25061e3148),(435,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step386330 : Forces 13 101 14 [1,9,5,0,12,4,7,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386331 : Forces 13 101 14 [1,9,5,13,12,4,7,0,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step386332 : Forces 13 101 14 [1,9,5,0,12,4,7,13,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386333 : Forces 13 101 14 [1,9,5,0,12,4,7,0,3,13,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step316825 : Forces 13 101 13 [1,9,5,0,12,4,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step386330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386332⟩, True.intro⟩, step386333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316826 : Forces 13 101 13 [1,9,5,0,0,4,7,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316827 : Forces 13 101 13 [1,9,5,0,0,4,7,0,3,12,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step223348 : Forces 13 101 12 [1,9,5,0,0,4,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316824⟩, step316825⟩, True.intro⟩, True.intro⟩, step316826⟩, True.intro⟩, step316827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144840 : Forces 13 101 11 [1,9,5,0,0,4,7,0,3,0,6,2] [] Required := by
  refine advance 5 7 ?_ step223348
  decide +kernel

theorem step83883 : Forces 13 101 10 [1,9,5,0,0,4,7,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144840
  decide +kernel

theorem step83884 : Forces 13 101 10 [1,0,5,9,0,4,7,0,3,0,6,2] [] Required := by
  refine priced 10000 [(161,p 0x19314932520e25062639481ca3162882),(162,p 0x1931492a4a0e25061e314814a3122082),(483,p 0x193149264a0e25061e314814a3122082),(323,p 0xc98a493250710830f18a4122082),(484,p 0xc96a493250710830f18a4122082)] ?_
  decide +kernel

theorem step144841 : Forces 13 101 11 [1,0,5,0,9,4,7,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144842 : Forces 13 101 11 [1,10,5,0,9,4,7,0,3,0,6,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step144843 : Forces 13 101 11 [1,0,5,10,9,4,7,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144844 : Forces 13 101 11 [1,0,5,0,9,4,7,10,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144845 : Forces 13 101 11 [1,0,5,0,9,4,7,0,3,10,6,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step83885 : Forces 13 101 10 [1,0,5,0,9,4,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144842⟩, True.intro⟩, step144843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144844⟩, True.intro⟩, step144845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83886 : Forces 13 101 10 [1,0,5,0,0,4,7,9,3,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520528e4cd1883122082),(555,p 0x64c52452903cd1483122082),(556,p 0x529434910830e1882),(277,p 0x34910830e1882)] ?_
  decide +kernel

theorem step83887 : Forces 13 101 10 [1,0,5,0,0,4,7,0,3,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step40380 : Forces 13 101 9 [1,0,5,0,0,4,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83883⟩, True.intro⟩, step83884⟩, step83885⟩, True.intro⟩, True.intro⟩, step83886⟩, True.intro⟩, step83887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18227 : Forces 13 101 8 [1,0,5,0,0,4,7,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40380
  decide +kernel

theorem step18228 : Forces 13 101 8 [1,0,5,0,0,4,0,7,3,0,6,2] [] Required := by
  refine priced 10000 [(69,p 0x32629231482649cc4cd1883162882),(1042,p 0x32629231482649cc44d1883122082),(139,p 0x2239cc34910830e1882),(35,p 0x39ce2c910830e1882),(590,p 0xe738b10840e1882),(35,p 0x10840e1882)] ?_
  decide +kernel

theorem step18229 : Forces 13 101 8 [1,0,5,0,0,4,0,0,3,7,6,2] [] Required := by
  refine priced 10001 [(463,p 0xca649cc3cd1883122082),(93,p 0xaa641cc3cd1883122082),(463,p 0xaa641cc3cd18830e1882),(92,p 0xa9e39cc3cd18830e1882),(1111,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step8407 : Forces 13 101 7 [1,0,5,0,0,4,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step18223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18224⟩, True.intro⟩, step18225⟩, step18226⟩, True.intro⟩, step18227⟩, step18228⟩, True.intro⟩, step18229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3219 : Forces 13 101 6 [1,0,5,0,0,4,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8401⟩, True.intro⟩, step8402⟩, step8403⟩, True.intro⟩, step8404⟩, step8405⟩, True.intro⟩, step8406⟩, step8407⟩, True.intro⟩
  decide +kernel

theorem step8408 : Forces 13 101 7 [1,0,0,5,0,4,0,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc4472905962882),(1,p 0x1964c5249a641cc3c62904922082),(1,p 0x64c5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step40381 : Forces 13 101 9 [1,6,0,5,0,4,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step40382 : Forces 13 101 9 [1,6,8,5,0,4,0,0,3,0,0,2] [] Required := by
  refine priced 10001 [(930,p 0x65931492a992730f18a40c51852882942),(233,p 0xcb262925511ce61a2948),(697,p 0x32a94a493447398294a),(233,p 0x32a94a4933c7398294a)] ?_
  decide +kernel

theorem step40383 : Forces 13 101 9 [1,6,0,5,8,4,0,0,3,0,0,2] [] Required := by
  refine priced 9999 [(571,p 0x659314932a94730939439c834618830c2),(286,p 0x65931492a992730739439c82c418820c2),(286,p 0x32c98a4933c739839ca24318818c2)] ?_
  decide +kernel

theorem step40384 : Forces 13 101 9 [1,6,0,5,0,4,8,0,3,0,0,2] [] Required := by
  refine priced 9999 [(115,p 0x65931492a4a0e25062649483c718838c2),(919,p 0x65931492a4a0e25061e394824418820c2),(460,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step40385 : Forces 13 101 9 [1,6,0,5,0,4,0,8,3,0,0,2] [] Required := by
  refine priced 10002 [(141,p 0x659314918a41528e626394834618830c2),(211,p 0x659314918a41528e622394834618830c2),(141,p 0x659314918a41528e622394834518828c2),(70,p 0x659314918a41324e61e31482c418820c2),(493,p 0x659314914a41324e61e31482c418820c2),(71,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step40386 : Forces 13 101 9 [1,6,0,5,0,4,0,0,3,8,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d265528e622394834518828c2),(312,p 0x64c5a862d255320e61e394824418820c2),(625,p 0x64c5a862d25531ce61e314824418820c2),(313,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step83888 : Forces 13 101 10 [1,6,0,5,0,4,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step83889 : Forces 13 101 10 [1,6,9,5,0,4,0,0,3,0,8,2] [] Required := by
  refine priced 10003 [(476,p 0x1931492a992730f18a40c51852882942),(953,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step83890 : Forces 13 101 10 [1,6,0,5,9,4,0,0,3,0,8,2] [] Required := by
  refine priced 10000 [(147,p 0x19314932a94730939441c834618830c2),(368,p 0x19314932a92730939439c834618830c2),(514,p 0x1931492a990730739439c82c418820c2),(221,p 0xc96a4933c739818c6)] ?_
  decide +kernel

theorem step83891 : Forces 13 101 10 [1,6,0,5,0,4,9,0,3,0,8,2] [] Required := by
  refine priced 10003 [(238,p 0x1931492a4a0e25061e394834618830c2),(1191,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step83892 : Forces 13 101 10 [1,6,0,5,0,4,0,9,3,0,8,2] [] Required := by
  refine priced 10002 [(171,p 0x19314918a41528e626414834618830c2),(85,p 0x19314918a41524e622394834618830c2),(342,p 0x19314918a41324e61e394834418820c2),(599,p 0x19314914a41324e61e31482c418820c2)] ?_
  decide +kernel

theorem step83893 : Forces 13 101 10 [1,6,0,5,0,4,0,0,3,9,8,2] [] Required := by
  refine priced 10 [(1,p 0x5d324e61e394824418820c2),(1,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step40387 : Forces 13 101 9 [1,6,0,5,0,4,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83889⟩, True.intro⟩, step83890⟩, True.intro⟩, step83891⟩, step83892⟩, True.intro⟩, step83893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18230 : Forces 13 101 8 [1,6,0,5,0,4,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40382⟩, True.intro⟩, step40383⟩, True.intro⟩, step40384⟩, step40385⟩, True.intro⟩, step40386⟩, step40387⟩, True.intro⟩
  decide +kernel

theorem step8409 : Forces 13 101 7 [1,6,0,5,0,4,0,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step18230
  decide +kernel

theorem step8410 : Forces 13 101 7 [1,0,6,5,0,4,0,0,3,0,0,2] [] Required := by
  refine priced 10002 [(96,p 0xcb2629255324e61e394818a3162882),(1173,p 0xcb2629255324e61e314818a3122082),(116,p 0x659314926990730f18a4122082),(38,p 0x1954a5249a239cc14a5122082),(173,p 0x65529492639ce14a5122082),(39,p 0x316b2639ce14a5122082)] ?_
  decide +kernel

theorem step8411 : Forces 13 101 7 [1,0,0,5,6,4,0,0,3,0,0,2] [] Required := by
  refine priced 10005 [(139,p 0xcb2629265528e612728939079e3882),(417,p 0xcb2629265524e612728939069a3082),(364,p 0xcb2629254f1ce60e72873906922082),(764,p 0x32a94a4911ce70a1082),(226,p 0x32529421080a1082)] ?_
  decide +kernel

theorem step8412 : Forces 13 101 7 [1,0,0,5,0,4,6,0,3,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step8413 : Forces 13 101 7 [1,0,0,5,0,4,0,6,3,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4c829069a3082),(571,p 0xcb2629231482649cc3c72906922082),(286,p 0xcb25a9229482649cc3462904922082),(857,p 0x316b0a1082)] ?_
  decide +kernel

theorem step8414 : Forces 13 101 7 [1,0,0,5,0,4,0,0,3,6,0,2] [] Required := by
  refine priced 10003 [(147,p 0xc98b50c5a4ca649cc3c729069a3082),(453,p 0xc98b50c5a4ca649cc3c72905922082),(133,p 0xc98b50c5a4aa641cc3c72905922082),(534,p 0xc98b50c5a4aa641cc3c72904922082),(133,p 0xc98b50c5a4a9e39cc3c62904922082),(67,p 0xc98b50c5a4a9e39cc34629048a1082)] ?_
  decide +kernel

theorem step8415 : Forces 13 101 7 [1,0,0,5,0,4,0,0,3,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x64c524ca649cc3c72906922082),(1,p 0x64c524aa649cc3c72906922082),(2,p 0xa1082)] ?_
  decide +kernel

theorem step3220 : Forces 13 101 6 [1,0,0,5,0,4,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8409⟩, step8410⟩, True.intro⟩, step8411⟩, True.intro⟩, step8412⟩, step8413⟩, True.intro⟩, step8414⟩, step8415⟩, True.intro⟩
  decide +kernel

end Pure13L101
