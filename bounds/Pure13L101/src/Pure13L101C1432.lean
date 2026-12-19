import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8333 : Forces 13 101 7 [1,0,4,0,0,5,0,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f1483162882),(1,p 0x1964c5249a641cc3cd1083122082),(1,p 0x19314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step8334 : Forces 13 101 7 [1,6,4,0,0,5,0,0,3,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step8335 : Forces 13 101 7 [1,0,4,6,0,5,0,0,3,0,0,2] [] Required := by
  refine priced 10002 [(96,p 0xcb2629255324e61e394818a3162882),(1173,p 0xcb2629255324e61e314818a3122082),(116,p 0x659314926990730f18a4122082),(38,p 0x1954a5249a239cc14a5122082),(173,p 0x65529492639ce14a5122082),(39,p 0x316b2639ce14a5122082)] ?_
  decide +kernel

theorem step18082 : Forces 13 101 8 [1,0,4,0,6,5,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step18083 : Forces 13 101 8 [1,7,4,0,6,5,0,0,3,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step18084 : Forces 13 101 8 [1,0,4,7,6,5,0,0,3,0,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step18085 : Forces 13 101 8 [1,0,4,0,6,5,7,0,3,0,0,2] [] Required := by
  refine priced 10002 [(625,p 0x6593149325a0e290612828f1c831a3082),(156,p 0x1964c524990838b10830e1882),(782,p 0x1954a524421010840e1882)] ?_
  decide +kernel

theorem step18086 : Forces 13 101 8 [1,0,4,0,6,5,0,7,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step18087 : Forces 13 101 8 [1,0,4,0,6,5,0,0,3,7,0,2] [] Required := by
  refine priced 250 [(13,p 0x64c5a862d265928e614728f1c831a3082),(2,p 0x64c5a862d254f1ce60e728d1483122082),(18,p 0x3262d431692678e730b10830e1882)] ?_
  decide +kernel

theorem step40132 : Forces 13 101 9 [1,0,4,0,6,5,0,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step40133 : Forces 13 101 9 [1,8,4,0,6,5,0,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40134 : Forces 13 101 9 [1,0,4,8,6,5,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step40135 : Forces 13 101 9 [1,0,4,0,6,5,8,0,3,0,7,2] [] Required := by
  refine priced 10005 [(663,p 0x193149325a0e290612828f1c831a3082),(241,p 0x64c524990838b10830e1882),(602,p 0x294a0e1882)] ?_
  decide +kernel

theorem step40136 : Forces 13 101 9 [1,0,4,0,6,5,0,8,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step40137 : Forces 13 101 9 [1,0,4,0,6,5,0,0,3,8,7,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step18088 : Forces 13 101 8 [1,0,4,0,6,5,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40133⟩, True.intro⟩, step40134⟩, True.intro⟩, True.intro⟩, step40135⟩, step40136⟩, True.intro⟩, step40137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8336 : Forces 13 101 7 [1,0,4,0,6,5,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18083⟩, True.intro⟩, step18084⟩, True.intro⟩, True.intro⟩, step18085⟩, step18086⟩, True.intro⟩, step18087⟩, step18088⟩, True.intro⟩
  decide +kernel

theorem step18089 : Forces 13 101 8 [1,0,4,0,0,5,6,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step18090 : Forces 13 101 8 [1,7,4,0,0,5,6,0,3,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step18091 : Forces 13 101 8 [1,0,4,7,0,5,6,0,3,0,0,2] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step18092 : Forces 13 101 8 [1,0,4,0,7,5,6,0,3,0,0,2] [] Required := by
  refine priced 10002 [(625,p 0x6593149325a0e290612828f1c831a3082),(156,p 0x1964c524990838b10830e1882),(782,p 0x1954a524421010840e1882)] ?_
  decide +kernel

theorem step18093 : Forces 13 101 8 [1,0,4,0,0,5,6,7,3,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32c98a48c520528e44d1883162882),(222,p 0x1964c524629044d1883162882),(126,p 0x1964c5245a9044d1483162882),(159,p 0x1964b524529044b1483162882),(601,p 0x32629434910830e1882),(32,p 0x3262942c910830e1882),(31,p 0x32529414a50e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step18094 : Forces 13 101 8 [1,0,4,0,0,5,6,0,3,7,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d264c41c520c4cf1c831a3082),(250,p 0x64c5a862d254a41c4a0c3cd1483122082),(562,p 0x64c5a862d24c941c420c3cd1083122082),(250,p 0xc98b50c5a44a103c910830e1882),(250,p 0x62d614a50e1882)] ?_
  decide +kernel

theorem step40138 : Forces 13 101 9 [1,0,4,0,0,5,6,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step40139 : Forces 13 101 9 [1,8,4,0,0,5,6,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40140 : Forces 13 101 9 [1,0,4,8,0,5,6,0,3,0,7,2] [] Required := by
  refine priced 10000 [(263,p 0x193149325a0e25062239481ca3162882),(263,p 0x193149264a0e25061e314814a3122082),(658,p 0x193149264a0e21061e294814a3122082),(395,p 0x192949264a0e21061e294814a3122082)] ?_
  decide +kernel

theorem step144527 : Forces 13 101 11 [1,0,4,0,8,5,6,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144528 : Forces 13 101 11 [1,10,4,0,8,5,6,0,3,0,7,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step144529 : Forces 13 101 11 [1,0,4,10,8,5,6,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144530 : Forces 13 101 11 [1,0,4,0,8,5,6,10,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144531 : Forces 13 101 11 [1,0,4,0,8,5,6,0,3,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step83544 : Forces 13 101 10 [1,0,4,0,8,5,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144528⟩, True.intro⟩, step144529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144530⟩, True.intro⟩, step144531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40141 : Forces 13 101 9 [1,0,4,0,8,5,6,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83544
  decide +kernel

theorem step40142 : Forces 13 101 9 [1,0,4,0,0,5,6,8,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 11 ?_
  decide +kernel

theorem step40143 : Forces 13 101 9 [1,0,4,0,0,5,6,0,3,8,7,2] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step18095 : Forces 13 101 8 [1,0,4,0,0,5,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40139⟩, True.intro⟩, step40140⟩, step40141⟩, True.intro⟩, True.intro⟩, step40142⟩, True.intro⟩, step40143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8337 : Forces 13 101 7 [1,0,4,0,0,5,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18090⟩, True.intro⟩, step18091⟩, step18092⟩, True.intro⟩, True.intro⟩, step18093⟩, True.intro⟩, step18094⟩, step18095⟩, True.intro⟩
  decide +kernel

theorem step8338 : Forces 13 101 7 [1,0,4,0,0,5,0,6,3,0,0,2] [] Required := by
  refine priced 10002 [(182,p 0xcb2629231482a49cc4cd18831a3082),(909,p 0xcb2629231482649cc44d1883122082),(364,p 0xc5ac78e730b10840e1882),(181,p 0xc5ac39ce10840e1882)] ?_
  decide +kernel

theorem step8339 : Forces 13 101 7 [1,0,4,0,0,5,0,0,3,6,0,2] [] Required := by
  refine priced 10001 [(137,p 0xc98b50c5a4cae51cc54f1c831a3082),(411,p 0xc98b50c5a4aaa49cc44d1883122082),(342,p 0xc98b50c5a4aa641cc3cd1883122082),(69,p 0xc98b50c5a4aa239cc3c910830e1882),(959,p 0x64c5a899e39cc34910830e1882)] ?_
  decide +kernel

theorem step18096 : Forces 13 101 8 [1,0,4,0,0,5,0,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step18097 : Forces 13 101 8 [1,7,4,0,0,5,0,0,3,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18098 : Forces 13 101 8 [1,0,4,7,0,5,0,0,3,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629255324e61e314818a3122082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step83545 : Forces 13 101 10 [1,0,4,0,7,5,0,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step222960 : Forces 13 101 12 [1,9,4,0,7,5,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step222961 : Forces 13 101 12 [1,9,4,11,7,5,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step440658 : Forces 13 101 16 [1,9,4,0,7,5,11,0,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440659 : Forces 13 101 16 [1,9,4,15,7,5,11,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step450151 : Forces 13 101 18 [1,9,4,0,7,5,11,15,3,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450152 : Forces 13 101 18 [1,9,4,17,7,5,11,15,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step450153 : Forces 13 101 18 [1,9,4,0,7,5,11,15,3,17,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step447948 : Forces 13 101 17 [1,9,4,0,7,5,11,15,3,0,6,2] [] Required := by
  refine splitGap ?_ step450151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440660 : Forces 13 101 16 [1,9,4,0,7,5,11,15,3,0,6,2] [] Required := by
  refine advance 5 7 ?_ step447948
  decide +kernel

theorem step440661 : Forces 13 101 16 [1,9,4,0,7,5,11,0,3,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step423301 : Forces 13 101 15 [1,9,4,0,7,5,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step440658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440660⟩, True.intro⟩, step440661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386111 : Forces 13 101 14 [1,9,4,0,7,5,11,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423301
  decide +kernel

theorem step316520 : Forces 13 101 13 [1,9,4,0,7,5,11,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step386111
  decide +kernel

theorem step222962 : Forces 13 101 12 [1,9,4,0,7,5,11,0,3,0,6,2] [] Required := by
  refine advance 4 6 ?_ step316520
  decide +kernel

theorem step222963 : Forces 13 101 12 [1,9,4,0,7,5,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222964 : Forces 13 101 12 [1,9,4,0,7,5,0,0,3,11,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144532 : Forces 13 101 11 [1,9,4,0,7,5,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222961⟩, True.intro⟩, True.intro⟩, step222962⟩, step222963⟩, True.intro⟩, step222964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83546 : Forces 13 101 10 [1,9,4,0,7,5,0,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144532
  decide +kernel

theorem step83547 : Forces 13 101 10 [1,0,4,9,7,5,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step144533 : Forces 13 101 11 [1,0,4,0,7,5,9,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144534 : Forces 13 101 11 [1,10,4,0,7,5,9,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step144535 : Forces 13 101 11 [1,0,4,10,7,5,9,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step144536 : Forces 13 101 11 [1,0,4,0,7,5,9,10,3,0,6,2] [] Required := by
  refine priced 10001 [(46,p 0xc98a48c520628e314618a29320831a3082),(91,p 0x326292314814a39320831a3082),(46,p 0x326292314814a39120831a3082),(867,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step144537 : Forces 13 101 11 [1,0,4,0,7,5,9,0,3,10,6,2] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step83548 : Forces 13 101 10 [1,0,4,0,7,5,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144534⟩, True.intro⟩, step144535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144536⟩, True.intro⟩, step144537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83549 : Forces 13 101 10 [1,0,4,0,7,5,0,9,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step83550 : Forces 13 101 10 [1,0,4,0,7,5,0,0,3,9,6,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step40144 : Forces 13 101 9 [1,0,4,0,7,5,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83546⟩, True.intro⟩, step83547⟩, True.intro⟩, True.intro⟩, step83548⟩, step83549⟩, True.intro⟩, step83550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18099 : Forces 13 101 8 [1,0,4,0,7,5,0,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40144
  decide +kernel

theorem step83551 : Forces 13 101 10 [1,0,4,0,0,5,7,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step222965 : Forces 13 101 12 [1,9,4,0,0,5,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step222966 : Forces 13 101 12 [1,9,4,11,0,5,7,0,3,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c62903146),(834,p 0x193149264a0e21061e3148)] ?_
  decide +kernel

theorem step440662 : Forces 13 101 16 [1,9,4,0,11,5,7,0,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440663 : Forces 13 101 16 [1,9,4,15,11,5,7,0,3,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step450154 : Forces 13 101 18 [1,9,4,0,11,5,7,15,3,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450155 : Forces 13 101 18 [1,9,4,17,11,5,7,15,3,0,6,2] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step450156 : Forces 13 101 18 [1,9,4,0,11,5,7,15,3,17,6,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step447949 : Forces 13 101 17 [1,9,4,0,11,5,7,15,3,0,6,2] [] Required := by
  refine splitGap ?_ step450154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440664 : Forces 13 101 16 [1,9,4,0,11,5,7,15,3,0,6,2] [] Required := by
  refine advance 4 6 ?_ step447949
  decide +kernel

theorem step440665 : Forces 13 101 16 [1,9,4,0,11,5,7,0,3,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step423302 : Forces 13 101 15 [1,9,4,0,11,5,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step440662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440664⟩, True.intro⟩, step440665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386112 : Forces 13 101 14 [1,9,4,0,11,5,7,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423302
  decide +kernel

theorem step316521 : Forces 13 101 13 [1,9,4,0,11,5,7,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step386112
  decide +kernel

theorem step222967 : Forces 13 101 12 [1,9,4,0,11,5,7,0,3,0,6,2] [] Required := by
  refine advance 5 7 ?_ step316521
  decide +kernel

theorem step222968 : Forces 13 101 12 [1,9,4,0,0,5,7,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222969 : Forces 13 101 12 [1,9,4,0,0,5,7,0,3,11,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144538 : Forces 13 101 11 [1,9,4,0,0,5,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222966⟩, step222967⟩, True.intro⟩, True.intro⟩, step222968⟩, True.intro⟩, step222969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83552 : Forces 13 101 10 [1,9,4,0,0,5,7,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144538
  decide +kernel

theorem step83553 : Forces 13 101 10 [1,0,4,9,0,5,7,0,3,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step144539 : Forces 13 101 11 [1,0,4,0,9,5,7,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144540 : Forces 13 101 11 [1,10,4,0,9,5,7,0,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step144541 : Forces 13 101 11 [1,0,4,10,9,5,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step144542 : Forces 13 101 11 [1,0,4,0,9,5,7,10,3,0,6,2] [] Required := by
  refine priced 10001 [(46,p 0xc98a48c520628e314618a29320831a3082),(91,p 0x326292314814a39320831a3082),(46,p 0x326292314814a39120831a3082),(867,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step144543 : Forces 13 101 11 [1,0,4,0,9,5,7,0,3,10,6,2] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step83554 : Forces 13 101 10 [1,0,4,0,9,5,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144540⟩, True.intro⟩, step144541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144542⟩, True.intro⟩, step144543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83555 : Forces 13 101 10 [1,0,4,0,0,5,7,9,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step83556 : Forces 13 101 10 [1,0,4,0,0,5,7,0,3,9,6,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step40145 : Forces 13 101 9 [1,0,4,0,0,5,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83552⟩, True.intro⟩, step83553⟩, step83554⟩, True.intro⟩, True.intro⟩, step83555⟩, True.intro⟩, step83556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18100 : Forces 13 101 8 [1,0,4,0,0,5,7,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40145
  decide +kernel

theorem step18101 : Forces 13 101 8 [1,0,4,0,0,5,0,7,3,0,6,2] [] Required := by
  refine priced 10000 [(69,p 0x32629231482649cc4cd1883162882),(1042,p 0x32629231482649cc44d1883122082),(139,p 0x2239cc34910830e1882),(35,p 0x39ce2c910830e1882),(590,p 0xe738b10840e1882),(35,p 0x10840e1882)] ?_
  decide +kernel

theorem step18102 : Forces 13 101 8 [1,0,4,0,0,5,0,0,3,7,6,2] [] Required := by
  refine priced 10001 [(463,p 0xca649cc3cd1883122082),(93,p 0xaa641cc3cd1883122082),(463,p 0xaa641cc3cd18830e1882),(92,p 0xa9e39cc3cd18830e1882),(1111,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step8340 : Forces 13 101 7 [1,0,4,0,0,5,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step18096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18097⟩, True.intro⟩, step18098⟩, step18099⟩, True.intro⟩, step18100⟩, step18101⟩, True.intro⟩, step18102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3194 : Forces 13 101 6 [1,0,4,0,0,5,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8334⟩, True.intro⟩, step8335⟩, step8336⟩, True.intro⟩, step8337⟩, step8338⟩, True.intro⟩, step8339⟩, step8340⟩, True.intro⟩
  decide +kernel

end Pure13L101
