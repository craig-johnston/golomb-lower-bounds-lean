import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7044 : Forces 13 101 7 [1,0,3,0,0,5,0,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f1483162882),(1,p 0x1964c5249a641cc3cd1083122082),(1,p 0x19314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step7045 : Forces 13 101 7 [1,6,3,0,0,5,0,0,4,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step7046 : Forces 13 101 7 [1,0,3,6,0,5,0,0,4,0,0,2] [] Required := by
  refine priced 10002 [(96,p 0xcb2629255324e61e394818a3162882),(1173,p 0xcb2629255324e61e314818a3122082),(116,p 0x659314926990730f18a4122082),(38,p 0x1954a5249a239cc14a5122082),(173,p 0x65529492639ce14a5122082),(39,p 0x316b2639ce14a5122082)] ?_
  decide +kernel

theorem step15279 : Forces 13 101 8 [1,0,3,0,6,5,0,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step15280 : Forces 13 101 8 [1,7,3,0,6,5,0,0,4,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step15281 : Forces 13 101 8 [1,0,3,7,6,5,0,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939841ca1ce4162882),(1,p 0x1964c5249a641cc1ce5122082),(1,p 0x3262944d11ce60e1882)] ?_
  decide +kernel

theorem step15282 : Forces 13 101 8 [1,0,3,0,6,5,7,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15283 : Forces 13 101 8 [1,0,3,0,6,5,0,7,4,0,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step15284 : Forces 13 101 8 [1,0,3,0,6,5,0,0,4,7,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step34300 : Forces 13 101 9 [1,0,3,0,6,5,0,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step34301 : Forces 13 101 9 [1,8,3,0,6,5,0,0,4,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34302 : Forces 13 101 9 [1,0,3,8,6,5,0,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step34303 : Forces 13 101 9 [1,0,3,0,6,5,8,0,4,0,7,2] [] Required := by
  refine priced 10000 [(109,p 0x19314932620e290612828f1c831a3082),(543,p 0x19314932520e290612828f1c831a3082),(435,p 0x64b524990838910830e1882),(435,p 0x294a0e1882)] ?_
  decide +kernel

theorem step34304 : Forces 13 101 9 [1,0,3,0,6,5,0,8,4,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41524e610728d1883162882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step34305 : Forces 13 101 9 [1,0,3,0,6,5,0,0,4,8,7,2] [] Required := by
  refine priced 9998 [(357,p 0x65324e60e728d1883122082),(714,p 0x55320e60e728d18830e1882),(1250,p 0x2678e730910830e1882)] ?_
  decide +kernel

theorem step15285 : Forces 13 101 8 [1,0,3,0,6,5,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step34300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34301⟩, True.intro⟩, step34302⟩, True.intro⟩, True.intro⟩, step34303⟩, step34304⟩, True.intro⟩, step34305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7047 : Forces 13 101 7 [1,0,3,0,6,5,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step15279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15280⟩, True.intro⟩, step15281⟩, True.intro⟩, True.intro⟩, step15282⟩, step15283⟩, True.intro⟩, step15284⟩, step15285⟩, True.intro⟩
  decide +kernel

theorem step15286 : Forces 13 101 8 [1,0,3,0,0,5,6,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step15287 : Forces 13 101 8 [1,7,3,0,0,5,6,0,4,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step15288 : Forces 13 101 8 [1,0,3,7,0,5,6,0,4,0,0,2] [] Required := by
  refine priced 10002 [(502,p 0x65931492a4a0e25061e39481ca3122082),(114,p 0x32c98a493250712830f18a4122082),(937,p 0x32c98a493250710830f18a4122082),(114,p 0x3252944c941c420c18a5122082),(68,p 0x19294a26420e),(114,p 0x316b26420e),(46,p 0x62d6)] ?_
  decide +kernel

theorem step15289 : Forces 13 101 8 [1,0,3,0,7,5,6,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15290 : Forces 13 101 8 [1,0,3,0,0,5,6,7,4,0,0,2] [] Required := by
  refine collision 5 7 7 9 11 ?_
  decide +kernel

theorem step15291 : Forces 13 101 8 [1,0,3,0,0,5,6,0,4,7,0,2] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step34306 : Forces 13 101 9 [1,0,3,0,0,5,6,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step34307 : Forces 13 101 9 [1,8,3,0,0,5,6,0,4,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34308 : Forces 13 101 9 [1,0,3,8,0,5,6,0,4,0,7,2] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step132836 : Forces 13 101 11 [1,0,3,0,8,5,6,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132837 : Forces 13 101 11 [1,10,3,0,8,5,6,0,4,0,7,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step132838 : Forces 13 101 11 [1,0,3,10,8,5,6,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step132839 : Forces 13 101 11 [1,0,3,0,8,5,6,10,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step132840 : Forces 13 101 11 [1,0,3,0,8,5,6,0,4,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step73410 : Forces 13 101 10 [1,0,3,0,8,5,6,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step132836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132837⟩, True.intro⟩, step132838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132839⟩, True.intro⟩, step132840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34309 : Forces 13 101 9 [1,0,3,0,8,5,6,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step73410
  decide +kernel

theorem step34310 : Forces 13 101 9 [1,0,3,0,0,5,6,8,4,0,7,2] [] Required := by
  refine priced 10002 [(658,p 0xc98a48c520628e4cf1883162882),(263,p 0x64c5245a903cb1483122082),(395,p 0x2c910830e1882),(395,p 0xb10840e1882)] ?_
  decide +kernel

theorem step34311 : Forces 13 101 9 [1,0,3,0,0,5,6,0,4,8,7,2] [] Required := by
  refine priced 10000 [(417,p 0x64a41c4a0c44f1c83122082),(416,p 0x54941c420c3cd1883122082),(417,p 0x44841c420c3c910830e1882),(833,p 0x22420e34910830e1882)] ?_
  decide +kernel

theorem step15292 : Forces 13 101 8 [1,0,3,0,0,5,6,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step34306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34307⟩, True.intro⟩, step34308⟩, step34309⟩, True.intro⟩, True.intro⟩, step34310⟩, True.intro⟩, step34311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7048 : Forces 13 101 7 [1,0,3,0,0,5,6,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step15286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15287⟩, True.intro⟩, step15288⟩, step15289⟩, True.intro⟩, True.intro⟩, step15290⟩, True.intro⟩, step15291⟩, step15292⟩, True.intro⟩
  decide +kernel

theorem step7049 : Forces 13 101 7 [1,0,3,0,0,5,0,6,4,0,0,2] [] Required := by
  refine priced 10004 [(132,p 0xcb2629231482a51cc4cd18831a3082),(921,p 0xcb2629231482649cc44d1883122082),(131,p 0x19294a2649cc34910830e1882),(132,p 0x19294a2239cc2c910830e1882),(526,p 0x18b58b10840e1882)] ?_
  decide +kernel

theorem step7050 : Forces 13 101 7 [1,0,3,0,0,5,0,0,4,6,0,2] [] Required := by
  refine priced 10001 [(137,p 0xc98b50c5a4cae51cc54f1c831a3082),(411,p 0xc98b50c5a4aaa49cc44d1883122082),(342,p 0xc98b50c5a4aa641cc3cd1883122082),(69,p 0xc98b50c5a4aa239cc3c910830e1882),(959,p 0x64c5a899e39cc34910830e1882)] ?_
  decide +kernel

theorem step15293 : Forces 13 101 8 [1,0,3,0,0,5,0,0,4,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step15294 : Forces 13 101 8 [1,7,3,0,0,5,0,0,4,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15295 : Forces 13 101 8 [1,0,3,7,0,5,0,0,4,0,6,2] [] Required := by
  refine priced 10002 [(231,p 0x32629265324e61e394818a3162882),(77,p 0x32629265324e61e314818a3162882),(230,p 0x3262925d324e61e314818a3162882),(308,p 0x32629255324e61e314814a3122082),(231,p 0x3262924d324e61e314814a3122082),(308,p 0x3262924d320e61a314814a3122082),(153,p 0x2639ce14a50e1882)] ?_
  decide +kernel

theorem step73411 : Forces 13 101 10 [1,0,3,0,7,5,0,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step73412 : Forces 13 101 10 [1,9,3,0,7,5,0,0,4,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step73413 : Forces 13 101 10 [1,0,3,9,7,5,0,0,4,0,6,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step132841 : Forces 13 101 11 [1,0,3,0,7,5,9,0,4,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132842 : Forces 13 101 11 [1,10,3,0,7,5,9,0,4,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step132843 : Forces 13 101 11 [1,0,3,10,7,5,9,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132844 : Forces 13 101 11 [1,0,3,0,7,5,9,10,4,0,6,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step132845 : Forces 13 101 11 [1,0,3,0,7,5,9,0,4,10,6,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step73414 : Forces 13 101 10 [1,0,3,0,7,5,9,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step132841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132842⟩, True.intro⟩, step132843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132844⟩, True.intro⟩, step132845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73415 : Forces 13 101 10 [1,0,3,0,7,5,0,9,4,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e610728d1883122082),(179,p 0x14a50f1ce60e1882),(179,p 0x52941ce70e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73416 : Forces 13 101 10 [1,0,3,0,7,5,0,0,4,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step34312 : Forces 13 101 9 [1,0,3,0,7,5,0,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step73411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73412⟩, True.intro⟩, step73413⟩, True.intro⟩, True.intro⟩, step73414⟩, step73415⟩, True.intro⟩, step73416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15296 : Forces 13 101 8 [1,0,3,0,7,5,0,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34312
  decide +kernel

theorem step73417 : Forces 13 101 10 [1,0,3,0,0,5,7,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step73418 : Forces 13 101 10 [1,9,3,0,0,5,7,0,4,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step73419 : Forces 13 101 10 [1,0,3,9,0,5,7,0,4,0,6,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step132846 : Forces 13 101 11 [1,0,3,0,9,5,7,0,4,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132847 : Forces 13 101 11 [1,10,3,0,9,5,7,0,4,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step132848 : Forces 13 101 11 [1,0,3,10,9,5,7,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132849 : Forces 13 101 11 [1,0,3,0,9,5,7,10,4,0,6,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step132850 : Forces 13 101 11 [1,0,3,0,9,5,7,0,4,10,6,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step73420 : Forces 13 101 10 [1,0,3,0,9,5,7,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step132846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132847⟩, True.intro⟩, step132848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132849⟩, True.intro⟩, step132850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73421 : Forces 13 101 10 [1,0,3,0,0,5,7,9,4,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x64c524529044d1883122082),(476,p 0x3262923cd1083122082),(477,p 0x3252923c910830e1882),(238,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step73422 : Forces 13 101 10 [1,0,3,0,0,5,7,0,4,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step34313 : Forces 13 101 9 [1,0,3,0,0,5,7,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step73417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73418⟩, True.intro⟩, step73419⟩, step73420⟩, True.intro⟩, True.intro⟩, step73421⟩, True.intro⟩, step73422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15297 : Forces 13 101 8 [1,0,3,0,0,5,7,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34313
  decide +kernel

theorem step15298 : Forces 13 101 8 [1,0,3,0,0,5,0,7,4,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x32629231482649cc44d1883162882),(790,p 0x32629231482649cc44d1883122082),(526,p 0x294a2239cc34910830e1882),(526,p 0xa1082)] ?_
  decide +kernel

theorem step15299 : Forces 13 101 8 [1,0,3,0,0,5,0,0,4,7,6,2] [] Required := by
  refine priced 9999 [(417,p 0xca641cc44d1883122082),(416,p 0xba641cc3cd1883122082),(417,p 0x9a241cc3cb14830e1882),(833,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step7051 : Forces 13 101 7 [1,0,3,0,0,5,0,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step15293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15294⟩, True.intro⟩, step15295⟩, step15296⟩, True.intro⟩, step15297⟩, step15298⟩, True.intro⟩, step15299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2837 : Forces 13 101 6 [1,0,3,0,0,5,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step7044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7045⟩, True.intro⟩, step7046⟩, step7047⟩, True.intro⟩, step7048⟩, step7049⟩, True.intro⟩, step7050⟩, step7051⟩, True.intro⟩
  decide +kernel

end Pure13L101
