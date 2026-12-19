import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7712 : Forces 13 101 7 [1,0,5,0,0,3,0,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f1483162882),(1,p 0x1964c5249a641cc3cd1083122082),(1,p 0x19314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step7713 : Forces 13 101 7 [1,6,5,0,0,3,0,0,4,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step7714 : Forces 13 101 7 [1,0,5,6,0,3,0,0,4,0,0,2] [] Required := by
  refine priced 10002 [(96,p 0xcb2629255324e61e394818a3162882),(1173,p 0xcb2629255324e61e314818a3122082),(116,p 0x659314926990730f18a4122082),(38,p 0x1954a5249a239cc14a5122082),(173,p 0x65529492639ce14a5122082),(39,p 0x316b2639ce14a5122082)] ?_
  decide +kernel

theorem step16716 : Forces 13 101 8 [1,0,5,0,6,3,0,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step16717 : Forces 13 101 8 [1,7,5,0,6,3,0,0,4,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478e41862083102),(1429,p 0x65529492239ce)] ?_
  decide +kernel

theorem step16718 : Forces 13 101 8 [1,0,5,7,6,3,0,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939841ca1ce4162882),(1,p 0x1964c5249a641cc1ce5122082),(1,p 0x3262944d11ce60e1882)] ?_
  decide +kernel

theorem step16719 : Forces 13 101 8 [1,0,5,0,6,3,7,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16720 : Forces 13 101 8 [1,0,5,0,6,3,0,7,4,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16721 : Forces 13 101 8 [1,0,5,0,6,3,0,0,4,7,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step16722 : Forces 13 101 8 [1,0,5,0,6,3,0,0,4,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7715 : Forces 13 101 7 [1,0,5,0,6,3,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step16716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16717⟩, True.intro⟩, step16718⟩, True.intro⟩, True.intro⟩, step16719⟩, step16720⟩, True.intro⟩, step16721⟩, step16722⟩, True.intro⟩
  decide +kernel

theorem step16723 : Forces 13 101 8 [1,0,5,0,0,3,6,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step16724 : Forces 13 101 8 [1,7,5,0,0,3,6,0,4,0,0,2] [] Required := by
  refine priced 16 [(2,p 0x6593149264a0e25061e68a41842082102),(1,p 0x32a94a49321071a2108),(1,p 0xcaa529221081a2108)] ?_
  decide +kernel

theorem step16725 : Forces 13 101 8 [1,0,5,7,0,3,6,0,4,0,0,2] [] Required := by
  refine priced 10002 [(502,p 0x65931492a4a0e25061e39481ca3122082),(114,p 0x32c98a493250712830f18a4122082),(937,p 0x32c98a493250710830f18a4122082),(114,p 0x3252944c941c420c18a5122082),(68,p 0x19294a26420e),(114,p 0x316b26420e),(46,p 0x62d6)] ?_
  decide +kernel

theorem step16726 : Forces 13 101 8 [1,0,5,0,7,3,6,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16727 : Forces 13 101 8 [1,0,5,0,0,3,6,7,4,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb262923cb1483122082),(1,p 0xcb252923cb14830e1882)] ?_
  decide +kernel

theorem step16728 : Forces 13 101 8 [1,0,5,0,0,3,6,0,4,7,0,2] [] Required := by
  refine priced 100 [(4,p 0x64c5a862d254a41c4a0c44d1883122082),(7,p 0x64c5a862d254941c4a0c3cd1883122082),(5,p 0x3262d4316926420e3c910830e1882),(2,p 0x18b58d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step16729 : Forces 13 101 8 [1,0,5,0,0,3,6,0,4,0,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step7716 : Forces 13 101 7 [1,0,5,0,0,3,6,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step16723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16724⟩, True.intro⟩, step16725⟩, step16726⟩, True.intro⟩, True.intro⟩, step16727⟩, True.intro⟩, step16728⟩, step16729⟩, True.intro⟩
  decide +kernel

theorem step7717 : Forces 13 101 7 [1,0,5,0,0,3,0,6,4,0,0,2] [] Required := by
  refine priced 10002 [(182,p 0xcb2629231482a49cc4cd18831a3082),(909,p 0xcb2629231482649cc44d1883122082),(364,p 0xc5ac78e730b10840e1882),(181,p 0xc5ac39ce10840e1882)] ?_
  decide +kernel

theorem step7718 : Forces 13 101 7 [1,0,5,0,0,3,0,0,4,6,0,2] [] Required := by
  refine priced 10001 [(137,p 0xc98b50c5a4cae51cc54f1c831a3082),(411,p 0xc98b50c5a4aaa49cc44d1883122082),(342,p 0xc98b50c5a4aa641cc3cd1883122082),(69,p 0xc98b50c5a4aa239cc3c910830e1882),(959,p 0x64c5a899e39cc34910830e1882)] ?_
  decide +kernel

theorem step16730 : Forces 13 101 8 [1,0,5,0,0,3,0,0,4,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step16731 : Forces 13 101 8 [1,7,5,0,0,3,0,0,4,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16732 : Forces 13 101 8 [1,0,5,7,0,3,0,0,4,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x32629255324e61e314818a3122082)] ?_
  decide +kernel

theorem step78573 : Forces 13 101 10 [1,0,5,0,7,3,0,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step78574 : Forces 13 101 10 [1,9,5,0,7,3,0,0,4,0,6,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step78575 : Forces 13 101 10 [1,0,5,9,7,3,0,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step78576 : Forces 13 101 10 [1,0,5,0,7,3,9,0,4,0,6,2] [] Required := by
  refine priced 10000 [(645,p 0x19314932520e290612828f1c831a3082),(323,p 0xc98a493250710830b10830e1882),(967,p 0x294a0a1082),(162,p 0xa1082)] ?_
  decide +kernel

theorem step78577 : Forces 13 101 10 [1,0,5,0,7,3,0,9,4,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e612728d1883162882),(555,p 0x19314918a41324e612728d1883122082),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step78578 : Forces 13 101 10 [1,0,5,0,7,3,0,0,4,9,6,2] [] Required := by
  refine priced 10001 [(1364,p 0x5d11ce60e728d14830e1882),(454,p 0x1344739839ca18840e1882),(455,p 0x9a239cc14840e1882),(454,p 0x89e39cc14840a1082)] ?_
  decide +kernel

theorem step37297 : Forces 13 101 9 [1,0,5,0,7,3,0,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step78573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78574⟩, True.intro⟩, step78575⟩, True.intro⟩, True.intro⟩, step78576⟩, step78577⟩, True.intro⟩, step78578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16733 : Forces 13 101 8 [1,0,5,0,7,3,0,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37297
  decide +kernel

theorem step78579 : Forces 13 101 10 [1,0,5,0,0,3,7,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step78580 : Forces 13 101 10 [1,9,5,0,0,3,7,0,4,0,6,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step78581 : Forces 13 101 10 [1,0,5,9,0,3,7,0,4,0,6,2] [] Required := by
  refine priced 10002 [(185,p 0x1931492a4a0e250622394818a3122082),(185,p 0x1931492a4a0e25061e314818a3122082),(186,p 0x1931492a4a0e25061e314814a3122082),(370,p 0x193149264a0e25061e314814a3122082),(370,p 0xc98a493250710830f18a4122082),(185,p 0xc96a493250710830f18a4122082),(186,p 0xc94a493250710830f18a4122082)] ?_
  decide +kernel

theorem step78582 : Forces 13 101 10 [1,0,5,0,9,3,7,0,4,0,6,2] [] Required := by
  refine priced 10002 [(952,p 0x1931492a4a0e250610828f1883122082),(477,p 0xc98a493250710830b10830e1882),(476,p 0x294a0a1082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step78583 : Forces 13 101 10 [1,0,5,0,0,3,7,9,4,0,6,2] [] Required := by
  refine priced 10000 [(294,p 0x19314918a40c51c628c4d120831e3882),(294,p 0x64c524529044d1083122082),(883,p 0x3252923c910830e1882)] ?_
  decide +kernel

theorem step78584 : Forces 13 101 10 [1,0,5,0,0,3,7,0,4,9,6,2] [] Required := by
  refine priced 10000 [(476,p 0x54941c4a0c44f1883122082),(238,p 0x54941c4a0c3cd1083122082),(476,p 0x4c941c420c3cd1083122082),(715,p 0x44841c420c3c910830e1882)] ?_
  decide +kernel

theorem step37298 : Forces 13 101 9 [1,0,5,0,0,3,7,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step78579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78580⟩, True.intro⟩, step78581⟩, step78582⟩, True.intro⟩, True.intro⟩, step78583⟩, True.intro⟩, step78584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16734 : Forces 13 101 8 [1,0,5,0,0,3,7,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37298
  decide +kernel

theorem step16735 : Forces 13 101 8 [1,0,5,0,0,3,0,7,4,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x32629231482649cc44d1883162882),(790,p 0x32629231482649cc44d1883122082),(526,p 0x294a2239cc34910830e1882),(526,p 0xa1082)] ?_
  decide +kernel

theorem step16736 : Forces 13 101 8 [1,0,5,0,0,3,0,0,4,7,6,2] [] Required := by
  refine priced 10001 [(463,p 0xca649cc3cd1883122082),(93,p 0xaa641cc3cd1883122082),(463,p 0xaa641cc3cd18830e1882),(92,p 0xa9e39cc3cd18830e1882),(1111,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step7719 : Forces 13 101 7 [1,0,5,0,0,3,0,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step16730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16731⟩, True.intro⟩, step16732⟩, step16733⟩, True.intro⟩, step16734⟩, step16735⟩, True.intro⟩, step16736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3027 : Forces 13 101 6 [1,0,5,0,0,3,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step7712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7713⟩, True.intro⟩, step7714⟩, step7715⟩, True.intro⟩, step7716⟩, step7717⟩, True.intro⟩, step7718⟩, step7719⟩, True.intro⟩
  decide +kernel

theorem step7720 : Forces 13 101 7 [1,0,0,5,0,3,0,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc4472905962882),(1,p 0x1964c5249a641cc3c62904922082),(1,p 0x64c5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step37299 : Forces 13 101 9 [1,6,0,5,0,3,0,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step37300 : Forces 13 101 9 [1,6,8,5,0,3,0,0,4,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step37301 : Forces 13 101 9 [1,6,0,5,8,3,0,0,4,0,0,2] [] Required := by
  refine priced 9999 [(417,p 0x659314932a94730939441c834618830c2),(416,p 0x659314932992730839439c834618830c2),(834,p 0x64a52839ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step37302 : Forces 13 101 9 [1,6,0,5,0,3,8,0,4,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step37303 : Forces 13 101 9 [1,6,0,5,0,3,0,8,4,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x659314918a41528e626414834618830c2),(143,p 0x659314918a41524e622394834618830c2),(71,p 0x659314918a41324e61e314834418820c2),(572,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step37304 : Forces 13 101 9 [1,6,0,5,0,3,0,0,4,8,0,2] [] Required := by
  refine priced 50 [(1,p 0x64c5a862d265528e626394834618830c2),(1,p 0x64c5a862d255324e61e394824418820c2),(3,p 0x64c5a862d255320e61e314824418820c2),(1,p 0x64c5a862d25511ce61e314824418820c2),(2,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step78585 : Forces 13 101 10 [1,6,0,5,0,3,0,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78586 : Forces 13 101 10 [1,6,9,5,0,3,0,0,4,0,8,2] [] Required := by
  refine priced 10001 [(93,p 0x19314932992730f1ca40c51862883142),(94,p 0x1931492a992730f1ca40c51862883142),(93,p 0x1931492a992730f18a40c51862883142),(1122,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step78587 : Forces 13 101 10 [1,6,0,5,9,3,0,0,4,0,8,2] [] Required := by
  refine priced 9997 [(548,p 0x19314932a94730939441c834618830c2),(34,p 0x19314932992730739439c834618830c2),(171,p 0x1931492a992730739439c834418820c2),(411,p 0xc98a4933c739839ca24318818c2)] ?_
  decide +kernel

theorem step78588 : Forces 13 101 10 [1,6,0,5,0,3,9,0,4,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1931492a4a0e25061e394834418820c2),(1,p 0x1931492a4a0e25061e394824418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step78589 : Forces 13 101 10 [1,6,0,5,0,3,0,9,4,0,8,2] [] Required := by
  refine priced 10002 [(171,p 0x19314918a41528e626414834618830c2),(85,p 0x19314918a41524e622394834618830c2),(342,p 0x19314918a41324e61e394834418820c2),(599,p 0x19314914a41324e61e31482c418820c2)] ?_
  decide +kernel

theorem step78590 : Forces 13 101 10 [1,6,0,5,0,3,0,0,4,9,8,2] [] Required := by
  refine priced 10002 [(625,p 0x65324e61e394834418820c2),(625,p 0x55320e61e394824418820c2),(313,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step37305 : Forces 13 101 9 [1,6,0,5,0,3,0,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step78585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78586⟩, True.intro⟩, step78587⟩, True.intro⟩, step78588⟩, step78589⟩, True.intro⟩, step78590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16737 : Forces 13 101 8 [1,6,0,5,0,3,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step37299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37300⟩, True.intro⟩, step37301⟩, True.intro⟩, step37302⟩, step37303⟩, True.intro⟩, step37304⟩, step37305⟩, True.intro⟩
  decide +kernel

theorem step7721 : Forces 13 101 7 [1,6,0,5,0,3,0,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16737
  decide +kernel

theorem step7722 : Forces 13 101 7 [1,0,6,5,0,3,0,0,4,0,0,2] [] Required := by
  refine priced 10002 [(96,p 0xcb2629255324e61e394818a3162882),(1173,p 0xcb2629255324e61e314818a3122082),(116,p 0x659314926990730f18a4122082),(38,p 0x1954a5249a239cc14a5122082),(173,p 0x65529492639ce14a5122082),(39,p 0x316b2639ce14a5122082)] ?_
  decide +kernel

theorem step7723 : Forces 13 101 7 [1,0,0,5,6,3,0,0,4,0,0,2] [] Required := by
  refine priced 10005 [(139,p 0xcb2629265528e612728939079e3882),(417,p 0xcb2629265524e612728939069a3082),(364,p 0xcb2629254f1ce60e72873906922082),(764,p 0x32a94a4911ce70a1082),(226,p 0x32529421080a1082)] ?_
  decide +kernel

theorem step7724 : Forces 13 101 7 [1,0,0,5,0,3,6,0,4,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step7725 : Forces 13 101 7 [1,0,0,5,0,3,0,6,4,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4c829069a3082),(571,p 0xcb2629231482649cc3c72906922082),(286,p 0xcb25a9229482649cc3462904922082),(857,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7726 : Forces 13 101 7 [1,0,0,5,0,3,0,0,4,6,0,2] [] Required := by
  refine priced 10003 [(147,p 0xc98b50c5a4ca649cc3c729069a3082),(453,p 0xc98b50c5a4ca649cc3c72905922082),(133,p 0xc98b50c5a4aa641cc3c72905922082),(534,p 0xc98b50c5a4aa641cc3c72904922082),(133,p 0xc98b50c5a4a9e39cc3c62904922082),(67,p 0xc98b50c5a4a9e39cc34629048a1082)] ?_
  decide +kernel

theorem step7727 : Forces 13 101 7 [1,0,0,5,0,3,0,0,4,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x64c524ca649cc3c72906922082),(1,p 0x64c524aa649cc3c72906922082),(2,p 0xa1082)] ?_
  decide +kernel

theorem step3028 : Forces 13 101 6 [1,0,0,5,0,3,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step7720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7721⟩, step7722⟩, True.intro⟩, step7723⟩, True.intro⟩, step7724⟩, step7725⟩, True.intro⟩, step7726⟩, step7727⟩, True.intro⟩
  decide +kernel

theorem step7728 : Forces 13 101 7 [1,0,0,0,5,3,0,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc20e51e5962882),(1,p 0x1964c5249a641cc1ce51a4922082),(1,p 0x3262944d11ce61638e1882)] ?_
  decide +kernel

theorem step7729 : Forces 13 101 7 [1,6,0,0,5,3,0,0,4,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0xcb2629265528e612728f34618830c2),(357,p 0xcb25a924cf1ce60e728b1c318818c2),(358,p 0xc94a50739c18c6),(1785,p 0x5ad6)] ?_
  decide +kernel

theorem step7730 : Forces 13 101 7 [1,0,6,0,5,3,0,0,4,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0xcb2629265524e612728f18831a3082),(715,p 0x32c94a4933c739839ca10840e1882)] ?_
  decide +kernel

theorem step7731 : Forces 13 101 7 [1,0,0,6,5,3,0,0,4,0,0,2] [] Required := by
  refine priced 10005 [(139,p 0xcb2629265528e612728939079e3882),(417,p 0xcb2629265524e612728939069a3082),(364,p 0xcb2629254f1ce60e72873906922082),(764,p 0x32a94a4911ce70a1082),(226,p 0x32529421080a1082)] ?_
  decide +kernel

theorem step7732 : Forces 13 101 7 [1,0,0,0,5,3,6,0,4,0,0,2] [] Required := by
  refine priced 10001 [(216,p 0xcb2629264c41c620c31052679e3882),(431,p 0xcb2629254941c4a0c25051e6962882),(456,p 0x32c98a49321071a38e1882),(360,p 0x64a52838e1882)] ?_
  decide +kernel

theorem step7733 : Forces 13 101 7 [1,0,0,0,5,3,0,6,4,0,0,2] [] Required := by
  refine priced 5000 [(357,p 0xcb2629231482a49cc24e51a69a3082),(143,p 0xcb2629231482a49cc24e51a58e1882)] ?_
  decide +kernel

theorem step7734 : Forces 13 101 7 [1,0,0,0,5,3,0,0,4,6,0,2] [] Required := by
  refine priced 9999 [(63,p 0xc98b50c5a4cb259cc28e51e69a3082),(536,p 0xc98b50c5a4caa49cc24e51e69a3082),(63,p 0xc98b50c5a4caa49cc24e51e6962882),(221,p 0xc98b50c5a49a239cc1ce51a38e1882),(284,p 0xc98b50c5a499e39cc1ce51a38e1882),(221,p 0x19316a2678e730739438e1882),(300,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7735 : Forces 13 101 7 [1,0,0,0,5,3,0,0,4,0,6,2] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step3029 : Forces 13 101 6 [1,0,0,0,5,3,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step7728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7729⟩, step7730⟩, step7731⟩, True.intro⟩, True.intro⟩, step7732⟩, step7733⟩, True.intro⟩, step7734⟩, step7735⟩, True.intro⟩
  decide +kernel

theorem step7736 : Forces 13 101 7 [1,0,0,0,0,3,5,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92838941889e5962882),(1,p 0x1964c524992838841879a4922082),(1,p 0x3262944c841c69638e1882)] ?_
  decide +kernel

theorem step78591 : Forces 13 101 10 [1,6,0,0,0,3,5,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step78592 : Forces 13 101 10 [1,6,9,0,0,3,5,0,4,0,0,2] [] Required := by
  refine priced 9998 [(89,p 0x659314932620e31062a88e41872083902),(179,p 0x65931492a4a0e25062278c41842082102),(1071,p 0x6593149264a0e25061e68841842082102),(447,p 0xcaa529221081e2108)] ?_
  decide +kernel

theorem step78593 : Forces 13 101 10 [1,6,0,9,0,3,5,0,4,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x65931492a4a0e25061e394834418820c2),(1,p 0x65931492a4a0e25061e394824418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step78594 : Forces 13 101 10 [1,6,0,0,9,3,5,0,4,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x65931492a4a0e250610828f2c418820c2),(1,p 0x64a52818c6)] ?_
  decide +kernel

theorem step78595 : Forces 13 101 10 [1,6,0,0,0,3,5,9,4,0,0,2] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step78596 : Forces 13 101 10 [1,6,0,0,0,3,5,0,4,9,0,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a862d254941c4a0c3cf24418820c2),(714,p 0x18b58629418c6)] ?_
  decide +kernel

theorem step138903 : Forces 13 101 11 [1,6,0,0,0,3,5,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step138904 : Forces 13 101 11 [1,6,10,0,0,3,5,0,4,0,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e68841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step138905 : Forces 13 101 11 [1,6,0,10,0,3,5,0,4,0,9,2] [] Required := by
  refine priced 9999 [(313,p 0x1931492a4a0e250622394834418820c2),(312,p 0x1931492a4a0e250622394824418820c2),(313,p 0x193149264a0e25061e394824418820c2),(624,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step138906 : Forces 13 101 11 [1,6,0,0,10,3,5,0,4,0,9,2] [] Required := by
  refine priced 10010 [(313,p 0x19314932620e31061482933c718838c2),(625,p 0xc98a493250712830f24418820c2),(1249,p 0xa52818c6)] ?_
  decide +kernel

theorem step138907 : Forces 13 101 11 [1,6,0,0,0,3,5,10,4,0,9,2] [] Required := by
  refine priced 9997 [(217,p 0x19314918a40c51c628c4d13c618830c2),(870,p 0x64c524529044d24418820c2),(652,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step138908 : Forces 13 101 11 [1,6,0,0,0,3,5,0,4,10,9,2] [] Required := by
  refine priced 10 [(1,p 0x54941c4a0c3cf24418820c2),(1,p 0x26420e3cb24318818c2)] ?_
  decide +kernel

theorem step78597 : Forces 13 101 10 [1,6,0,0,0,3,5,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step138903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138904⟩, step138905⟩, step138906⟩, True.intro⟩, True.intro⟩, step138907⟩, True.intro⟩, step138908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37306 : Forces 13 101 9 [1,6,0,0,0,3,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step78591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78592⟩, step78593⟩, step78594⟩, True.intro⟩, True.intro⟩, step78595⟩, True.intro⟩, step78596⟩, step78597⟩, True.intro⟩
  decide +kernel

theorem step16738 : Forces 13 101 8 [1,6,0,0,0,3,5,0,4,0,0,2] [] Required := by
  refine advance 5 7 ?_ step37306
  decide +kernel

theorem step7737 : Forces 13 101 7 [1,6,0,0,0,3,5,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16738
  decide +kernel

theorem step7738 : Forces 13 101 7 [1,0,6,0,0,3,5,0,4,0,0,2] [] Required := by
  refine priced 10002 [(435,p 0xcb2629254941c4a0c44f1883122082),(869,p 0xcb262924c941c4a0c3cd1083122082),(218,p 0xcb262924c941c420c3cb10830e1882),(217,p 0x655294910840f10840e1882),(218,p 0x62d614a50a1082)] ?_
  decide +kernel

theorem step7739 : Forces 13 101 7 [1,0,0,6,0,3,5,0,4,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step7740 : Forces 13 101 7 [1,0,0,0,6,3,5,0,4,0,0,2] [] Required := by
  refine priced 10001 [(216,p 0xcb2629264c41c620c31052679e3882),(431,p 0xcb2629254941c4a0c25051e6962882),(456,p 0x32c98a49321071a38e1882),(360,p 0x64a52838e1882)] ?_
  decide +kernel

theorem step7741 : Forces 13 101 7 [1,0,0,0,0,3,5,6,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a48c52089e5962882),(1,p 0x1964c52479a4922082),(1,p 0x64c52869638e1882)] ?_
  decide +kernel

theorem step7742 : Forces 13 101 7 [1,0,0,0,0,3,5,0,4,6,0,2] [] Required := by
  refine priced 10001 [(191,p 0xc98b50c5a4c98838c418aa279e3882),(319,p 0xc98b50c5a4a94838941879e4922082),(700,p 0xc98b50c5a4992838841879a4922082),(319,p 0x19316a16b48842079238e1882),(159,p 0xa1082)] ?_
  decide +kernel

theorem step7743 : Forces 13 101 7 [1,0,0,0,0,3,5,0,4,0,6,2] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step3030 : Forces 13 101 6 [1,0,0,0,0,3,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step7736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7737⟩, step7738⟩, step7739⟩, step7740⟩, True.intro⟩, True.intro⟩, step7741⟩, True.intro⟩, step7742⟩, step7743⟩, True.intro⟩
  decide +kernel

theorem step3031 : Forces 13 101 6 [1,0,0,0,0,3,0,5,4,0,0,2] [] Required := by
  refine priced 10002 [(128,p 0x1964c524629054939899a69a3082),(769,p 0x1964c52462904c939899a6922082),(129,p 0x1964c52462904c939889a5922082),(128,p 0x1964a52452904c939869a4922082),(641,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step3032 : Forces 13 101 6 [1,0,0,0,0,3,0,0,4,5,0,2] [] Required := by
  refine priced 10001 [(263,p 0x19316a18b49954a39899e69a3082),(461,p 0x19316a18b49554939879a4922082),(460,p 0x19316a18b49544739879a4922082),(132,p 0x19316a18b49544739879a48e1882),(131,p 0x19316a18b4933c739879a38e1882),(132,p 0x19316a18b4933c739879238e1882)] ?_
  decide +kernel

end Pure13L101
