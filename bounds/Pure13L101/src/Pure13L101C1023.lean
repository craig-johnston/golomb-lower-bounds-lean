import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6865 : Forces 13 101 7 [1,0,3,0,4,0,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f1483162882),(1,p 0x1965925282688e628d1083122082),(1,p 0x6594c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step6866 : Forces 13 101 7 [1,6,3,0,4,0,0,5,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0xcb2c98941544831468c41852082902),(527,p 0xcb2b94941344831468a41852082902),(526,p 0x195494a489a318a),(1053,p 0x65525291e318c)] ?_
  decide +kernel

theorem step6867 : Forces 13 101 7 [1,0,3,6,4,0,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a09a6418a1cc4162882),(1,p 0x6596494a09a2398a18c4122082),(1,p 0x32ca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step14825 : Forces 13 101 8 [1,0,3,0,4,6,0,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step14826 : Forces 13 101 8 [1,7,3,0,4,6,0,5,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step14827 : Forces 13 101 8 [1,0,3,7,4,6,0,5,0,0,0,2] [] Required := by
  refine collision 2 4 4 6 10 ?_
  decide +kernel

theorem step14828 : Forces 13 101 8 [1,0,3,0,4,6,7,5,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step14829 : Forces 13 101 8 [1,0,3,0,4,6,0,5,7,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step33728 : Forces 13 101 9 [1,0,3,0,4,6,0,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step33729 : Forces 13 101 9 [1,8,3,0,4,6,0,5,0,7,0,2] [] Required := by
  refine priced 9998 [(526,p 0x3262d464c4a0a92730939478c41862083102),(263,p 0x3262d454a4a0990730839468a41852082902),(790,p 0x316b12948739c2108),(1579,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step33730 : Forces 13 101 9 [1,0,3,8,4,6,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step33731 : Forces 13 101 9 [1,0,3,0,4,6,8,5,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33732 : Forces 13 101 9 [1,0,3,0,4,6,0,5,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step33733 : Forces 13 101 9 [1,0,3,0,4,6,0,5,0,7,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step14830 : Forces 13 101 8 [1,0,3,0,4,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step33728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33729⟩, True.intro⟩, step33730⟩, True.intro⟩, True.intro⟩, step33731⟩, True.intro⟩, step33732⟩, True.intro⟩, step33733⟩, True.intro⟩
  decide +kernel

theorem step33734 : Forces 13 101 9 [1,0,3,0,4,6,0,5,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step33735 : Forces 13 101 9 [1,8,3,0,4,6,0,5,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33736 : Forces 13 101 9 [1,0,3,8,4,6,0,5,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step33737 : Forces 13 101 9 [1,0,3,0,4,6,8,5,0,0,7,2] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e312612929120831a3082),(1000,p 0x653252812938b10830e1882),(334,p 0x32992940b10830e1882),(333,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step33738 : Forces 13 101 9 [1,0,3,0,4,6,0,5,8,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a41724e612728d1883162882),(1,p 0x19314918a41324e610728d1883162882),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step208865 : Forces 13 101 12 [1,0,3,0,4,6,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step208866 : Forces 13 101 12 [1,11,3,0,4,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step208867 : Forces 13 101 12 [1,0,3,11,4,6,0,5,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step208868 : Forces 13 101 12 [1,0,3,0,4,6,11,5,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step208869 : Forces 13 101 12 [1,0,3,0,4,6,0,5,11,8,7,2] [] Required := by
  refine priced 10002 [(411,p 0x1524e610728d1883162882),(222,p 0x1324e610728d1883162882),(126,p 0x1320e610728d1483162882),(159,p 0x1320e610728b1483162882),(601,p 0x890730910830e1882),(32,p 0x10738910830e1882),(31,p 0x20e70e1882)] ?_
  decide +kernel

theorem step132357 : Forces 13 101 11 [1,0,3,0,4,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step208865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208866⟩, True.intro⟩, step208867⟩, True.intro⟩, True.intro⟩, step208868⟩, True.intro⟩, step208869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72743 : Forces 13 101 10 [1,0,3,0,4,6,0,5,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step132357
  decide +kernel

theorem step33739 : Forces 13 101 9 [1,0,3,0,4,6,0,5,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step72743
  decide +kernel

theorem step14831 : Forces 13 101 8 [1,0,3,0,4,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step33734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33735⟩, True.intro⟩, step33736⟩, True.intro⟩, True.intro⟩, step33737⟩, True.intro⟩, step33738⟩, step33739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6868 : Forces 13 101 7 [1,0,3,0,4,6,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step14825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14826⟩, True.intro⟩, step14827⟩, True.intro⟩, True.intro⟩, step14828⟩, True.intro⟩, step14829⟩, step14830⟩, step14831⟩, True.intro⟩
  decide +kernel

theorem step14832 : Forces 13 101 8 [1,0,3,0,4,0,6,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step14833 : Forces 13 101 8 [1,7,3,0,4,0,6,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step14834 : Forces 13 101 8 [1,0,3,7,4,0,6,5,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step14835 : Forces 13 101 8 [1,0,3,0,4,7,6,5,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step14836 : Forces 13 101 8 [1,0,3,0,4,0,6,5,7,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step33740 : Forces 13 101 9 [1,0,3,0,4,0,6,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step33741 : Forces 13 101 9 [1,8,3,0,4,0,6,5,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step33742 : Forces 13 101 9 [1,0,3,8,4,0,6,5,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step33743 : Forces 13 101 9 [1,0,3,0,4,8,6,5,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33744 : Forces 13 101 9 [1,0,3,0,4,0,6,5,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step72744 : Forces 13 101 10 [1,0,3,0,4,0,6,5,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step72745 : Forces 13 101 10 [1,9,3,0,4,0,6,5,0,7,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step72746 : Forces 13 101 10 [1,0,3,9,4,0,6,5,0,7,8,2] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e549314418820c31a3082),(104,p 0x64c4a05a4e54931439881cc31a3082),(48,p 0x64c4a05a4e54831439881cc31a3082),(19,p 0x64c4a05a4e44831439881cc3162882),(200,p 0x64c4a05a4e448314318818c3162882),(200,p 0x64c4a0524e448314318818c3162882),(19,p 0x64b4a0524e448314318818c3162882),(19,p 0x192d2822398a18c4162882),(57,p 0xc9694111cc5122082),(38,p 0xc9494111cc5122082),(19,p 0xa94941118c5122082),(915,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step72747 : Forces 13 101 10 [1,0,3,0,4,9,6,5,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72748 : Forces 13 101 10 [1,0,3,0,4,0,6,5,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step33745 : Forces 13 101 9 [1,0,3,0,4,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step72744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72745⟩, True.intro⟩, step72746⟩, True.intro⟩, step72747⟩, True.intro⟩, True.intro⟩, step72748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14837 : Forces 13 101 8 [1,0,3,0,4,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step33740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33741⟩, True.intro⟩, step33742⟩, True.intro⟩, step33743⟩, True.intro⟩, True.intro⟩, step33744⟩, True.intro⟩, step33745⟩, True.intro⟩
  decide +kernel

theorem step33746 : Forces 13 101 9 [1,0,3,0,4,0,6,5,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step33747 : Forces 13 101 9 [1,8,3,0,4,0,6,5,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33748 : Forces 13 101 9 [1,0,3,8,4,0,6,5,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step33749 : Forces 13 101 9 [1,0,3,0,4,8,6,5,0,0,7,2] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e312612929120831a3082),(1000,p 0x653252812938b10830e1882),(334,p 0x32992940b10830e1882),(333,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step33750 : Forces 13 101 9 [1,0,3,0,4,0,6,5,8,0,7,2] [] Required := by
  refine priced 10002 [(658,p 0x19314918a40c51c992628f1883162882),(263,p 0xc98a48b52098e628b1483122082),(395,p 0xe630910830e1882),(395,p 0x318c10840e1882)] ?_
  decide +kernel

theorem step132358 : Forces 13 101 11 [1,0,3,0,4,0,6,5,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132359 : Forces 13 101 11 [1,10,3,0,4,0,6,5,0,8,7,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step132360 : Forces 13 101 11 [1,0,3,10,4,0,6,5,0,8,7,2] [] Required := by
  refine collision 2 5 9 12 17 ?_
  decide +kernel

theorem step132361 : Forces 13 101 11 [1,0,3,0,4,10,6,5,0,8,7,2] [] Required := by
  refine priced 10000 [(208,p 0x64c4a0624e312618929120831a3082),(268,p 0x64c4a0524e252612929120831a3082),(1191,p 0x264a5014840e1882),(238,p 0x25290a1082)] ?_
  decide +kernel

theorem step132362 : Forces 13 101 11 [1,0,3,0,4,0,6,5,10,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step72749 : Forces 13 101 10 [1,0,3,0,4,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step132358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132359⟩, True.intro⟩, step132360⟩, True.intro⟩, step132361⟩, True.intro⟩, True.intro⟩, step132362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33751 : Forces 13 101 9 [1,0,3,0,4,0,6,5,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step72749
  decide +kernel

theorem step14838 : Forces 13 101 8 [1,0,3,0,4,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step33746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33747⟩, True.intro⟩, step33748⟩, True.intro⟩, step33749⟩, True.intro⟩, True.intro⟩, step33750⟩, step33751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6869 : Forces 13 101 7 [1,0,3,0,4,0,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step14832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14833⟩, True.intro⟩, step14834⟩, True.intro⟩, step14835⟩, True.intro⟩, True.intro⟩, step14836⟩, step14837⟩, step14838⟩, True.intro⟩
  decide +kernel

theorem step6870 : Forces 13 101 7 [1,0,3,0,4,0,0,5,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb2629231482a992628d1883162882)] ?_
  decide +kernel

theorem step14839 : Forces 13 101 8 [1,0,3,0,4,0,0,5,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step72750 : Forces 13 101 10 [1,7,3,0,4,0,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step72751 : Forces 13 101 10 [1,7,3,9,4,0,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step72752 : Forces 13 101 10 [1,7,3,0,4,9,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(333,p 0x3262d464c4a0a92730939468c41852082902),(667,p 0x3262d464b4a0a90730839468c41852082902),(1333,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step72753 : Forces 13 101 10 [1,7,3,0,4,0,9,5,0,6,0,2] [] Required := by
  refine priced 9998 [(357,p 0x3262d464c4a0524e4c831468c41852082902),(714,p 0x3262d464a4a0524e44831468a41852082902),(358,p 0x62d625291a318a),(1071,p 0xc5ac318c)] ?_
  decide +kernel

theorem step72754 : Forces 13 101 10 [1,7,3,0,4,0,0,5,9,6,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step72755 : Forces 13 101 10 [1,7,3,0,4,0,0,5,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33752 : Forces 13 101 9 [1,7,3,0,4,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step72750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72751⟩, True.intro⟩, step72752⟩, step72753⟩, True.intro⟩, step72754⟩, True.intro⟩, step72755⟩, True.intro⟩
  decide +kernel

theorem step14840 : Forces 13 101 8 [1,7,3,0,4,0,0,5,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step33752
  decide +kernel

theorem step14841 : Forces 13 101 8 [1,0,3,7,4,0,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a09a6418a1cc4162882),(1,p 0x3262d46494a09a2398a18c4122082),(1,p 0x19316a264a5044f18c50e1882)] ?_
  decide +kernel

theorem step33753 : Forces 13 101 9 [1,0,3,0,4,7,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step33754 : Forces 13 101 9 [1,8,3,0,4,7,0,5,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step33755 : Forces 13 101 9 [1,0,3,8,4,7,0,5,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step33756 : Forces 13 101 9 [1,0,3,0,4,7,8,5,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33757 : Forces 13 101 9 [1,0,3,0,4,7,0,5,8,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step72756 : Forces 13 101 10 [1,0,3,0,4,7,0,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step72757 : Forces 13 101 10 [1,9,3,0,4,7,0,5,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step72758 : Forces 13 101 10 [1,0,3,9,4,7,0,5,0,6,8,2] [] Required := by
  refine collision 2 5 9 12 16 ?_
  decide +kernel

theorem step72759 : Forces 13 101 10 [1,0,3,0,4,7,9,5,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step72760 : Forces 13 101 10 [1,0,3,0,4,7,0,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step33758 : Forces 13 101 9 [1,0,3,0,4,7,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step72756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72757⟩, True.intro⟩, step72758⟩, True.intro⟩, True.intro⟩, step72759⟩, True.intro⟩, step72760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14842 : Forces 13 101 8 [1,0,3,0,4,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step33753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33754⟩, True.intro⟩, step33755⟩, True.intro⟩, True.intro⟩, step33756⟩, True.intro⟩, step33757⟩, True.intro⟩, step33758⟩, True.intro⟩
  decide +kernel

theorem step33759 : Forces 13 101 9 [1,0,3,0,4,0,7,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step33760 : Forces 13 101 9 [1,8,3,0,4,0,7,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step33761 : Forces 13 101 9 [1,0,3,8,4,0,7,5,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step33762 : Forces 13 101 9 [1,0,3,0,4,8,7,5,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step33763 : Forces 13 101 9 [1,0,3,0,4,0,7,5,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step72761 : Forces 13 101 10 [1,0,3,0,4,0,7,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step72762 : Forces 13 101 10 [1,9,3,0,4,0,7,5,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step72763 : Forces 13 101 10 [1,0,3,9,4,0,7,5,0,6,8,2] [] Required := by
  refine collision 2 5 9 12 16 ?_
  decide +kernel

theorem step72764 : Forces 13 101 10 [1,0,3,0,4,9,7,5,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step72765 : Forces 13 101 10 [1,0,3,0,4,0,7,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step33764 : Forces 13 101 9 [1,0,3,0,4,0,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step72761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72762⟩, True.intro⟩, step72763⟩, True.intro⟩, step72764⟩, True.intro⟩, True.intro⟩, step72765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14843 : Forces 13 101 8 [1,0,3,0,4,0,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step33759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33760⟩, True.intro⟩, step33761⟩, True.intro⟩, step33762⟩, True.intro⟩, True.intro⟩, step33763⟩, True.intro⟩, step33764⟩, True.intro⟩
  decide +kernel

theorem step14844 : Forces 13 101 8 [1,0,3,0,4,0,0,5,7,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step33765 : Forces 13 101 9 [1,0,3,0,4,0,0,5,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step33766 : Forces 13 101 9 [1,8,3,0,4,0,0,5,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33767 : Forces 13 101 9 [1,0,3,8,4,0,0,5,0,6,7,2] [] Required := by
  refine collision 2 5 9 12 15 ?_
  decide +kernel

theorem step132363 : Forces 13 101 11 [1,0,3,0,4,8,0,5,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132364 : Forces 13 101 11 [1,10,3,0,4,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step132365 : Forces 13 101 11 [1,0,3,10,4,8,0,5,0,6,7,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step132366 : Forces 13 101 11 [1,0,3,0,4,8,10,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step132367 : Forces 13 101 11 [1,0,3,0,4,8,0,5,10,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step72766 : Forces 13 101 10 [1,0,3,0,4,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step132363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132364⟩, True.intro⟩, step132365⟩, True.intro⟩, True.intro⟩, step132366⟩, True.intro⟩, step132367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33768 : Forces 13 101 9 [1,0,3,0,4,8,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step72766
  decide +kernel

theorem step33769 : Forces 13 101 9 [1,0,3,0,4,0,8,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step33770 : Forces 13 101 9 [1,0,3,0,4,0,0,5,8,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step14845 : Forces 13 101 8 [1,0,3,0,4,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step33765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33766⟩, True.intro⟩, step33767⟩, True.intro⟩, step33768⟩, step33769⟩, True.intro⟩, step33770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6871 : Forces 13 101 7 [1,0,3,0,4,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step14839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14840⟩, True.intro⟩, step14841⟩, True.intro⟩, step14842⟩, step14843⟩, True.intro⟩, step14844⟩, True.intro⟩, step14845⟩, True.intro⟩
  decide +kernel

theorem step14846 : Forces 13 101 8 [1,0,3,0,4,0,0,5,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step14847 : Forces 13 101 8 [1,7,3,0,4,0,0,5,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step14848 : Forces 13 101 8 [1,0,3,7,4,0,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step72767 : Forces 13 101 10 [1,0,3,0,4,7,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step72768 : Forces 13 101 10 [1,9,3,0,4,7,0,5,0,0,6,2] [] Required := by
  refine priced 9997 [(312,p 0x1964c4a0990730839468c41862083102),(625,p 0x195ca4a0990730839468c41852082902),(3438,p 0x5494a439ce)] ?_
  decide +kernel

theorem step72769 : Forces 13 101 10 [1,0,3,9,4,7,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step72770 : Forces 13 101 10 [1,0,3,0,4,7,9,5,0,0,6,2] [] Required := by
  refine priced 10006 [(170,p 0x1964c4a0624e312618929120831a3082),(285,p 0x1964c4a0524e252612929120831a3082),(1363,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step72771 : Forces 13 101 10 [1,0,3,0,4,7,0,5,9,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x19314918a41524e612728d1883162882),(526,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(263,p 0x52941ce70e1882),(263,p 0xe1882)] ?_
  decide +kernel

theorem step132368 : Forces 13 101 11 [1,0,3,0,4,7,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132369 : Forces 13 101 11 [1,10,3,0,4,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step132370 : Forces 13 101 11 [1,0,3,10,4,7,0,5,0,9,6,2] [] Required := by
  refine collision 2 5 9 12 17 ?_
  decide +kernel

theorem step132371 : Forces 13 101 11 [1,0,3,0,4,7,10,5,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step132372 : Forces 13 101 11 [1,0,3,0,4,7,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step72772 : Forces 13 101 10 [1,0,3,0,4,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step132368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132369⟩, True.intro⟩, step132370⟩, True.intro⟩, True.intro⟩, step132371⟩, True.intro⟩, step132372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33771 : Forces 13 101 9 [1,0,3,0,4,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step72767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72768⟩, True.intro⟩, step72769⟩, True.intro⟩, True.intro⟩, step72770⟩, True.intro⟩, step72771⟩, step72772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14849 : Forces 13 101 8 [1,0,3,0,4,7,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33771
  decide +kernel

theorem step72773 : Forces 13 101 10 [1,0,3,0,4,0,7,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step72774 : Forces 13 101 10 [1,9,3,0,4,0,7,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step72775 : Forces 13 101 10 [1,0,3,9,4,0,7,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step72776 : Forces 13 101 10 [1,0,3,0,4,9,7,5,0,0,6,2] [] Required := by
  refine priced 10006 [(170,p 0x1964c4a0624e312618929120831a3082),(285,p 0x1964c4a0524e252612929120831a3082),(1363,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step72777 : Forces 13 101 10 [1,0,3,0,4,0,7,5,9,0,6,2] [] Required := by
  refine priced 10002 [(811,p 0x19314918a40c51c992628f1883162882),(270,p 0xa52878e628b14830e1882)] ?_
  decide +kernel

theorem step132373 : Forces 13 101 11 [1,0,3,0,4,0,7,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step446333 : Forces 13 101 17 [1,10,3,0,4,0,7,5,0,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step446334 : Forces 13 101 17 [1,10,3,16,4,0,7,5,0,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x1325281a318a)] ?_
  decide +kernel

theorem step450645 : Forces 13 101 19 [1,10,3,0,4,16,7,5,0,9,6,2] [18] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step450646 : Forces 13 101 19 [1,10,3,18,4,16,7,5,0,9,6,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step450647 : Forces 13 101 19 [1,10,3,0,4,16,7,5,18,9,6,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step449775 : Forces 13 101 18 [1,10,3,0,4,16,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step450645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446335 : Forces 13 101 17 [1,10,3,0,4,16,7,5,0,9,6,2] [] Required := by
  refine advance 9 12 ?_ step449775
  decide +kernel

theorem step446336 : Forces 13 101 17 [1,10,3,0,4,0,7,5,16,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step437962 : Forces 13 101 16 [1,10,3,0,4,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step446333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446334⟩, True.intro⟩, step446335⟩, True.intro⟩, True.intro⟩, step446336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417301 : Forces 13 101 15 [1,10,3,0,4,0,7,5,0,9,6,2] [] Required := by
  refine advance 9 11 ?_ step437962
  decide +kernel

theorem step375963 : Forces 13 101 14 [1,10,3,0,4,0,7,5,0,9,6,2] [] Required := by
  refine advance 0 3 ?_ step417301
  decide +kernel

theorem step301349 : Forces 13 101 13 [1,10,3,0,4,0,7,5,0,9,6,2] [] Required := by
  refine advance 1 3 ?_ step375963
  decide +kernel

theorem step208870 : Forces 13 101 12 [1,10,3,0,4,0,7,5,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step301349
  decide +kernel

theorem step132374 : Forces 13 101 11 [1,10,3,0,4,0,7,5,0,9,6,2] [] Required := by
  refine advance 0 2 ?_ step208870
  decide +kernel

theorem step132375 : Forces 13 101 11 [1,0,3,10,4,0,7,5,0,9,6,2] [] Required := by
  refine collision 2 5 9 12 17 ?_
  decide +kernel

theorem step132376 : Forces 13 101 11 [1,0,3,0,4,10,7,5,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step132377 : Forces 13 101 11 [1,0,3,0,4,0,7,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step72778 : Forces 13 101 10 [1,0,3,0,4,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step132373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132374⟩, True.intro⟩, step132375⟩, True.intro⟩, step132376⟩, True.intro⟩, True.intro⟩, step132377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33772 : Forces 13 101 9 [1,0,3,0,4,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step72773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72774⟩, True.intro⟩, step72775⟩, True.intro⟩, step72776⟩, True.intro⟩, True.intro⟩, step72777⟩, step72778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14850 : Forces 13 101 8 [1,0,3,0,4,0,7,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33772
  decide +kernel

theorem step14851 : Forces 13 101 8 [1,0,3,0,4,0,0,5,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step72779 : Forces 13 101 10 [1,0,3,0,4,0,0,5,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step72780 : Forces 13 101 10 [1,9,3,0,4,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step72781 : Forces 13 101 10 [1,0,3,9,4,0,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step72782 : Forces 13 101 10 [1,0,3,0,4,9,0,5,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step132378 : Forces 13 101 11 [1,0,3,0,4,0,9,5,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132379 : Forces 13 101 11 [1,10,3,0,4,0,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step132380 : Forces 13 101 11 [1,0,3,10,4,0,9,5,0,7,6,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step132381 : Forces 13 101 11 [1,0,3,0,4,10,9,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step132382 : Forces 13 101 11 [1,0,3,0,4,0,9,5,10,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step72783 : Forces 13 101 10 [1,0,3,0,4,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step132378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132379⟩, True.intro⟩, step132380⟩, True.intro⟩, step132381⟩, True.intro⟩, True.intro⟩, step132382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72784 : Forces 13 101 10 [1,0,3,0,4,0,0,5,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step33773 : Forces 13 101 9 [1,0,3,0,4,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step72779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72780⟩, True.intro⟩, step72781⟩, True.intro⟩, step72782⟩, step72783⟩, True.intro⟩, step72784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14852 : Forces 13 101 8 [1,0,3,0,4,0,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step33773
  decide +kernel

theorem step6872 : Forces 13 101 7 [1,0,3,0,4,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step14846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14847⟩, True.intro⟩, step14848⟩, True.intro⟩, step14849⟩, step14850⟩, True.intro⟩, step14851⟩, step14852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2802 : Forces 13 101 6 [1,0,3,0,4,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step6865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6866⟩, True.intro⟩, step6867⟩, True.intro⟩, step6868⟩, step6869⟩, True.intro⟩, step6870⟩, step6871⟩, step6872⟩, True.intro⟩
  decide +kernel

end Pure13L101
