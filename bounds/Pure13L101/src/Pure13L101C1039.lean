import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6996 : Forces 13 101 7 [1,0,3,0,5,0,0,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f1483162882),(1,p 0x1965925282688e628d1083122082),(1,p 0x6594c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step34112 : Forces 13 101 9 [1,6,3,0,5,0,0,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step34113 : Forces 13 101 9 [1,6,3,8,5,0,0,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step34114 : Forces 13 101 9 [1,6,3,0,5,8,0,4,0,0,0,2] [] Required := by
  refine priced 9998 [(526,p 0x65964c4a0a92730939478c41862083102),(263,p 0x65954a4a0990730839468a41852082902),(790,p 0x32a92948739c2108),(1579,p 0x195494a439ce),(1053,p 0x5294)] ?_
  decide +kernel

theorem step34115 : Forces 13 101 9 [1,6,3,0,5,0,8,4,0,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x65964a4a0524e44831468a41852082902),(313,p 0x65954a4a04a4e44831458a41852082902),(312,p 0x65954a4a04a4e44831458a41842082102),(1875,p 0x195494a4318c)] ?_
  decide +kernel

theorem step34116 : Forces 13 101 9 [1,6,3,0,5,0,0,4,8,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a4154c831468c41852082902),(834,p 0xc94a5113463142108),(833,p 0x3252943c63182108)] ?_
  decide +kernel

theorem step34117 : Forces 13 101 9 [1,6,3,0,5,0,0,4,0,8,0,2] [] Required := by
  refine priced 10002 [(714,p 0x64c5a8c9894154c831468c41852082902),(159,p 0x64c5a8c96941344831468c41852082902),(159,p 0x64c5a8a94941344831458a41852082902),(79,p 0x18b5894a489a318a),(1191,p 0x316b1e318c)] ?_
  decide +kernel

theorem step34118 : Forces 13 101 9 [1,6,3,0,5,0,0,4,0,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step15154 : Forces 13 101 8 [1,6,3,0,5,0,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step34112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34113⟩, True.intro⟩, step34114⟩, step34115⟩, True.intro⟩, step34116⟩, step34117⟩, step34118⟩, True.intro⟩
  decide +kernel

theorem step6997 : Forces 13 101 7 [1,6,3,0,5,0,0,4,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15154
  decide +kernel

theorem step6998 : Forces 13 101 7 [1,0,3,6,5,0,0,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a09a6418a1cc4162882),(1,p 0x6596494a09a2398a18c4122082),(1,p 0x32ca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step15155 : Forces 13 101 8 [1,0,3,0,5,6,0,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step15156 : Forces 13 101 8 [1,7,3,0,5,6,0,4,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step15157 : Forces 13 101 8 [1,0,3,7,5,6,0,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step15158 : Forces 13 101 8 [1,0,3,0,5,6,7,4,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step15159 : Forces 13 101 8 [1,0,3,0,5,6,0,4,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step34119 : Forces 13 101 9 [1,0,3,0,5,6,0,4,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step34120 : Forces 13 101 9 [1,8,3,0,5,6,0,4,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step34121 : Forces 13 101 9 [1,0,3,8,5,6,0,4,0,7,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step34122 : Forces 13 101 9 [1,0,3,0,5,6,8,4,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34123 : Forces 13 101 9 [1,0,3,0,5,6,0,4,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step73216 : Forces 13 101 10 [1,0,3,0,5,6,0,4,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step73217 : Forces 13 101 10 [1,9,3,0,5,6,0,4,0,7,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73218 : Forces 13 101 10 [1,0,3,9,5,6,0,4,0,7,8,2] [] Required := by
  refine collision 2 5 9 12 17 ?_
  decide +kernel

theorem step73219 : Forces 13 101 10 [1,0,3,0,5,6,9,4,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step73220 : Forces 13 101 10 [1,0,3,0,5,6,0,4,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step34124 : Forces 13 101 9 [1,0,3,0,5,6,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step73216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73217⟩, True.intro⟩, step73218⟩, True.intro⟩, True.intro⟩, step73219⟩, True.intro⟩, step73220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15160 : Forces 13 101 8 [1,0,3,0,5,6,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step34119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34120⟩, True.intro⟩, step34121⟩, True.intro⟩, True.intro⟩, step34122⟩, True.intro⟩, step34123⟩, True.intro⟩, step34124⟩, True.intro⟩
  decide +kernel

theorem step34125 : Forces 13 101 9 [1,0,3,0,5,6,0,4,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step34126 : Forces 13 101 9 [1,8,3,0,5,6,0,4,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34127 : Forces 13 101 9 [1,0,3,8,5,6,0,4,0,0,7,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step34128 : Forces 13 101 9 [1,0,3,0,5,6,8,4,0,0,7,2] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e312612929120831a3082),(1000,p 0x653252812938b10830e1882),(334,p 0x32992940b10830e1882),(333,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step34129 : Forces 13 101 9 [1,0,3,0,5,6,0,4,8,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41524e610728d1883162882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step132706 : Forces 13 101 11 [1,0,3,0,5,6,0,4,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132707 : Forces 13 101 11 [1,10,3,0,5,6,0,4,0,8,7,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step132708 : Forces 13 101 11 [1,0,3,10,5,6,0,4,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step132709 : Forces 13 101 11 [1,0,3,0,5,6,10,4,0,8,7,2] [] Required := by
  refine priced 10000 [(833,p 0xc94940b14830e1882),(1667,p 0xa92940b14830e1882)] ?_
  decide +kernel

theorem step132710 : Forces 13 101 11 [1,0,3,0,5,6,0,4,10,8,7,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73221 : Forces 13 101 10 [1,0,3,0,5,6,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step132706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132707⟩, True.intro⟩, step132708⟩, True.intro⟩, True.intro⟩, step132709⟩, True.intro⟩, step132710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34130 : Forces 13 101 9 [1,0,3,0,5,6,0,4,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step73221
  decide +kernel

theorem step15161 : Forces 13 101 8 [1,0,3,0,5,6,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step34125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34126⟩, True.intro⟩, step34127⟩, True.intro⟩, True.intro⟩, step34128⟩, True.intro⟩, step34129⟩, step34130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6999 : Forces 13 101 7 [1,0,3,0,5,6,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step15155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15156⟩, True.intro⟩, step15157⟩, True.intro⟩, True.intro⟩, step15158⟩, True.intro⟩, step15159⟩, step15160⟩, step15161⟩, True.intro⟩
  decide +kernel

theorem step15162 : Forces 13 101 8 [1,0,3,0,5,0,6,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step15163 : Forces 13 101 8 [1,7,3,0,5,0,6,4,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step15164 : Forces 13 101 8 [1,0,3,7,5,0,6,4,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 10 ?_
  decide +kernel

theorem step15165 : Forces 13 101 8 [1,0,3,0,5,7,6,4,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step15166 : Forces 13 101 8 [1,0,3,0,5,0,6,4,7,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step34131 : Forces 13 101 9 [1,0,3,0,5,0,6,4,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34132 : Forces 13 101 9 [1,8,3,0,5,0,6,4,0,7,0,2] [] Required := by
  refine priced 10002 [(714,p 0x3262d464c4a0524e4c831468c41852082902),(159,p 0x3262d464b4a04a4e44831468c41852082902),(159,p 0x3262d454a4a04a4e44831458a41852082902),(79,p 0x62d625291a318a),(1191,p 0xc5ac318c)] ?_
  decide +kernel

theorem step34133 : Forces 13 101 9 [1,0,3,8,5,0,6,4,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step34134 : Forces 13 101 9 [1,0,3,0,5,8,6,4,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34135 : Forces 13 101 9 [1,0,3,0,5,0,6,4,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step34136 : Forces 13 101 9 [1,0,3,0,5,0,6,4,0,7,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step15167 : Forces 13 101 8 [1,0,3,0,5,0,6,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step34131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34132⟩, True.intro⟩, step34133⟩, True.intro⟩, step34134⟩, True.intro⟩, True.intro⟩, step34135⟩, True.intro⟩, step34136⟩, True.intro⟩
  decide +kernel

theorem step34137 : Forces 13 101 9 [1,0,3,0,5,0,6,4,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step34138 : Forces 13 101 9 [1,8,3,0,5,0,6,4,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34139 : Forces 13 101 9 [1,0,3,8,5,0,6,4,0,0,7,2] [] Required := by
  refine priced 10003 [(385,p 0x1964c4a0624e548314418820c3162882),(577,p 0x65525281293911cc5122082),(576,p 0x195494a04a4e20c6122082)] ?_
  decide +kernel

theorem step34140 : Forces 13 101 9 [1,0,3,0,5,8,6,4,0,0,7,2] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e312612929120831a3082),(1000,p 0x653252812938b10830e1882),(334,p 0x32992940b10830e1882),(333,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step34141 : Forces 13 101 9 [1,0,3,0,5,0,6,4,8,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628d1883162882),(1,p 0x19314918a40a51c990628d1883162882),(1,p 0x18c60e1882)] ?_
  decide +kernel

theorem step209130 : Forces 13 101 12 [1,0,3,0,5,0,6,4,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209131 : Forces 13 101 12 [1,11,3,0,5,0,6,4,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step209132 : Forces 13 101 12 [1,0,3,11,5,0,6,4,0,8,7,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e4c8314418820c3162882),(1,p 0x992940f18c50e1882),(1,p 0x25290e1882)] ?_
  decide +kernel

theorem step209133 : Forces 13 101 12 [1,0,3,0,5,11,6,4,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step209134 : Forces 13 101 12 [1,0,3,0,5,0,6,4,11,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step132711 : Forces 13 101 11 [1,0,3,0,5,0,6,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step209130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209131⟩, True.intro⟩, step209132⟩, True.intro⟩, step209133⟩, True.intro⟩, True.intro⟩, step209134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73222 : Forces 13 101 10 [1,0,3,0,5,0,6,4,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step132711
  decide +kernel

theorem step34142 : Forces 13 101 9 [1,0,3,0,5,0,6,4,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step73222
  decide +kernel

theorem step15168 : Forces 13 101 8 [1,0,3,0,5,0,6,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step34137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34138⟩, True.intro⟩, step34139⟩, True.intro⟩, step34140⟩, True.intro⟩, True.intro⟩, step34141⟩, step34142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7000 : Forces 13 101 7 [1,0,3,0,5,0,6,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step15162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15163⟩, True.intro⟩, step15164⟩, True.intro⟩, step15165⟩, True.intro⟩, True.intro⟩, step15166⟩, step15167⟩, step15168⟩, True.intro⟩
  decide +kernel

theorem step7001 : Forces 13 101 7 [1,0,3,0,5,0,0,4,6,0,0,2] [] Required := by
  refine priced 10002 [(645,p 0xcb2629231482a992628f1883162882),(323,p 0xcb2629231482a990628d1483162882),(322,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step15169 : Forces 13 101 8 [1,0,3,0,5,0,0,4,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73223 : Forces 13 101 10 [1,7,3,0,5,0,0,4,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step73224 : Forces 13 101 10 [1,7,3,9,5,0,0,4,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step73225 : Forces 13 101 10 [1,7,3,0,5,9,0,4,0,6,0,2] [] Required := by
  refine priced 9999 [(556,p 0x3262d464c4a0a92730839468c41852082902),(277,p 0x3262d464c4a0a90730839468c41852082902),(278,p 0x3262d454a4a0890730839458a41842082102),(1111,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step73226 : Forces 13 101 10 [1,7,3,0,5,0,9,4,0,6,0,2] [] Required := by
  refine priced 9998 [(357,p 0x3262d464c4a0524e4c831468c41852082902),(714,p 0x3262d464a4a0524e44831468a41852082902),(358,p 0x62d625291a318a),(1071,p 0xc5ac318c)] ?_
  decide +kernel

theorem step73227 : Forces 13 101 10 [1,7,3,0,5,0,0,4,9,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step73228 : Forces 13 101 10 [1,7,3,0,5,0,0,4,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step34143 : Forces 13 101 9 [1,7,3,0,5,0,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step73223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73224⟩, True.intro⟩, step73225⟩, step73226⟩, True.intro⟩, step73227⟩, True.intro⟩, step73228⟩, True.intro⟩
  decide +kernel

theorem step15170 : Forces 13 101 8 [1,7,3,0,5,0,0,4,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step34143
  decide +kernel

theorem step15171 : Forces 13 101 8 [1,0,3,7,5,0,0,4,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a09a6418a1cc4162882),(1,p 0x3262d46494a09a2398a18c4122082),(1,p 0x19316a264a5044f18c50e1882)] ?_
  decide +kernel

theorem step34144 : Forces 13 101 9 [1,0,3,0,5,7,0,4,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step34145 : Forces 13 101 9 [1,8,3,0,5,7,0,4,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step34146 : Forces 13 101 9 [1,0,3,8,5,7,0,4,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step34147 : Forces 13 101 9 [1,0,3,0,5,7,8,4,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step34148 : Forces 13 101 9 [1,0,3,0,5,7,0,4,8,6,0,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step73229 : Forces 13 101 10 [1,0,3,0,5,7,0,4,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step73230 : Forces 13 101 10 [1,9,3,0,5,7,0,4,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73231 : Forces 13 101 10 [1,0,3,9,5,7,0,4,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step73232 : Forces 13 101 10 [1,0,3,0,5,7,9,4,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step73233 : Forces 13 101 10 [1,0,3,0,5,7,0,4,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step34149 : Forces 13 101 9 [1,0,3,0,5,7,0,4,0,6,8,2] [] Required := by
  refine splitGap ?_ step73229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73230⟩, True.intro⟩, step73231⟩, True.intro⟩, True.intro⟩, step73232⟩, True.intro⟩, step73233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15172 : Forces 13 101 8 [1,0,3,0,5,7,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step34144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34145⟩, True.intro⟩, step34146⟩, True.intro⟩, True.intro⟩, step34147⟩, True.intro⟩, step34148⟩, True.intro⟩, step34149⟩, True.intro⟩
  decide +kernel

theorem step34150 : Forces 13 101 9 [1,0,3,0,5,0,7,4,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34151 : Forces 13 101 9 [1,8,3,0,5,0,7,4,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step34152 : Forces 13 101 9 [1,0,3,8,5,0,7,4,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step34153 : Forces 13 101 9 [1,0,3,0,5,8,7,4,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34154 : Forces 13 101 9 [1,0,3,0,5,0,7,4,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step73234 : Forces 13 101 10 [1,0,3,0,5,0,7,4,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step73235 : Forces 13 101 10 [1,9,3,0,5,0,7,4,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73236 : Forces 13 101 10 [1,0,3,9,5,0,7,4,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step73237 : Forces 13 101 10 [1,0,3,0,5,9,7,4,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step73238 : Forces 13 101 10 [1,0,3,0,5,0,7,4,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step34155 : Forces 13 101 9 [1,0,3,0,5,0,7,4,0,6,8,2] [] Required := by
  refine splitGap ?_ step73234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73235⟩, True.intro⟩, step73236⟩, True.intro⟩, step73237⟩, True.intro⟩, True.intro⟩, step73238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15173 : Forces 13 101 8 [1,0,3,0,5,0,7,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step34150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34151⟩, True.intro⟩, step34152⟩, True.intro⟩, step34153⟩, True.intro⟩, True.intro⟩, step34154⟩, True.intro⟩, step34155⟩, True.intro⟩
  decide +kernel

theorem step15174 : Forces 13 101 8 [1,0,3,0,5,0,0,4,7,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step34156 : Forces 13 101 9 [1,0,3,0,5,0,0,4,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step34157 : Forces 13 101 9 [1,8,3,0,5,0,0,4,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34158 : Forces 13 101 9 [1,0,3,8,5,0,0,4,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step34159 : Forces 13 101 9 [1,0,3,0,5,8,0,4,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step132712 : Forces 13 101 11 [1,0,3,0,5,0,8,4,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132713 : Forces 13 101 11 [1,10,3,0,5,0,8,4,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step132714 : Forces 13 101 11 [1,0,3,10,5,0,8,4,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step132715 : Forces 13 101 11 [1,0,3,0,5,10,8,4,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step132716 : Forces 13 101 11 [1,0,3,0,5,0,8,4,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73239 : Forces 13 101 10 [1,0,3,0,5,0,8,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step132712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132713⟩, True.intro⟩, step132714⟩, True.intro⟩, step132715⟩, True.intro⟩, True.intro⟩, step132716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34160 : Forces 13 101 9 [1,0,3,0,5,0,8,4,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step73239
  decide +kernel

theorem step34161 : Forces 13 101 9 [1,0,3,0,5,0,0,4,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step15175 : Forces 13 101 8 [1,0,3,0,5,0,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step34156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34157⟩, True.intro⟩, step34158⟩, True.intro⟩, step34159⟩, step34160⟩, True.intro⟩, step34161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7002 : Forces 13 101 7 [1,0,3,0,5,0,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step15169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15170⟩, True.intro⟩, step15171⟩, True.intro⟩, step15172⟩, step15173⟩, True.intro⟩, step15174⟩, True.intro⟩, step15175⟩, True.intro⟩
  decide +kernel

theorem step15176 : Forces 13 101 8 [1,0,3,0,5,0,0,4,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step15177 : Forces 13 101 8 [1,7,3,0,5,0,0,4,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15178 : Forces 13 101 8 [1,0,3,7,5,0,0,4,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step73240 : Forces 13 101 10 [1,0,3,0,5,7,0,4,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step73241 : Forces 13 101 10 [1,9,3,0,5,7,0,4,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step73242 : Forces 13 101 10 [1,0,3,9,5,7,0,4,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step73243 : Forces 13 101 10 [1,0,3,0,5,7,9,4,0,0,6,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step73244 : Forces 13 101 10 [1,0,3,0,5,7,0,4,9,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e610728d1883122082),(179,p 0x14a50f1ce60e1882),(179,p 0x52941ce70e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step132717 : Forces 13 101 11 [1,0,3,0,5,7,0,4,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132718 : Forces 13 101 11 [1,10,3,0,5,7,0,4,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839468c41852082902),(1,p 0x94a439ce),(2,p 0x39ce)] ?_
  decide +kernel

theorem step132719 : Forces 13 101 11 [1,0,3,10,5,7,0,4,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step132720 : Forces 13 101 11 [1,0,3,0,5,7,10,4,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step132721 : Forces 13 101 11 [1,0,3,0,5,7,0,4,10,9,6,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73245 : Forces 13 101 10 [1,0,3,0,5,7,0,4,0,9,6,2] [] Required := by
  refine splitGap ?_ step132717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132718⟩, True.intro⟩, step132719⟩, True.intro⟩, True.intro⟩, step132720⟩, True.intro⟩, step132721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34162 : Forces 13 101 9 [1,0,3,0,5,7,0,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step73240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73241⟩, True.intro⟩, step73242⟩, True.intro⟩, True.intro⟩, step73243⟩, True.intro⟩, step73244⟩, step73245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15179 : Forces 13 101 8 [1,0,3,0,5,7,0,4,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34162
  decide +kernel

theorem step73246 : Forces 13 101 10 [1,0,3,0,5,0,7,4,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step417469 : Forces 13 101 15 [1,9,3,0,5,0,7,4,0,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step417470 : Forces 13 101 15 [1,9,3,14,5,0,7,4,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step438121 : Forces 13 101 16 [1,9,3,0,5,14,7,4,0,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step438122 : Forces 13 101 16 [1,9,3,15,5,14,7,4,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step438123 : Forces 13 101 16 [1,9,3,0,5,14,7,4,15,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step438124 : Forces 13 101 16 [1,9,3,0,5,14,7,4,0,15,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step417471 : Forces 13 101 15 [1,9,3,0,5,14,7,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step438121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438123⟩, step438124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438125 : Forces 13 101 16 [1,9,3,0,5,0,7,4,14,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step438126 : Forces 13 101 16 [1,9,3,15,5,0,7,4,14,0,6,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step446412 : Forces 13 101 17 [1,9,3,0,5,15,7,4,14,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446413 : Forces 13 101 17 [1,9,3,16,5,15,7,4,14,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x325292)] ?_
  decide +kernel

theorem step446414 : Forces 13 101 17 [1,9,3,0,5,15,7,4,14,16,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step438127 : Forces 13 101 16 [1,9,3,0,5,15,7,4,14,0,6,2] [] Required := by
  refine splitGap ?_ step446412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446415 : Forces 13 101 17 [1,9,3,0,5,0,7,4,14,15,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446416 : Forces 13 101 17 [1,9,3,16,5,0,7,4,14,15,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step446417 : Forces 13 101 17 [1,9,3,0,5,16,7,4,14,15,6,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step438128 : Forces 13 101 16 [1,9,3,0,5,0,7,4,14,15,6,2] [] Required := by
  refine splitGap ?_ step446415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446416⟩, True.intro⟩, step446417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417472 : Forces 13 101 15 [1,9,3,0,5,0,7,4,14,0,6,2] [] Required := by
  refine splitGap ?_ step438125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438126⟩, True.intro⟩, step438127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438129 : Forces 13 101 16 [1,9,3,0,5,0,7,4,0,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438130 : Forces 13 101 16 [1,9,3,15,5,0,7,4,0,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step438131 : Forces 13 101 16 [1,9,3,0,5,15,7,4,0,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step446418 : Forces 13 101 17 [1,9,3,0,5,0,7,4,15,14,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446419 : Forces 13 101 17 [1,9,3,16,5,0,7,4,15,14,6,2] [] Required := by
  refine collision 0 4 8 10 29 ?_
  decide +kernel

theorem step449811 : Forces 13 101 18 [1,9,3,0,5,16,7,4,15,14,6,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449812 : Forces 13 101 18 [1,9,3,17,5,16,7,4,15,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step446420 : Forces 13 101 17 [1,9,3,0,5,16,7,4,15,14,6,2] [] Required := by
  refine splitGap ?_ step449811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438132 : Forces 13 101 16 [1,9,3,0,5,0,7,4,15,14,6,2] [] Required := by
  refine splitGap ?_ step446418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446419⟩, True.intro⟩, step446420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417473 : Forces 13 101 15 [1,9,3,0,5,0,7,4,0,14,6,2] [] Required := by
  refine splitGap ?_ step438129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438130⟩, True.intro⟩, step438131⟩, True.intro⟩, True.intro⟩, step438132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376099 : Forces 13 101 14 [1,9,3,0,5,0,7,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step417469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417470⟩, True.intro⟩, step417471⟩, True.intro⟩, True.intro⟩, step417472⟩, step417473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301451 : Forces 13 101 13 [1,9,3,0,5,0,7,4,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step376099
  decide +kernel

theorem step209135 : Forces 13 101 12 [1,9,3,0,5,0,7,4,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301451
  decide +kernel

theorem step132722 : Forces 13 101 11 [1,9,3,0,5,0,7,4,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step209135
  decide +kernel

theorem step73247 : Forces 13 101 10 [1,9,3,0,5,0,7,4,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step132722
  decide +kernel

theorem step73248 : Forces 13 101 10 [1,0,3,9,5,0,7,4,0,0,6,2] [] Required := by
  refine priced 10003 [(391,p 0x1964c4a0624e44831439881cc3162882),(625,p 0x1964a4a04a4e448314398818c3162882),(234,p 0xca64a5018c60e1882),(234,p 0xaa64a5018c60e1882)] ?_
  decide +kernel

theorem step73249 : Forces 13 101 10 [1,0,3,0,5,9,7,4,0,0,6,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step73250 : Forces 13 101 10 [1,0,3,0,5,0,7,4,9,0,6,2] [] Required := by
  refine priced 10000 [(55,p 0x19314918a40c51ca9262932483224082),(769,p 0x19314918a40c51c992628f1883162882),(55,p 0xa52888e628b1483122082),(1374,p 0xa1082)] ?_
  decide +kernel

theorem step132723 : Forces 13 101 11 [1,0,3,0,5,0,7,4,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132724 : Forces 13 101 11 [1,10,3,0,5,0,7,4,0,9,6,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step132725 : Forces 13 101 11 [1,0,3,10,5,0,7,4,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step132726 : Forces 13 101 11 [1,0,3,0,5,10,7,4,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step132727 : Forces 13 101 11 [1,0,3,0,5,0,7,4,10,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73251 : Forces 13 101 10 [1,0,3,0,5,0,7,4,0,9,6,2] [] Required := by
  refine splitGap ?_ step132723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132724⟩, True.intro⟩, step132725⟩, True.intro⟩, step132726⟩, True.intro⟩, True.intro⟩, step132727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34163 : Forces 13 101 9 [1,0,3,0,5,0,7,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step73246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73247⟩, True.intro⟩, step73248⟩, True.intro⟩, step73249⟩, True.intro⟩, True.intro⟩, step73250⟩, step73251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15180 : Forces 13 101 8 [1,0,3,0,5,0,7,4,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34163
  decide +kernel

theorem step15181 : Forces 13 101 8 [1,0,3,0,5,0,0,4,7,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0x32629231482e992628d1883162882),(392,p 0x326292314826990628d1883162882),(196,p 0x79a318a10840e1882),(197,p 0xf18c60e1882),(294,p 0xa1082)] ?_
  decide +kernel

theorem step73252 : Forces 13 101 10 [1,0,3,0,5,0,0,4,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73253 : Forces 13 101 10 [1,9,3,0,5,0,0,4,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step73254 : Forces 13 101 10 [1,0,3,9,5,0,0,4,0,7,6,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step132728 : Forces 13 101 11 [1,0,3,0,5,9,0,4,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132729 : Forces 13 101 11 [1,10,3,0,5,9,0,4,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step132730 : Forces 13 101 11 [1,0,3,10,5,9,0,4,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step132731 : Forces 13 101 11 [1,0,3,0,5,9,10,4,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step132732 : Forces 13 101 11 [1,0,3,0,5,9,0,4,10,7,6,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step73255 : Forces 13 101 10 [1,0,3,0,5,9,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step132728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132729⟩, True.intro⟩, step132730⟩, True.intro⟩, True.intro⟩, step132731⟩, True.intro⟩, step132732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73256 : Forces 13 101 10 [1,0,3,0,5,0,9,4,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step73257 : Forces 13 101 10 [1,0,3,0,5,0,0,4,9,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step34164 : Forces 13 101 9 [1,0,3,0,5,0,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step73252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73253⟩, True.intro⟩, step73254⟩, True.intro⟩, step73255⟩, step73256⟩, True.intro⟩, step73257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15182 : Forces 13 101 8 [1,0,3,0,5,0,0,4,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step34164
  decide +kernel

theorem step7003 : Forces 13 101 7 [1,0,3,0,5,0,0,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step15176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15177⟩, True.intro⟩, step15178⟩, True.intro⟩, step15179⟩, step15180⟩, True.intro⟩, step15181⟩, step15182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2827 : Forces 13 101 6 [1,0,3,0,5,0,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step6996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6997⟩, True.intro⟩, step6998⟩, True.intro⟩, step6999⟩, step7000⟩, True.intro⟩, step7001⟩, step7002⟩, step7003⟩, True.intro⟩
  decide +kernel

end Pure13L101
