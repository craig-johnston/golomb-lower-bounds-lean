import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7310 : Forces 13 101 7 [1,0,4,0,3,0,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f1483162882),(1,p 0x1965925282688e628d1083122082),(1,p 0x6594c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step35721 : Forces 13 101 9 [1,6,4,0,3,0,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step35722 : Forces 13 101 9 [1,6,4,8,3,0,0,5,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 11 ?_
  decide +kernel

theorem step35723 : Forces 13 101 9 [1,6,4,0,3,8,0,5,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step35724 : Forces 13 101 9 [1,6,4,0,3,0,8,5,0,0,0,2] [] Required := by
  refine priced 10000 [(741,p 0x65964a4a0524e44831468a41852082902),(370,p 0x6595ca4a04a4e44831468a41852082902),(370,p 0x65525291a318a),(1482,p 0x195494a4318c)] ?_
  decide +kernel

theorem step35725 : Forces 13 101 9 [1,6,4,0,3,0,0,5,8,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314918a4154c831468c41852082902),(1,p 0xc94a5113463142108)] ?_
  decide +kernel

theorem step75932 : Forces 13 101 10 [1,6,4,0,3,0,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step75933 : Forces 13 101 10 [1,6,4,9,3,0,0,5,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step75934 : Forces 13 101 10 [1,6,4,0,3,9,0,5,0,8,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92730839468c41852082902),(1,p 0x3262d454a4a0990730839468c41852082902),(4,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step75935 : Forces 13 101 10 [1,6,4,0,3,0,9,5,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x62d625291a318a),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step75936 : Forces 13 101 10 [1,6,4,0,3,0,0,5,9,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step75937 : Forces 13 101 10 [1,6,4,0,3,0,0,5,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step35726 : Forces 13 101 9 [1,6,4,0,3,0,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step75932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75933⟩, True.intro⟩, step75934⟩, step75935⟩, True.intro⟩, step75936⟩, True.intro⟩, step75937⟩, True.intro⟩
  decide +kernel

theorem step35727 : Forces 13 101 9 [1,6,4,0,3,0,0,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step15931 : Forces 13 101 8 [1,6,4,0,3,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step35721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35722⟩, True.intro⟩, step35723⟩, step35724⟩, True.intro⟩, step35725⟩, step35726⟩, step35727⟩, True.intro⟩
  decide +kernel

theorem step7311 : Forces 13 101 7 [1,6,4,0,3,0,0,5,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15931
  decide +kernel

theorem step7312 : Forces 13 101 7 [1,0,4,6,3,0,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a09a6418a1cc4162882),(1,p 0x6596494a09a2398a18c4122082),(1,p 0x32ca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step15932 : Forces 13 101 8 [1,0,4,0,3,6,0,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step15933 : Forces 13 101 8 [1,7,4,0,3,6,0,5,0,0,0,2] [] Required := by
  refine priced 10002 [(208,p 0x65964c4a0a92730839468c41862083102),(417,p 0x65964a4a0a90730839468a41852082902),(417,p 0x6595ca4a0990730839468a41852082902),(1875,p 0x195494a439ce),(208,p 0x5294)] ?_
  decide +kernel

theorem step15934 : Forces 13 101 8 [1,0,4,7,3,6,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step15935 : Forces 13 101 8 [1,0,4,0,3,6,7,5,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step15936 : Forces 13 101 8 [1,0,4,0,3,6,0,5,7,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step35728 : Forces 13 101 9 [1,0,4,0,3,6,0,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step35729 : Forces 13 101 9 [1,8,4,0,3,6,0,5,0,7,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step35730 : Forces 13 101 9 [1,0,4,8,3,6,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step35731 : Forces 13 101 9 [1,0,4,0,3,6,8,5,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step35732 : Forces 13 101 9 [1,0,4,0,3,6,0,5,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step212878 : Forces 13 101 12 [1,0,4,0,3,6,0,5,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step212879 : Forces 13 101 12 [1,11,4,0,3,6,0,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step212880 : Forces 13 101 12 [1,0,4,11,3,6,0,5,0,7,8,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step212881 : Forces 13 101 12 [1,0,4,0,3,6,11,5,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step212882 : Forces 13 101 12 [1,0,4,0,3,6,0,5,11,7,8,2] [] Required := by
  refine priced 16 [(2,p 0x1320e610728d1883122082),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step135998 : Forces 13 101 11 [1,0,4,0,3,6,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step212878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step212879⟩, True.intro⟩, step212880⟩, True.intro⟩, True.intro⟩, step212881⟩, True.intro⟩, step212882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75938 : Forces 13 101 10 [1,0,4,0,3,6,0,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step135998
  decide +kernel

theorem step35733 : Forces 13 101 9 [1,0,4,0,3,6,0,5,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step75938
  decide +kernel

theorem step15937 : Forces 13 101 8 [1,0,4,0,3,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step35728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35729⟩, True.intro⟩, step35730⟩, True.intro⟩, True.intro⟩, step35731⟩, True.intro⟩, step35732⟩, True.intro⟩, step35733⟩, True.intro⟩
  decide +kernel

theorem step15938 : Forces 13 101 8 [1,0,4,0,3,6,0,5,0,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7313 : Forces 13 101 7 [1,0,4,0,3,6,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step15932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15933⟩, True.intro⟩, step15934⟩, True.intro⟩, True.intro⟩, step15935⟩, True.intro⟩, step15936⟩, step15937⟩, step15938⟩, True.intro⟩
  decide +kernel

theorem step15939 : Forces 13 101 8 [1,0,4,0,3,0,6,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step15940 : Forces 13 101 8 [1,7,4,0,3,0,6,5,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step15941 : Forces 13 101 8 [1,0,4,7,3,0,6,5,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step15942 : Forces 13 101 8 [1,0,4,0,3,7,6,5,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step15943 : Forces 13 101 8 [1,0,4,0,3,0,6,5,7,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step35734 : Forces 13 101 9 [1,0,4,0,3,0,6,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step35735 : Forces 13 101 9 [1,8,4,0,3,0,6,5,0,7,0,2] [] Required := by
  refine priced 9998 [(769,p 0x3262d464a4a0524e44831468a41852082902),(769,p 0xc98b515292812939120c5162906),(1154,p 0x62d6)] ?_
  decide +kernel

theorem step35736 : Forces 13 101 9 [1,0,4,8,3,0,6,5,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step35737 : Forces 13 101 9 [1,0,4,0,3,8,6,5,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step35738 : Forces 13 101 9 [1,0,4,0,3,0,6,5,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step75939 : Forces 13 101 10 [1,0,4,0,3,0,6,5,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step75940 : Forces 13 101 10 [1,9,4,0,3,0,6,5,0,7,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step75941 : Forces 13 101 10 [1,0,4,9,3,0,6,5,0,7,8,2] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e549314418820c31a3082),(104,p 0x64c4a05a4e54931439881cc31a3082),(48,p 0x64c4a05a4e54831439881cc31a3082),(19,p 0x64c4a05a4e44831439881cc3162882),(200,p 0x64c4a05a4e448314318818c3162882),(200,p 0x64c4a0524e448314318818c3162882),(19,p 0x64b4a0524e448314318818c3162882),(19,p 0x192d2822398a18c4162882),(57,p 0xc9694111cc5122082),(38,p 0xc9494111cc5122082),(19,p 0xa94941118c5122082),(915,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step75942 : Forces 13 101 10 [1,0,4,0,3,9,6,5,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step75943 : Forces 13 101 10 [1,0,4,0,3,0,6,5,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step35739 : Forces 13 101 9 [1,0,4,0,3,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step75939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75940⟩, True.intro⟩, step75941⟩, True.intro⟩, step75942⟩, True.intro⟩, True.intro⟩, step75943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15944 : Forces 13 101 8 [1,0,4,0,3,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step35734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35735⟩, True.intro⟩, step35736⟩, True.intro⟩, step35737⟩, True.intro⟩, True.intro⟩, step35738⟩, True.intro⟩, step35739⟩, True.intro⟩
  decide +kernel

theorem step35740 : Forces 13 101 9 [1,0,4,0,3,0,6,5,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step35741 : Forces 13 101 9 [1,8,4,0,3,0,6,5,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35742 : Forces 13 101 9 [1,0,4,8,3,0,6,5,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step35743 : Forces 13 101 9 [1,0,4,0,3,8,6,5,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step35744 : Forces 13 101 9 [1,0,4,0,3,0,6,5,8,0,7,2] [] Required := by
  refine priced 10000 [(577,p 0x19314918a40c51c992628f1883162882),(192,p 0x19314918a40c51c992628d1883162882),(769,p 0x294a0e630910830e1882),(97,p 0xc630910830e1882),(96,p 0x18c60e1882)] ?_
  decide +kernel

theorem step135999 : Forces 13 101 11 [1,0,4,0,3,0,6,5,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136000 : Forces 13 101 11 [1,10,4,0,3,0,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step136001 : Forces 13 101 11 [1,0,4,10,3,0,6,5,0,8,7,2] [] Required := by
  refine collision 2 5 9 12 17 ?_
  decide +kernel

theorem step136002 : Forces 13 101 11 [1,0,4,0,3,10,6,5,0,8,7,2] [] Required := by
  refine priced 10000 [(333,p 0xc94940d1883122082),(1334,p 0xc92940b14830e1882),(666,p 0x14948b10830e1882)] ?_
  decide +kernel

theorem step136003 : Forces 13 101 11 [1,0,4,0,3,0,6,5,10,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step75944 : Forces 13 101 10 [1,0,4,0,3,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step135999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136000⟩, True.intro⟩, step136001⟩, True.intro⟩, step136002⟩, True.intro⟩, True.intro⟩, step136003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35745 : Forces 13 101 9 [1,0,4,0,3,0,6,5,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step75944
  decide +kernel

theorem step15945 : Forces 13 101 8 [1,0,4,0,3,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step35740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35741⟩, True.intro⟩, step35742⟩, True.intro⟩, step35743⟩, True.intro⟩, True.intro⟩, step35744⟩, step35745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7314 : Forces 13 101 7 [1,0,4,0,3,0,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step15939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15940⟩, True.intro⟩, step15941⟩, True.intro⟩, step15942⟩, True.intro⟩, True.intro⟩, step15943⟩, step15944⟩, step15945⟩, True.intro⟩
  decide +kernel

theorem step7315 : Forces 13 101 7 [1,0,4,0,3,0,0,5,6,0,0,2] [] Required := by
  refine priced 10002 [(645,p 0xcb2629231482a992628f1883162882),(323,p 0xcb2629231482a990628d1483162882),(322,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step15946 : Forces 13 101 8 [1,0,4,0,3,0,0,5,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step75945 : Forces 13 101 10 [1,7,4,0,3,0,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step75946 : Forces 13 101 10 [1,7,4,9,3,0,0,5,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75947 : Forces 13 101 10 [1,7,4,0,3,9,0,5,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step136004 : Forces 13 101 11 [1,7,4,0,3,0,9,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136005 : Forces 13 101 11 [1,7,4,10,3,0,9,5,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step136006 : Forces 13 101 11 [1,7,4,0,3,10,9,5,0,6,0,2] [] Required := by
  refine priced 100 [(3,p 0x19316a326250292714930949488e41862083102),(2,p 0x19316a2a52502527162106),(15,p 0xc98b5152528162106),(2,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step136007 : Forces 13 101 11 [1,7,4,0,3,0,9,5,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step136008 : Forces 13 101 11 [1,7,4,0,3,0,9,5,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75948 : Forces 13 101 10 [1,7,4,0,3,0,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step136004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136005⟩, True.intro⟩, step136006⟩, True.intro⟩, True.intro⟩, step136007⟩, True.intro⟩, step136008⟩, True.intro⟩
  decide +kernel

theorem step75949 : Forces 13 101 10 [1,7,4,0,3,0,0,5,9,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step75950 : Forces 13 101 10 [1,7,4,0,3,0,0,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35746 : Forces 13 101 9 [1,7,4,0,3,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step75945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75946⟩, True.intro⟩, step75947⟩, step75948⟩, True.intro⟩, step75949⟩, True.intro⟩, step75950⟩, True.intro⟩
  decide +kernel

theorem step15947 : Forces 13 101 8 [1,7,4,0,3,0,0,5,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step35746
  decide +kernel

theorem step15948 : Forces 13 101 8 [1,0,4,7,3,0,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a09a6418a1cc4162882),(1,p 0x3262d46494a09a2398a18c4122082),(1,p 0x19316a264a5044f18c50e1882)] ?_
  decide +kernel

theorem step35747 : Forces 13 101 9 [1,0,4,0,3,7,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step35748 : Forces 13 101 9 [1,8,4,0,3,7,0,5,0,6,0,2] [] Required := by
  refine priced 9998 [(833,p 0x3262d464c4a0a92730939468c41862083102),(1667,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step35749 : Forces 13 101 9 [1,0,4,8,3,7,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step35750 : Forces 13 101 9 [1,0,4,0,3,7,8,5,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step35751 : Forces 13 101 9 [1,0,4,0,3,7,0,5,8,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step35752 : Forces 13 101 9 [1,0,4,0,3,7,0,5,0,6,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step15949 : Forces 13 101 8 [1,0,4,0,3,7,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step35747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35748⟩, True.intro⟩, step35749⟩, True.intro⟩, True.intro⟩, step35750⟩, True.intro⟩, step35751⟩, True.intro⟩, step35752⟩, True.intro⟩
  decide +kernel

theorem step35753 : Forces 13 101 9 [1,0,4,0,3,0,7,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step35754 : Forces 13 101 9 [1,8,4,0,3,0,7,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step35755 : Forces 13 101 9 [1,0,4,8,3,0,7,5,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step35756 : Forces 13 101 9 [1,0,4,0,3,8,7,5,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step35757 : Forces 13 101 9 [1,0,4,0,3,0,7,5,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step75951 : Forces 13 101 10 [1,0,4,0,3,0,7,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step75952 : Forces 13 101 10 [1,9,4,0,3,0,7,5,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step75953 : Forces 13 101 10 [1,0,4,9,3,0,7,5,0,6,8,2] [] Required := by
  refine collision 2 5 9 12 16 ?_
  decide +kernel

theorem step75954 : Forces 13 101 10 [1,0,4,0,3,9,7,5,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step75955 : Forces 13 101 10 [1,0,4,0,3,0,7,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step35758 : Forces 13 101 9 [1,0,4,0,3,0,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step75951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75952⟩, True.intro⟩, step75953⟩, True.intro⟩, step75954⟩, True.intro⟩, True.intro⟩, step75955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15950 : Forces 13 101 8 [1,0,4,0,3,0,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step35753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35754⟩, True.intro⟩, step35755⟩, True.intro⟩, step35756⟩, True.intro⟩, True.intro⟩, step35757⟩, True.intro⟩, step35758⟩, True.intro⟩
  decide +kernel

theorem step15951 : Forces 13 101 8 [1,0,4,0,3,0,0,5,7,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step35759 : Forces 13 101 9 [1,0,4,0,3,0,0,5,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step35760 : Forces 13 101 9 [1,8,4,0,3,0,0,5,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35761 : Forces 13 101 9 [1,0,4,8,3,0,0,5,0,6,7,2] [] Required := by
  refine collision 2 5 9 12 15 ?_
  decide +kernel

theorem step136009 : Forces 13 101 11 [1,0,4,0,3,8,0,5,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136010 : Forces 13 101 11 [1,10,4,0,3,8,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step136011 : Forces 13 101 11 [1,0,4,10,3,8,0,5,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step136012 : Forces 13 101 11 [1,0,4,0,3,8,10,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step136013 : Forces 13 101 11 [1,0,4,0,3,8,0,5,10,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step75956 : Forces 13 101 10 [1,0,4,0,3,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step136009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136010⟩, True.intro⟩, step136011⟩, True.intro⟩, True.intro⟩, step136012⟩, True.intro⟩, step136013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35762 : Forces 13 101 9 [1,0,4,0,3,8,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step75956
  decide +kernel

theorem step35763 : Forces 13 101 9 [1,0,4,0,3,0,8,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step35764 : Forces 13 101 9 [1,0,4,0,3,0,0,5,8,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step15952 : Forces 13 101 8 [1,0,4,0,3,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step35759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35760⟩, True.intro⟩, step35761⟩, True.intro⟩, step35762⟩, step35763⟩, True.intro⟩, step35764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7316 : Forces 13 101 7 [1,0,4,0,3,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step15946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15947⟩, True.intro⟩, step15948⟩, True.intro⟩, step15949⟩, step15950⟩, True.intro⟩, step15951⟩, True.intro⟩, step15952⟩, True.intro⟩
  decide +kernel

theorem step15953 : Forces 13 101 8 [1,0,4,0,3,0,0,5,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step15954 : Forces 13 101 8 [1,7,4,0,3,0,0,5,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15955 : Forces 13 101 8 [1,0,4,7,3,0,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step75957 : Forces 13 101 10 [1,0,4,0,3,7,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step75958 : Forces 13 101 10 [1,9,4,0,3,7,0,5,0,0,6,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step75959 : Forces 13 101 10 [1,0,4,9,3,7,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step75960 : Forces 13 101 10 [1,0,4,0,3,7,9,5,0,0,6,2] [] Required := by
  refine priced 10001 [(173,p 0x1964c4a0624e31261892932483224082),(22,p 0x1964c4a0624e29261492932483224082),(173,p 0x1964c4a0624e292614929320831a3082),(1385,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step75961 : Forces 13 101 10 [1,0,4,0,3,7,0,5,9,0,6,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step212883 : Forces 13 101 12 [1,0,4,0,3,7,0,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step212884 : Forces 13 101 12 [1,11,4,0,3,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step212885 : Forces 13 101 12 [1,0,4,11,3,7,0,5,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step212886 : Forces 13 101 12 [1,0,4,0,3,7,11,5,0,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x15252812938b14830e1882)] ?_
  decide +kernel

theorem step212887 : Forces 13 101 12 [1,0,4,0,3,7,0,5,11,9,6,2] [] Required := by
  refine priced 16 [(2,p 0x1320e610728d1883122082),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step136014 : Forces 13 101 11 [1,0,4,0,3,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step212883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step212884⟩, True.intro⟩, step212885⟩, True.intro⟩, True.intro⟩, step212886⟩, True.intro⟩, step212887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75962 : Forces 13 101 10 [1,0,4,0,3,7,0,5,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step136014
  decide +kernel

theorem step35765 : Forces 13 101 9 [1,0,4,0,3,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step75957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75958⟩, True.intro⟩, step75959⟩, True.intro⟩, True.intro⟩, step75960⟩, True.intro⟩, step75961⟩, step75962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15956 : Forces 13 101 8 [1,0,4,0,3,7,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35765
  decide +kernel

theorem step75963 : Forces 13 101 10 [1,0,4,0,3,0,7,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step212888 : Forces 13 101 12 [1,9,4,0,3,0,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step212889 : Forces 13 101 12 [1,9,4,11,3,0,7,5,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212890 : Forces 13 101 12 [1,9,4,0,3,11,7,5,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step438853 : Forces 13 101 16 [1,9,4,0,3,0,7,5,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step438854 : Forces 13 101 16 [1,9,4,15,3,0,7,5,11,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x64c5246290314726498a20c41061863083182),(4,p 0x326292294822418a)] ?_
  decide +kernel

theorem step449946 : Forces 13 101 18 [1,9,4,0,3,15,7,5,11,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449947 : Forces 13 101 18 [1,9,4,17,3,15,7,5,11,0,6,2] [] Required := by
  refine collision 1 4 4 8 30 ?_
  decide +kernel

theorem step449948 : Forces 13 101 18 [1,9,4,0,3,15,7,5,11,17,6,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step446852 : Forces 13 101 17 [1,9,4,0,3,15,7,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step449946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438855 : Forces 13 101 16 [1,9,4,0,3,15,7,5,11,0,6,2] [] Required := by
  refine advance 7 9 ?_ step446852
  decide +kernel

theorem step438856 : Forces 13 101 16 [1,9,4,0,3,0,7,5,11,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step419165 : Forces 13 101 15 [1,9,4,0,3,0,7,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step438853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438854⟩, True.intro⟩, step438855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378518 : Forces 13 101 14 [1,9,4,0,3,0,7,5,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step419165
  decide +kernel

theorem step305664 : Forces 13 101 13 [1,9,4,0,3,0,7,5,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step378518
  decide +kernel

theorem step212891 : Forces 13 101 12 [1,9,4,0,3,0,7,5,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step305664
  decide +kernel

theorem step438857 : Forces 13 101 16 [1,9,4,0,3,0,7,5,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438858 : Forces 13 101 16 [1,9,4,15,3,0,7,5,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step446853 : Forces 13 101 17 [1,9,4,0,3,15,7,5,0,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446854 : Forces 13 101 17 [1,9,4,16,3,15,7,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446855 : Forces 13 101 17 [1,9,4,0,3,15,7,5,16,11,6,2] [] Required := by
  refine collision 5 8 8 10 27 ?_
  decide +kernel

theorem step438859 : Forces 13 101 16 [1,9,4,0,3,15,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step446853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446856 : Forces 13 101 17 [1,9,4,0,3,0,7,5,15,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446857 : Forces 13 101 17 [1,9,4,16,3,0,7,5,15,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446858 : Forces 13 101 17 [1,9,4,0,3,16,7,5,15,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step438860 : Forces 13 101 16 [1,9,4,0,3,0,7,5,15,11,6,2] [] Required := by
  refine splitGap ?_ step446856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446857⟩, True.intro⟩, step446858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419166 : Forces 13 101 15 [1,9,4,0,3,0,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step438857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438858⟩, True.intro⟩, step438859⟩, True.intro⟩, True.intro⟩, step438860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378519 : Forces 13 101 14 [1,9,4,0,3,0,7,5,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step419166
  decide +kernel

theorem step305665 : Forces 13 101 13 [1,9,4,0,3,0,7,5,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step378519
  decide +kernel

theorem step212892 : Forces 13 101 12 [1,9,4,0,3,0,7,5,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step305665
  decide +kernel

theorem step136015 : Forces 13 101 11 [1,9,4,0,3,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step212888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212889⟩, True.intro⟩, step212890⟩, True.intro⟩, True.intro⟩, step212891⟩, step212892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75964 : Forces 13 101 10 [1,9,4,0,3,0,7,5,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step136015
  decide +kernel

theorem step75965 : Forces 13 101 10 [1,0,4,9,3,0,7,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step75966 : Forces 13 101 10 [1,0,4,0,3,9,7,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step75967 : Forces 13 101 10 [1,0,4,0,3,0,7,5,9,0,6,2] [] Required := by
  refine priced 2000 [(14,p 0x19314918a40c51ca9262932483224082),(141,p 0x19314918a40c51c992628f1883162882),(14,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step136016 : Forces 13 101 11 [1,0,4,0,3,0,7,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136017 : Forces 13 101 11 [1,10,4,0,3,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step136018 : Forces 13 101 11 [1,0,4,10,3,0,7,5,0,9,6,2] [] Required := by
  refine collision 2 5 9 12 17 ?_
  decide +kernel

theorem step136019 : Forces 13 101 11 [1,0,4,0,3,10,7,5,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step136020 : Forces 13 101 11 [1,0,4,0,3,0,7,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step75968 : Forces 13 101 10 [1,0,4,0,3,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step136016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136017⟩, True.intro⟩, step136018⟩, True.intro⟩, step136019⟩, True.intro⟩, True.intro⟩, step136020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35766 : Forces 13 101 9 [1,0,4,0,3,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step75963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75964⟩, True.intro⟩, step75965⟩, True.intro⟩, step75966⟩, True.intro⟩, True.intro⟩, step75967⟩, step75968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15957 : Forces 13 101 8 [1,0,4,0,3,0,7,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35766
  decide +kernel

theorem step15958 : Forces 13 101 8 [1,0,4,0,3,0,0,5,7,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0x32629231482e992628d1883162882),(392,p 0x326292314826990628d1883162882),(196,p 0x79a318a10840e1882),(197,p 0xf18c60e1882),(294,p 0xa1082)] ?_
  decide +kernel

theorem step75969 : Forces 13 101 10 [1,0,4,0,3,0,0,5,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step75970 : Forces 13 101 10 [1,9,4,0,3,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step75971 : Forces 13 101 10 [1,0,4,9,3,0,0,5,0,7,6,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step136021 : Forces 13 101 11 [1,0,4,0,3,9,0,5,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136022 : Forces 13 101 11 [1,10,4,0,3,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step136023 : Forces 13 101 11 [1,0,4,10,3,9,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step136024 : Forces 13 101 11 [1,0,4,0,3,9,10,5,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step136025 : Forces 13 101 11 [1,0,4,0,3,9,0,5,10,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step75972 : Forces 13 101 10 [1,0,4,0,3,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step136021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136022⟩, True.intro⟩, step136023⟩, True.intro⟩, True.intro⟩, step136024⟩, True.intro⟩, step136025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136026 : Forces 13 101 11 [1,0,4,0,3,0,9,5,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136027 : Forces 13 101 11 [1,10,4,0,3,0,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step136028 : Forces 13 101 11 [1,0,4,10,3,0,9,5,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step136029 : Forces 13 101 11 [1,0,4,0,3,10,9,5,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step136030 : Forces 13 101 11 [1,0,4,0,3,0,9,5,10,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step75973 : Forces 13 101 10 [1,0,4,0,3,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step136026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136027⟩, True.intro⟩, step136028⟩, True.intro⟩, step136029⟩, True.intro⟩, True.intro⟩, step136030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75974 : Forces 13 101 10 [1,0,4,0,3,0,0,5,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step35767 : Forces 13 101 9 [1,0,4,0,3,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step75969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75970⟩, True.intro⟩, step75971⟩, True.intro⟩, step75972⟩, step75973⟩, True.intro⟩, step75974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15959 : Forces 13 101 8 [1,0,4,0,3,0,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step35767
  decide +kernel

theorem step7317 : Forces 13 101 7 [1,0,4,0,3,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step15953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15954⟩, True.intro⟩, step15955⟩, True.intro⟩, step15956⟩, step15957⟩, True.intro⟩, step15958⟩, step15959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2921 : Forces 13 101 6 [1,0,4,0,3,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step7310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7311⟩, True.intro⟩, step7312⟩, True.intro⟩, step7313⟩, step7314⟩, True.intro⟩, step7315⟩, step7316⟩, step7317⟩, True.intro⟩
  decide +kernel

end Pure13L101
