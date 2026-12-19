import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6881 : Forces 13 101 7 [1,0,3,0,4,0,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f1483162882),(1,p 0x19316a329a688e628d1083122082),(1,p 0x64c5a89a689e318a14840e1882)] ?_
  decide +kernel

theorem step6882 : Forces 13 101 7 [1,6,3,0,4,0,0,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51955544831468c41852082902),(2,p 0x316b2689e318c)] ?_
  decide +kernel

theorem step6883 : Forces 13 101 7 [1,0,3,6,4,0,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb29a6418a1cc4162882),(1,p 0x64c5a8ca69a2398a18c4122082),(1,p 0x3262d44d344f18c50e1882)] ?_
  decide +kernel

theorem step14874 : Forces 13 101 8 [1,0,3,0,4,6,0,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step14875 : Forces 13 101 8 [1,7,3,0,4,6,0,0,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step14876 : Forces 13 101 8 [1,0,3,7,4,6,0,0,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 10 ?_
  decide +kernel

theorem step14877 : Forces 13 101 8 [1,0,3,0,4,6,7,0,0,5,0,2] [] Required := by
  refine priced 10001 [(318,p 0x64c5a8cb2620e290614828f1c831e3882),(364,p 0x3262d4655250710830b14830e1882),(454,p 0x19316a2a990838b14830e1882),(182,p 0x19316a2a890838b14830e1882),(91,p 0x64c5a8aa2420e14840e1882),(364,p 0x64c5a89a2420e14840e1882),(91,p 0xc96b51321080e1882)] ?_
  decide +kernel

theorem step33789 : Forces 13 101 9 [1,0,3,0,4,6,0,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step33790 : Forces 13 101 9 [1,8,3,0,4,6,0,7,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464a4a0990730839468c41852082902),(1,p 0x18b5894a439ce),(2,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step33791 : Forces 13 101 9 [1,0,3,8,4,6,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step33792 : Forces 13 101 9 [1,0,3,0,4,6,8,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33793 : Forces 13 101 9 [1,0,3,0,4,6,0,7,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step33794 : Forces 13 101 9 [1,0,3,0,4,6,0,7,0,5,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step14878 : Forces 13 101 8 [1,0,3,0,4,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step33789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33790⟩, True.intro⟩, step33791⟩, True.intro⟩, True.intro⟩, step33792⟩, True.intro⟩, step33793⟩, True.intro⟩, step33794⟩, True.intro⟩
  decide +kernel

theorem step14879 : Forces 13 101 8 [1,0,3,0,4,6,0,0,7,5,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step14880 : Forces 13 101 8 [1,0,3,0,4,6,0,0,0,5,7,2] [] Required := by
  refine priced 40 [(1,p 0x1965320e610728d1883162882),(3,p 0x1955120e610728d18830e1882),(2,p 0x194d120e610728d18830e1882),(3,p 0x4d11ce70e1882)] ?_
  decide +kernel

theorem step6884 : Forces 13 101 7 [1,0,3,0,4,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step14874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14875⟩, True.intro⟩, step14876⟩, True.intro⟩, True.intro⟩, step14877⟩, step14878⟩, step14879⟩, True.intro⟩, step14880⟩, True.intro⟩
  decide +kernel

theorem step14881 : Forces 13 101 8 [1,0,3,0,4,0,6,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step14882 : Forces 13 101 8 [1,7,3,0,4,0,6,0,0,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8caa520e44831458a41852082902),(1429,p 0x19316a2a990838f1cc5162106)] ?_
  decide +kernel

theorem step14883 : Forces 13 101 8 [1,0,3,7,4,0,6,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4659250726418a1cc4162882),(1,p 0x3262d4653250722398a18c4122082),(1,p 0x19316a26990838f18c50e1882)] ?_
  decide +kernel

theorem step14884 : Forces 13 101 8 [1,0,3,0,4,7,6,0,0,5,0,2] [] Required := by
  refine priced 10001 [(318,p 0x64c5a8cb2620e290614828f1c831e3882),(364,p 0x3262d4655250710830b14830e1882),(454,p 0x19316a2a990838b14830e1882),(182,p 0x19316a2a890838b14830e1882),(91,p 0x64c5a8aa2420e14840e1882),(364,p 0x64c5a89a2420e14840e1882),(91,p 0xc96b51321080e1882)] ?_
  decide +kernel

theorem step33795 : Forces 13 101 9 [1,0,3,0,4,0,6,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step132394 : Forces 13 101 11 [1,8,3,0,4,0,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step132395 : Forces 13 101 11 [1,8,3,10,4,0,6,7,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step132396 : Forces 13 101 11 [1,8,3,0,4,10,6,7,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x19316a326250312714930a49488e41872083902),(1618,p 0xc98b5152528162106),(147,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step132397 : Forces 13 101 11 [1,8,3,0,4,0,6,7,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step132398 : Forces 13 101 11 [1,8,3,0,4,0,6,7,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72803 : Forces 13 101 10 [1,8,3,0,4,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step132394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132395⟩, True.intro⟩, step132396⟩, True.intro⟩, True.intro⟩, step132397⟩, True.intro⟩, step132398⟩, True.intro⟩
  decide +kernel

theorem step33796 : Forces 13 101 9 [1,8,3,0,4,0,6,7,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step72803
  decide +kernel

theorem step33797 : Forces 13 101 9 [1,0,3,8,4,0,6,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step33798 : Forces 13 101 9 [1,0,3,0,4,8,6,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33799 : Forces 13 101 9 [1,0,3,0,4,0,6,7,8,5,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step33800 : Forces 13 101 9 [1,0,3,0,4,0,6,7,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step14885 : Forces 13 101 8 [1,0,3,0,4,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step33795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33796⟩, True.intro⟩, step33797⟩, True.intro⟩, step33798⟩, True.intro⟩, True.intro⟩, step33799⟩, True.intro⟩, step33800⟩, True.intro⟩
  decide +kernel

theorem step14886 : Forces 13 101 8 [1,0,3,0,4,0,6,0,7,5,0,2] [] Required := by
  refine priced 10002 [(357,p 0x64c5a862d264c41ca94628f1c831a3082),(179,p 0x64c5a862d254941c78e628b1483162882),(357,p 0x64c5a862d254941c78e628b14830e1882),(536,p 0x64c5a862d24c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step33801 : Forces 13 101 9 [1,0,3,0,4,0,6,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step33802 : Forces 13 101 9 [1,8,3,0,4,0,6,0,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33803 : Forces 13 101 9 [1,0,3,8,4,0,6,0,0,5,7,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step33804 : Forces 13 101 9 [1,0,3,0,4,8,6,0,0,5,7,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step33805 : Forces 13 101 9 [1,0,3,0,4,0,6,8,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step33806 : Forces 13 101 9 [1,0,3,0,4,0,6,0,8,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step14887 : Forces 13 101 8 [1,0,3,0,4,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step33801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33802⟩, True.intro⟩, step33803⟩, True.intro⟩, step33804⟩, True.intro⟩, step33805⟩, step33806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6885 : Forces 13 101 7 [1,0,3,0,4,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step14881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14882⟩, True.intro⟩, step14883⟩, True.intro⟩, step14884⟩, True.intro⟩, step14885⟩, step14886⟩, True.intro⟩, step14887⟩, True.intro⟩
  decide +kernel

theorem step14888 : Forces 13 101 8 [1,0,3,0,4,0,0,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step72804 : Forces 13 101 10 [1,7,3,0,4,0,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step72805 : Forces 13 101 10 [1,7,3,9,4,0,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step72806 : Forces 13 101 10 [1,7,3,0,4,9,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(333,p 0x3262d464c4a0a92730939468c41852082902),(667,p 0x3262d464b4a0a90730839468c41852082902),(1333,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step301352 : Forces 13 101 13 [1,7,3,0,4,0,9,6,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step301353 : Forces 13 101 13 [1,7,3,12,4,0,9,6,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step375966 : Forces 13 101 14 [1,7,3,0,4,12,9,6,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step375967 : Forces 13 101 14 [1,7,3,13,4,12,9,6,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 27 ?_
  decide +kernel

theorem step375968 : Forces 13 101 14 [1,7,3,0,4,12,9,6,13,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b48c5a068a41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step375969 : Forces 13 101 14 [1,7,3,0,4,12,9,6,0,5,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step301354 : Forces 13 101 13 [1,7,3,0,4,12,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step375966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375968⟩, True.intro⟩, step375969⟩, True.intro⟩
  decide +kernel

theorem step301355 : Forces 13 101 13 [1,7,3,0,4,0,9,6,12,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step375970 : Forces 13 101 14 [1,7,3,0,4,0,9,6,0,5,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step375971 : Forces 13 101 14 [1,7,3,13,4,0,9,6,0,5,12,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step375972 : Forces 13 101 14 [1,7,3,0,4,13,9,6,0,5,12,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step375973 : Forces 13 101 14 [1,7,3,0,4,0,9,6,13,5,12,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step301356 : Forces 13 101 13 [1,7,3,0,4,0,9,6,0,5,12,2] [] Required := by
  refine splitGap ?_ step375970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375971⟩, True.intro⟩, step375972⟩, True.intro⟩, True.intro⟩, step375973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208876 : Forces 13 101 12 [1,7,3,0,4,0,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step301352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301353⟩, True.intro⟩, step301354⟩, True.intro⟩, True.intro⟩, step301355⟩, True.intro⟩, step301356⟩, True.intro⟩
  decide +kernel

theorem step132399 : Forces 13 101 11 [1,7,3,0,4,0,9,6,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step208876
  decide +kernel

theorem step72807 : Forces 13 101 10 [1,7,3,0,4,0,9,6,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step132399
  decide +kernel

theorem step72808 : Forces 13 101 10 [1,7,3,0,4,0,0,6,9,5,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step72809 : Forces 13 101 10 [1,7,3,0,4,0,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33807 : Forces 13 101 9 [1,7,3,0,4,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72805⟩, True.intro⟩, step72806⟩, step72807⟩, True.intro⟩, step72808⟩, True.intro⟩, step72809⟩, True.intro⟩
  decide +kernel

theorem step14889 : Forces 13 101 8 [1,7,3,0,4,0,0,6,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step33807
  decide +kernel

theorem step14890 : Forces 13 101 8 [1,0,3,7,4,0,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a09a6418a1cc4162882),(1,p 0x3262d46494a09a2398a18c4122082),(1,p 0x19316a264a5044f18c50e1882)] ?_
  decide +kernel

theorem step33808 : Forces 13 101 9 [1,0,3,0,4,7,0,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step33809 : Forces 13 101 9 [1,8,3,0,4,7,0,6,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step33810 : Forces 13 101 9 [1,0,3,8,4,7,0,6,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step33811 : Forces 13 101 9 [1,0,3,0,4,7,8,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33812 : Forces 13 101 9 [1,0,3,0,4,7,0,6,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step72810 : Forces 13 101 10 [1,0,3,0,4,7,0,6,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step72811 : Forces 13 101 10 [1,9,3,0,4,7,0,6,0,5,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step72812 : Forces 13 101 10 [1,0,3,9,4,7,0,6,0,5,8,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step72813 : Forces 13 101 10 [1,0,3,0,4,7,9,6,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step72814 : Forces 13 101 10 [1,0,3,0,4,7,0,6,9,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step33813 : Forces 13 101 9 [1,0,3,0,4,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step72810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72811⟩, True.intro⟩, step72812⟩, True.intro⟩, True.intro⟩, step72813⟩, True.intro⟩, step72814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14891 : Forces 13 101 8 [1,0,3,0,4,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step33808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33809⟩, True.intro⟩, step33810⟩, True.intro⟩, True.intro⟩, step33811⟩, True.intro⟩, step33812⟩, True.intro⟩, step33813⟩, True.intro⟩
  decide +kernel

theorem step33814 : Forces 13 101 9 [1,0,3,0,4,0,7,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step132400 : Forces 13 101 11 [1,8,3,0,4,0,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step132401 : Forces 13 101 11 [1,8,3,10,4,0,7,6,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step132402 : Forces 13 101 11 [1,8,3,0,4,10,7,6,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x19316a326250312714930a49488e41872083902),(1618,p 0xc98b5152528162106),(147,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step132403 : Forces 13 101 11 [1,8,3,0,4,0,7,6,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step132404 : Forces 13 101 11 [1,8,3,0,4,0,7,6,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72815 : Forces 13 101 10 [1,8,3,0,4,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step132400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132401⟩, True.intro⟩, step132402⟩, True.intro⟩, True.intro⟩, step132403⟩, True.intro⟩, step132404⟩, True.intro⟩
  decide +kernel

theorem step33815 : Forces 13 101 9 [1,8,3,0,4,0,7,6,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step72815
  decide +kernel

theorem step33816 : Forces 13 101 9 [1,0,3,8,4,0,7,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step33817 : Forces 13 101 9 [1,0,3,0,4,8,7,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33818 : Forces 13 101 9 [1,0,3,0,4,0,7,6,8,5,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step33819 : Forces 13 101 9 [1,0,3,0,4,0,7,6,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step14892 : Forces 13 101 8 [1,0,3,0,4,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step33814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33815⟩, True.intro⟩, step33816⟩, True.intro⟩, step33817⟩, True.intro⟩, True.intro⟩, step33818⟩, True.intro⟩, step33819⟩, True.intro⟩
  decide +kernel

theorem step14893 : Forces 13 101 8 [1,0,3,0,4,0,0,6,7,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step33820 : Forces 13 101 9 [1,0,3,0,4,0,0,6,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step33821 : Forces 13 101 9 [1,8,3,0,4,0,0,6,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33822 : Forces 13 101 9 [1,0,3,8,4,0,0,6,0,5,7,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step33823 : Forces 13 101 9 [1,0,3,0,4,8,0,6,0,5,7,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step33824 : Forces 13 101 9 [1,0,3,0,4,0,8,6,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step33825 : Forces 13 101 9 [1,0,3,0,4,0,0,6,8,5,7,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step14894 : Forces 13 101 8 [1,0,3,0,4,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step33820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33821⟩, True.intro⟩, step33822⟩, True.intro⟩, step33823⟩, step33824⟩, True.intro⟩, step33825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6886 : Forces 13 101 7 [1,0,3,0,4,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step14888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14889⟩, True.intro⟩, step14890⟩, True.intro⟩, step14891⟩, step14892⟩, True.intro⟩, step14893⟩, True.intro⟩, step14894⟩, True.intro⟩
  decide +kernel

theorem step6887 : Forces 13 101 7 [1,0,3,0,4,0,0,0,6,5,0,2] [] Required := by
  refine priced 10002 [(131,p 0xc98b50c5a4caea94628f1c831a3082),(185,p 0xc98b50c5a4caaa92628f1c831a3082),(703,p 0xc98b50c5a4aa678e628b1483122082),(453,p 0xc98b50c5a4aa278e628b10830e1882),(101,p 0x18b5933cf18c50e1882),(102,p 0x18b5913cd18c50e1882)] ?_
  decide +kernel

theorem step14895 : Forces 13 101 8 [1,0,3,0,4,0,0,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step14896 : Forces 13 101 8 [1,7,3,0,4,0,0,0,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step14897 : Forces 13 101 8 [1,0,3,7,4,0,0,0,0,5,6,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step14898 : Forces 13 101 8 [1,0,3,0,4,7,0,0,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step72816 : Forces 13 101 10 [1,0,3,0,4,0,7,0,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step72817 : Forces 13 101 10 [1,9,3,0,4,0,7,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step72818 : Forces 13 101 10 [1,0,3,9,4,0,7,0,0,5,6,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step72819 : Forces 13 101 10 [1,0,3,0,4,9,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step132405 : Forces 13 101 11 [1,0,3,0,4,0,7,9,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132406 : Forces 13 101 11 [1,10,3,0,4,0,7,9,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132407 : Forces 13 101 11 [1,0,3,10,4,0,7,9,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step132408 : Forces 13 101 11 [1,0,3,0,4,10,7,9,0,5,6,2] [] Required := by
  refine priced 8 [(1,p 0xc94940b14830e1882),(1,p 0x14948b14830e1882)] ?_
  decide +kernel

theorem step132409 : Forces 13 101 11 [1,0,3,0,4,0,7,9,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step72820 : Forces 13 101 10 [1,0,3,0,4,0,7,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step132405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132406⟩, True.intro⟩, step132407⟩, True.intro⟩, step132408⟩, True.intro⟩, True.intro⟩, step132409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72821 : Forces 13 101 10 [1,0,3,0,4,0,7,0,9,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step33826 : Forces 13 101 9 [1,0,3,0,4,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step72816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72817⟩, True.intro⟩, step72818⟩, True.intro⟩, step72819⟩, True.intro⟩, step72820⟩, step72821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14899 : Forces 13 101 8 [1,0,3,0,4,0,7,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step33826
  decide +kernel

theorem step72822 : Forces 13 101 10 [1,0,3,0,4,0,0,7,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step72823 : Forces 13 101 10 [1,9,3,0,4,0,0,7,0,5,6,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step72824 : Forces 13 101 10 [1,0,3,9,4,0,0,7,0,5,6,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step72825 : Forces 13 101 10 [1,0,3,0,4,9,0,7,0,5,6,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step132410 : Forces 13 101 11 [1,0,3,0,4,0,9,7,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132411 : Forces 13 101 11 [1,10,3,0,4,0,9,7,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132412 : Forces 13 101 11 [1,0,3,10,4,0,9,7,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step132413 : Forces 13 101 11 [1,0,3,0,4,10,9,7,0,5,6,2] [] Required := by
  refine priced 8 [(1,p 0xc94940b14830e1882),(1,p 0x14948b14830e1882)] ?_
  decide +kernel

theorem step132414 : Forces 13 101 11 [1,0,3,0,4,0,9,7,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step72826 : Forces 13 101 10 [1,0,3,0,4,0,9,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step132410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132411⟩, True.intro⟩, step132412⟩, True.intro⟩, step132413⟩, True.intro⟩, True.intro⟩, step132414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72827 : Forces 13 101 10 [1,0,3,0,4,0,0,7,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step33827 : Forces 13 101 9 [1,0,3,0,4,0,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step72822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72823⟩, True.intro⟩, step72824⟩, True.intro⟩, step72825⟩, step72826⟩, True.intro⟩, step72827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14900 : Forces 13 101 8 [1,0,3,0,4,0,0,7,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step33827
  decide +kernel

theorem step14901 : Forces 13 101 8 [1,0,3,0,4,0,0,0,7,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x9a278c628b14830e1882),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step6888 : Forces 13 101 7 [1,0,3,0,4,0,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step14895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14896⟩, True.intro⟩, step14897⟩, True.intro⟩, step14898⟩, step14899⟩, step14900⟩, step14901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2804 : Forces 13 101 6 [1,0,3,0,4,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step6881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6882⟩, True.intro⟩, step6883⟩, True.intro⟩, step6884⟩, step6885⟩, step6886⟩, step6887⟩, True.intro⟩, step6888⟩, True.intro⟩
  decide +kernel

theorem step6889 : Forces 13 101 7 [1,0,3,0,4,0,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step6890 : Forces 13 101 7 [1,6,3,0,4,0,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6891 : Forces 13 101 7 [1,0,3,6,4,0,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step33828 : Forces 13 101 9 [1,0,3,0,4,6,0,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step33829 : Forces 13 101 9 [1,8,3,0,4,6,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x32cb2990730839468c41862083102),(119,p 0xcaa89e39cc),(1905,p 0xaa689e39cc),(119,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step33830 : Forces 13 101 9 [1,0,3,8,4,6,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step72828 : Forces 13 101 10 [1,0,3,0,4,6,8,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step72829 : Forces 13 101 10 [1,9,3,0,4,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step72830 : Forces 13 101 10 [1,0,3,9,4,6,8,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step72831 : Forces 13 101 10 [1,0,3,0,4,6,8,9,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step208877 : Forces 13 101 12 [1,0,3,0,4,6,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step208878 : Forces 13 101 12 [1,11,3,0,4,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step208879 : Forces 13 101 12 [1,0,3,11,4,6,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step208880 : Forces 13 101 12 [1,0,3,0,4,6,8,11,9,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step208881 : Forces 13 101 12 [1,0,3,0,4,6,8,0,9,11,5,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step132415 : Forces 13 101 11 [1,0,3,0,4,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step208877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208878⟩, True.intro⟩, step208879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208880⟩, True.intro⟩, step208881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72832 : Forces 13 101 10 [1,0,3,0,4,6,8,0,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step132415
  decide +kernel

theorem step72833 : Forces 13 101 10 [1,0,3,0,4,6,8,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step33831 : Forces 13 101 9 [1,0,3,0,4,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72829⟩, True.intro⟩, step72830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72831⟩, step72832⟩, step72833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72834 : Forces 13 101 10 [1,0,3,0,4,6,0,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step72835 : Forces 13 101 10 [1,9,3,0,4,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step72836 : Forces 13 101 10 [1,0,3,9,4,6,0,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step72837 : Forces 13 101 10 [1,0,3,0,4,6,9,8,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step208882 : Forces 13 101 12 [1,0,3,0,4,6,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step208883 : Forces 13 101 12 [1,11,3,0,4,6,0,8,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step208884 : Forces 13 101 12 [1,0,3,11,4,6,0,8,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step208885 : Forces 13 101 12 [1,0,3,0,4,6,11,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step208886 : Forces 13 101 12 [1,0,3,0,4,6,0,8,9,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x1524e612728d1883162882)] ?_
  decide +kernel

theorem step132416 : Forces 13 101 11 [1,0,3,0,4,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step208882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208883⟩, True.intro⟩, step208884⟩, True.intro⟩, True.intro⟩, step208885⟩, True.intro⟩, True.intro⟩, step208886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72838 : Forces 13 101 10 [1,0,3,0,4,6,0,8,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step132416
  decide +kernel

theorem step208887 : Forces 13 101 12 [1,0,3,0,4,6,0,8,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step208888 : Forces 13 101 12 [1,11,3,0,4,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step208889 : Forces 13 101 12 [1,0,3,11,4,6,0,8,0,9,5,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step208890 : Forces 13 101 12 [1,0,3,0,4,6,11,8,0,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x19292812938d18830e1882),(1,p 0xa92940b14830e1882),(2,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step208891 : Forces 13 101 12 [1,0,3,0,4,6,0,8,11,9,5,2] [] Required := by
  refine priced 16 [(2,p 0x1320e610728d1883122082),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step132417 : Forces 13 101 11 [1,0,3,0,4,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step208887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208888⟩, True.intro⟩, step208889⟩, True.intro⟩, True.intro⟩, step208890⟩, True.intro⟩, step208891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72839 : Forces 13 101 10 [1,0,3,0,4,6,0,8,0,9,5,2] [] Required := by
  refine advance 4 6 ?_ step132417
  decide +kernel

theorem step33832 : Forces 13 101 9 [1,0,3,0,4,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step72834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72835⟩, True.intro⟩, step72836⟩, True.intro⟩, True.intro⟩, step72837⟩, True.intro⟩, step72838⟩, step72839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72840 : Forces 13 101 10 [1,0,3,0,4,6,0,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step72841 : Forces 13 101 10 [1,9,3,0,4,6,0,0,8,0,5,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step72842 : Forces 13 101 10 [1,0,3,9,4,6,0,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step208892 : Forces 13 101 12 [1,0,3,0,4,6,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step208893 : Forces 13 101 12 [1,11,3,0,4,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step208894 : Forces 13 101 12 [1,0,3,11,4,6,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step208895 : Forces 13 101 12 [1,0,3,0,4,6,9,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step208896 : Forces 13 101 12 [1,0,3,0,4,6,9,0,8,11,5,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step132418 : Forces 13 101 11 [1,0,3,0,4,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step208892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208893⟩, True.intro⟩, step208894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208895⟩, True.intro⟩, step208896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72843 : Forces 13 101 10 [1,0,3,0,4,6,9,0,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step132418
  decide +kernel

theorem step208897 : Forces 13 101 12 [1,0,3,0,4,6,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step208898 : Forces 13 101 12 [1,11,3,0,4,6,0,9,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step208899 : Forces 13 101 12 [1,0,3,11,4,6,0,9,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step208900 : Forces 13 101 12 [1,0,3,0,4,6,11,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step208901 : Forces 13 101 12 [1,0,3,0,4,6,0,9,8,11,5,2] [] Required := by
  refine priced 16 [(2,p 0x1320e610728d1883122082),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step132419 : Forces 13 101 11 [1,0,3,0,4,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step208897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208898⟩, True.intro⟩, step208899⟩, True.intro⟩, True.intro⟩, step208900⟩, True.intro⟩, True.intro⟩, step208901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72844 : Forces 13 101 10 [1,0,3,0,4,6,0,9,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step132419
  decide +kernel

theorem step72845 : Forces 13 101 10 [1,0,3,0,4,6,0,0,8,9,5,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step33833 : Forces 13 101 9 [1,0,3,0,4,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step72840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72841⟩, True.intro⟩, step72842⟩, True.intro⟩, True.intro⟩, step72843⟩, step72844⟩, True.intro⟩, step72845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72846 : Forces 13 101 10 [1,0,3,0,4,6,0,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step72847 : Forces 13 101 10 [1,9,3,0,4,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step72848 : Forces 13 101 10 [1,0,3,9,4,6,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step72849 : Forces 13 101 10 [1,0,3,0,4,6,9,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step208902 : Forces 13 101 12 [1,0,3,0,4,6,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step208903 : Forces 13 101 12 [1,11,3,0,4,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step208904 : Forces 13 101 12 [1,0,3,11,4,6,0,9,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step208905 : Forces 13 101 12 [1,0,3,0,4,6,11,9,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x19292812938d18830e1882),(1,p 0xa92940b14830e1882),(2,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step208906 : Forces 13 101 12 [1,0,3,0,4,6,0,9,11,8,5,2] [] Required := by
  refine priced 16 [(2,p 0x1320e610728d1883122082),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step132420 : Forces 13 101 11 [1,0,3,0,4,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step208902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208903⟩, True.intro⟩, step208904⟩, True.intro⟩, True.intro⟩, step208905⟩, True.intro⟩, step208906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72850 : Forces 13 101 10 [1,0,3,0,4,6,0,9,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step132420
  decide +kernel

theorem step72851 : Forces 13 101 10 [1,0,3,0,4,6,0,0,9,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step33834 : Forces 13 101 9 [1,0,3,0,4,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step72846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72847⟩, True.intro⟩, step72848⟩, True.intro⟩, True.intro⟩, step72849⟩, step72850⟩, step72851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14902 : Forces 13 101 8 [1,0,3,0,4,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step33828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33829⟩, True.intro⟩, step33830⟩, True.intro⟩, True.intro⟩, step33831⟩, step33832⟩, step33833⟩, step33834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6892 : Forces 13 101 7 [1,0,3,0,4,6,0,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step14902
  decide +kernel

end Pure13L101
