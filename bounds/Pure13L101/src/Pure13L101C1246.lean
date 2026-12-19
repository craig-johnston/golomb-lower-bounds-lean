import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7753 : Forces 13 101 7 [1,0,5,0,0,3,0,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f1483162882),(1,p 0x19316a329a641cc3cd1083122082),(1,p 0x64c5a89a688e730d14840e1882)] ?_
  decide +kernel

theorem step37384 : Forces 13 101 9 [1,6,5,0,0,3,0,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step37385 : Forces 13 101 9 [1,6,5,8,0,3,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(156,p 0x64c5a8caa990730f18a40c51862883142),(625,p 0xc98b51955320e61e3148),(157,p 0xc98b51955120e61e3148),(312,p 0xc98b51555120e61a3148),(625,p 0xc98b5154d120e61a3148),(156,p 0xc98b5154d11ce61a3148)] ?_
  decide +kernel

theorem step37386 : Forces 13 101 9 [1,6,5,0,8,3,0,0,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step37387 : Forces 13 101 9 [1,6,5,0,0,3,8,0,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step78724 : Forces 13 101 10 [1,6,5,0,0,3,0,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step78725 : Forces 13 101 10 [1,6,5,9,0,3,0,8,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78726 : Forces 13 101 10 [1,6,5,0,9,3,0,8,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step78727 : Forces 13 101 10 [1,6,5,0,0,3,9,8,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step78728 : Forces 13 101 10 [1,6,5,0,0,3,0,8,9,4,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0x3262d44473986922106),(1,p 0xc98b5111ce61a2108),(1,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step78729 : Forces 13 101 10 [1,6,5,0,0,3,0,8,0,4,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step37388 : Forces 13 101 9 [1,6,5,0,0,3,0,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step78724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78725⟩, step78726⟩, True.intro⟩, step78727⟩, True.intro⟩, step78728⟩, True.intro⟩, step78729⟩, True.intro⟩
  decide +kernel

theorem step37389 : Forces 13 101 9 [1,6,5,0,0,3,0,0,8,4,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step37390 : Forces 13 101 9 [1,6,5,0,0,3,0,0,0,4,8,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step16751 : Forces 13 101 8 [1,6,5,0,0,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step37384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37385⟩, step37386⟩, True.intro⟩, step37387⟩, step37388⟩, step37389⟩, True.intro⟩, step37390⟩, True.intro⟩
  decide +kernel

theorem step7754 : Forces 13 101 7 [1,6,5,0,0,3,0,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step16751
  decide +kernel

theorem step7755 : Forces 13 101 7 [1,0,5,6,0,3,0,0,0,4,0,2] [] Required := by
  refine priced 10002 [(185,p 0xc98b51965930e622414820a31a3082),(906,p 0xc98b51955120e61e314818a3122082),(205,p 0x64c5a8baa890730d14a4122082),(83,p 0x19316a2a8a241cc14a5122082),(164,p 0xc98b51545120e60e1882),(83,p 0xc98b51345120e60e1882)] ?_
  decide +kernel

theorem step16752 : Forces 13 101 8 [1,0,5,0,6,3,0,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step16753 : Forces 13 101 8 [1,7,5,0,6,3,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(444,p 0x64c5a8cb2a94730939478e41862083102),(334,p 0x64c5a8caa890730839468c41842082102),(1111,p 0x3262d45513c73982108),(1111,p 0x4210)] ?_
  decide +kernel

theorem step16754 : Forces 13 101 8 [1,0,5,7,6,3,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step16755 : Forces 13 101 8 [1,0,5,0,6,3,7,0,0,4,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step37391 : Forces 13 101 9 [1,0,5,0,6,3,0,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step37392 : Forces 13 101 9 [1,8,5,0,6,3,0,7,0,4,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step37393 : Forces 13 101 9 [1,0,5,8,6,3,0,7,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step37394 : Forces 13 101 9 [1,0,5,0,6,3,8,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step37395 : Forces 13 101 9 [1,0,5,0,6,3,0,7,8,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step37396 : Forces 13 101 9 [1,0,5,0,6,3,0,7,0,4,8,2] [] Required := by
  refine priced 10002 [(385,p 0xc94941120e610728d1883122082),(384,p 0xc94941120e610728d18830e1882),(769,p 0xc94941120e60e728d14830e1882),(770,p 0x25291e39cc10840e1882)] ?_
  decide +kernel

theorem step16756 : Forces 13 101 8 [1,0,5,0,6,3,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step37391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37392⟩, True.intro⟩, step37393⟩, True.intro⟩, True.intro⟩, step37394⟩, True.intro⟩, step37395⟩, True.intro⟩, step37396⟩, True.intro⟩
  decide +kernel

theorem step16757 : Forces 13 101 8 [1,0,5,0,6,3,0,0,7,4,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step16758 : Forces 13 101 8 [1,0,5,0,6,3,0,0,0,4,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7756 : Forces 13 101 7 [1,0,5,0,6,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step16752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16753⟩, True.intro⟩, step16754⟩, True.intro⟩, True.intro⟩, step16755⟩, step16756⟩, step16757⟩, True.intro⟩, step16758⟩, True.intro⟩
  decide +kernel

theorem step7757 : Forces 13 101 7 [1,0,5,0,0,3,6,0,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step16759 : Forces 13 101 8 [1,0,5,0,0,3,0,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step78730 : Forces 13 101 10 [1,7,5,0,0,3,0,6,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step78731 : Forces 13 101 10 [1,7,5,9,0,3,0,6,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78732 : Forces 13 101 10 [1,7,5,0,9,3,0,6,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step78733 : Forces 13 101 10 [1,7,5,0,0,3,9,6,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step78734 : Forces 13 101 10 [1,7,5,0,0,3,0,6,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step78735 : Forces 13 101 10 [1,7,5,0,0,3,0,6,0,4,9,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step37397 : Forces 13 101 9 [1,7,5,0,0,3,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step78730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78731⟩, step78732⟩, True.intro⟩, step78733⟩, True.intro⟩, step78734⟩, True.intro⟩, step78735⟩, True.intro⟩
  decide +kernel

theorem step16760 : Forces 13 101 8 [1,7,5,0,0,3,0,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step37397
  decide +kernel

theorem step16761 : Forces 13 101 8 [1,0,5,7,0,3,0,6,0,4,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step37398 : Forces 13 101 9 [1,0,5,0,7,3,0,6,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step216099 : Forces 13 101 12 [1,8,5,0,7,3,0,6,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step216100 : Forces 13 101 12 [1,8,5,11,7,3,0,6,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step216101 : Forces 13 101 12 [1,8,5,0,7,3,11,6,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step216102 : Forces 13 101 12 [1,8,5,0,7,3,0,6,11,4,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a18b48c5a0a94730839468c41862083102),(1,p 0xc98b51120e6122106),(1,p 0xc98b50f1ce6122106)] ?_
  decide +kernel

theorem step216103 : Forces 13 101 12 [1,8,5,0,7,3,0,6,0,4,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step139011 : Forces 13 101 11 [1,8,5,0,7,3,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step216099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216100⟩, True.intro⟩, True.intro⟩, step216101⟩, True.intro⟩, step216102⟩, True.intro⟩, step216103⟩, True.intro⟩
  decide +kernel

theorem step78736 : Forces 13 101 10 [1,8,5,0,7,3,0,6,0,4,0,2] [] Required := by
  refine advance 4 6 ?_ step139011
  decide +kernel

theorem step37399 : Forces 13 101 9 [1,8,5,0,7,3,0,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step78736
  decide +kernel

theorem step37400 : Forces 13 101 9 [1,0,5,8,7,3,0,6,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step37401 : Forces 13 101 9 [1,0,5,0,7,3,8,6,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step37402 : Forces 13 101 9 [1,0,5,0,7,3,0,6,8,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step37403 : Forces 13 101 9 [1,0,5,0,7,3,0,6,0,4,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16762 : Forces 13 101 8 [1,0,5,0,7,3,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step37398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37399⟩, True.intro⟩, step37400⟩, True.intro⟩, True.intro⟩, step37401⟩, True.intro⟩, step37402⟩, True.intro⟩, step37403⟩, True.intro⟩
  decide +kernel

theorem step16763 : Forces 13 101 8 [1,0,5,0,0,3,7,6,0,4,0,2] [] Required := by
  refine priced 10005 [(323,p 0x64c5a8c98940c49c624c55120831e3882),(161,p 0x64c5a8c98940a49c524c44f1883162882),(564,p 0x19316a2a525034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step16764 : Forces 13 101 8 [1,0,5,0,0,3,0,6,7,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step37404 : Forces 13 101 9 [1,0,5,0,0,3,0,6,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step37405 : Forces 13 101 9 [1,8,5,0,0,3,0,6,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37406 : Forces 13 101 9 [1,0,5,8,0,3,0,6,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step37407 : Forces 13 101 9 [1,0,5,0,8,3,0,6,0,4,7,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step37408 : Forces 13 101 9 [1,0,5,0,0,3,8,6,0,4,7,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step37409 : Forces 13 101 9 [1,0,5,0,0,3,0,6,8,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step16765 : Forces 13 101 8 [1,0,5,0,0,3,0,6,0,4,7,2] [] Required := by
  refine splitGap ?_ step37404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37405⟩, True.intro⟩, step37406⟩, step37407⟩, True.intro⟩, step37408⟩, True.intro⟩, step37409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7758 : Forces 13 101 7 [1,0,5,0,0,3,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step16759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16760⟩, True.intro⟩, step16761⟩, step16762⟩, True.intro⟩, step16763⟩, True.intro⟩, step16764⟩, True.intro⟩, step16765⟩, True.intro⟩
  decide +kernel

theorem step7759 : Forces 13 101 7 [1,0,5,0,0,3,0,0,6,4,0,2] [] Required := by
  refine priced 10001 [(137,p 0xc98b50c5a4cae51cc54f1c831a3082),(411,p 0xc98b50c5a4aaa49cc44d1883122082),(342,p 0xc98b50c5a4aa641cc3cd1883122082),(69,p 0xc98b50c5a4aa239cc3c910830e1882),(959,p 0x64c5a899e39cc34910830e1882)] ?_
  decide +kernel

theorem step16766 : Forces 13 101 8 [1,0,5,0,0,3,0,0,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step16767 : Forces 13 101 8 [1,7,5,0,0,3,0,0,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16768 : Forces 13 101 8 [1,0,5,7,0,3,0,0,0,4,6,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step16769 : Forces 13 101 8 [1,0,5,0,7,3,0,0,0,4,6,2] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step16770 : Forces 13 101 8 [1,0,5,0,0,3,7,0,0,4,6,2] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step16771 : Forces 13 101 8 [1,0,5,0,0,3,0,7,0,4,6,2] [] Required := by
  refine priced 10 [(1,p 0x1931282241cc44d1883122082),(1,p 0x29292241cc34910830e1882)] ?_
  decide +kernel

theorem step16772 : Forces 13 101 8 [1,0,5,0,0,3,0,0,7,4,6,2] [] Required := by
  refine priced 10001 [(463,p 0xca649cc3cd1883122082),(93,p 0xaa641cc3cd1883122082),(463,p 0xaa641cc3cd18830e1882),(92,p 0xa9e39cc3cd18830e1882),(1111,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step7760 : Forces 13 101 7 [1,0,5,0,0,3,0,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step16766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16767⟩, True.intro⟩, step16768⟩, step16769⟩, True.intro⟩, step16770⟩, step16771⟩, step16772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3036 : Forces 13 101 6 [1,0,5,0,0,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step7753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7754⟩, True.intro⟩, step7755⟩, step7756⟩, True.intro⟩, step7757⟩, step7758⟩, step7759⟩, True.intro⟩, step7760⟩, True.intro⟩
  decide +kernel

end Pure13L101
