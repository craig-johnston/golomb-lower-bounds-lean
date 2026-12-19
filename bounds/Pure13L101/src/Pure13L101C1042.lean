import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7020 : Forces 13 101 7 [1,0,3,0,0,0,0,4,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f1483162882),(1,p 0x19316a324a504d13cd1083122082),(1,p 0x64c5a899294113cd14840e1882)] ?_
  decide +kernel

theorem step7021 : Forces 13 101 7 [1,6,3,0,0,0,0,4,0,5,0,2] [] Required := by
  refine priced 10002 [(313,p 0xc98b51931282a9a268c41852082902),(312,p 0xc98b51931282a8a268c41852082902),(625,p 0xc98b51529282289a58841842082102),(313,p 0x3262d45494a089e6922106),(1250,p 0xb5ac79a294a)] ?_
  decide +kernel

theorem step7022 : Forces 13 101 7 [1,0,3,6,0,0,0,4,0,5,0,2] [] Required := by
  refine priced 9998 [(339,p 0xc98b51931282eaa2414818a3162882),(169,p 0xc98b51931282a9a2394818a3162882),(678,p 0xc98b51529282289a314814a3122082),(255,p 0x64c5a8a94941144b14a4122082),(84,p 0xc98b51134b14a40e1882)] ?_
  decide +kernel

theorem step15226 : Forces 13 101 8 [1,0,3,0,6,0,0,4,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73290 : Forces 13 101 10 [1,7,3,0,6,0,0,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step73291 : Forces 13 101 10 [1,7,3,9,6,0,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step301459 : Forces 13 101 13 [1,7,3,0,6,9,0,4,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step301460 : Forces 13 101 13 [1,7,3,12,6,9,0,4,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step376106 : Forces 13 101 14 [1,7,3,0,6,9,12,4,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step376107 : Forces 13 101 14 [1,7,3,13,6,9,12,4,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step376108 : Forces 13 101 14 [1,7,3,0,6,9,12,4,13,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b48c5a068a41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step376109 : Forces 13 101 14 [1,7,3,0,6,9,12,4,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step301461 : Forces 13 101 13 [1,7,3,0,6,9,12,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step376106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376108⟩, True.intro⟩, step376109⟩, True.intro⟩
  decide +kernel

theorem step301462 : Forces 13 101 13 [1,7,3,0,6,9,0,4,12,5,0,2] [] Required := by
  refine priced 9998 [(526,p 0x19316a18b48c5a0a94730839478c41862083102),(263,p 0x19316a18b48c5a0a92730839468c41862083102),(1843,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step376110 : Forces 13 101 14 [1,7,3,0,6,9,0,4,0,5,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step376111 : Forces 13 101 14 [1,7,3,13,6,9,0,4,0,5,12,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step376112 : Forces 13 101 14 [1,7,3,0,6,9,13,4,0,5,12,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step376113 : Forces 13 101 14 [1,7,3,0,6,9,0,4,13,5,12,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step301463 : Forces 13 101 13 [1,7,3,0,6,9,0,4,0,5,12,2] [] Required := by
  refine splitGap ?_ step376110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376111⟩, True.intro⟩, True.intro⟩, step376112⟩, True.intro⟩, step376113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209153 : Forces 13 101 12 [1,7,3,0,6,9,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step301459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301460⟩, True.intro⟩, True.intro⟩, step301461⟩, True.intro⟩, step301462⟩, True.intro⟩, step301463⟩, True.intro⟩
  decide +kernel

theorem step132756 : Forces 13 101 11 [1,7,3,0,6,9,0,4,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step209153
  decide +kernel

theorem step73292 : Forces 13 101 10 [1,7,3,0,6,9,0,4,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step132756
  decide +kernel

theorem step73293 : Forces 13 101 10 [1,7,3,0,6,0,9,4,0,5,0,2] [] Required := by
  refine priced 9998 [(357,p 0x3262d464c4a0524e4c831468c41852082902),(714,p 0x3262d464a4a0524e44831468a41852082902),(358,p 0x62d625291a318a),(1071,p 0xc5ac318c)] ?_
  decide +kernel

theorem step73294 : Forces 13 101 10 [1,7,3,0,6,0,0,4,9,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step73295 : Forces 13 101 10 [1,7,3,0,6,0,0,4,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step34212 : Forces 13 101 9 [1,7,3,0,6,0,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step73290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73291⟩, True.intro⟩, step73292⟩, step73293⟩, True.intro⟩, step73294⟩, True.intro⟩, step73295⟩, True.intro⟩
  decide +kernel

theorem step15227 : Forces 13 101 8 [1,7,3,0,6,0,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step34212
  decide +kernel

theorem step15228 : Forces 13 101 8 [1,0,3,7,6,0,0,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step34213 : Forces 13 101 9 [1,0,3,0,6,7,0,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step132757 : Forces 13 101 11 [1,8,3,0,6,7,0,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step132758 : Forces 13 101 11 [1,8,3,10,6,7,0,4,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step132759 : Forces 13 101 11 [1,8,3,0,6,7,10,4,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x19316a326250312714930a49488e41872083902),(1618,p 0xc98b5152528162106),(147,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step132760 : Forces 13 101 11 [1,8,3,0,6,7,0,4,10,5,0,2] [] Required := by
  refine priced 10002 [(577,p 0x19316a18b48c5a0a92730839468c41862083102),(385,p 0x3262d444839858841842082102),(576,p 0x62d620e7122106),(770,p 0xc5ac41ce),(577,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step132761 : Forces 13 101 11 [1,8,3,0,6,7,0,4,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step73296 : Forces 13 101 10 [1,8,3,0,6,7,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step132757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132758⟩, True.intro⟩, True.intro⟩, step132759⟩, True.intro⟩, step132760⟩, True.intro⟩, step132761⟩, True.intro⟩
  decide +kernel

theorem step34214 : Forces 13 101 9 [1,8,3,0,6,7,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step73296
  decide +kernel

theorem step34215 : Forces 13 101 9 [1,0,3,8,6,7,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step34216 : Forces 13 101 9 [1,0,3,0,6,7,8,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34217 : Forces 13 101 9 [1,0,3,0,6,7,0,4,8,5,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step34218 : Forces 13 101 9 [1,0,3,0,6,7,0,4,0,5,8,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step15229 : Forces 13 101 8 [1,0,3,0,6,7,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step34213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34214⟩, True.intro⟩, step34215⟩, True.intro⟩, True.intro⟩, step34216⟩, True.intro⟩, step34217⟩, True.intro⟩, step34218⟩, True.intro⟩
  decide +kernel

theorem step34219 : Forces 13 101 9 [1,0,3,0,6,0,7,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34220 : Forces 13 101 9 [1,8,3,0,6,0,7,4,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step34221 : Forces 13 101 9 [1,0,3,8,6,0,7,4,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step34222 : Forces 13 101 9 [1,0,3,0,6,8,7,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34223 : Forces 13 101 9 [1,0,3,0,6,0,7,4,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step73297 : Forces 13 101 10 [1,0,3,0,6,0,7,4,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step73298 : Forces 13 101 10 [1,9,3,0,6,0,7,4,0,5,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73299 : Forces 13 101 10 [1,0,3,9,6,0,7,4,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step73300 : Forces 13 101 10 [1,0,3,0,6,9,7,4,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step73301 : Forces 13 101 10 [1,0,3,0,6,0,7,4,9,5,8,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step34224 : Forces 13 101 9 [1,0,3,0,6,0,7,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step73297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73298⟩, True.intro⟩, step73299⟩, True.intro⟩, step73300⟩, True.intro⟩, True.intro⟩, step73301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15230 : Forces 13 101 8 [1,0,3,0,6,0,7,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step34219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34220⟩, True.intro⟩, step34221⟩, True.intro⟩, step34222⟩, True.intro⟩, True.intro⟩, step34223⟩, True.intro⟩, step34224⟩, True.intro⟩
  decide +kernel

theorem step15231 : Forces 13 101 8 [1,0,3,0,6,0,0,4,7,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step34225 : Forces 13 101 9 [1,0,3,0,6,0,0,4,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step34226 : Forces 13 101 9 [1,8,3,0,6,0,0,4,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34227 : Forces 13 101 9 [1,0,3,8,6,0,0,4,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step34228 : Forces 13 101 9 [1,0,3,0,6,8,0,4,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step34229 : Forces 13 101 9 [1,0,3,0,6,0,8,4,0,5,7,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step34230 : Forces 13 101 9 [1,0,3,0,6,0,0,4,8,5,7,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step15232 : Forces 13 101 8 [1,0,3,0,6,0,0,4,0,5,7,2] [] Required := by
  refine splitGap ?_ step34225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34226⟩, True.intro⟩, step34227⟩, True.intro⟩, step34228⟩, step34229⟩, True.intro⟩, step34230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7023 : Forces 13 101 7 [1,0,3,0,6,0,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step15226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15227⟩, True.intro⟩, step15228⟩, True.intro⟩, step15229⟩, step15230⟩, True.intro⟩, step15231⟩, True.intro⟩, step15232⟩, True.intro⟩
  decide +kernel

theorem step15233 : Forces 13 101 8 [1,0,3,0,0,6,0,4,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step73302 : Forces 13 101 10 [1,7,3,0,0,6,0,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step73303 : Forces 13 101 10 [1,7,3,9,0,6,0,4,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step301464 : Forces 13 101 13 [1,7,3,0,9,6,0,4,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step301465 : Forces 13 101 13 [1,7,3,12,9,6,0,4,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step301466 : Forces 13 101 13 [1,7,3,0,9,6,12,4,0,5,0,2] [] Required := by
  refine priced 10000 [(333,p 0xc98b519312814938a49878c41862083102),(500,p 0x3262d454a4a058a41842082102),(1334,p 0xc98b5152528122106)] ?_
  decide +kernel

theorem step301467 : Forces 13 101 13 [1,7,3,0,9,6,0,4,12,5,0,2] [] Required := by
  refine priced 9998 [(526,p 0x19316a18b48c5a0a94730839478c41862083102),(263,p 0x19316a18b48c5a0a92730839468c41862083102),(1843,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step376114 : Forces 13 101 14 [1,7,3,0,9,6,0,4,0,5,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step376115 : Forces 13 101 14 [1,7,3,13,9,6,0,4,0,5,12,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step376116 : Forces 13 101 14 [1,7,3,0,9,6,13,4,0,5,12,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step376117 : Forces 13 101 14 [1,7,3,0,9,6,0,4,13,5,12,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step301468 : Forces 13 101 13 [1,7,3,0,9,6,0,4,0,5,12,2] [] Required := by
  refine splitGap ?_ step376114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376115⟩, True.intro⟩, True.intro⟩, step376116⟩, True.intro⟩, step376117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209154 : Forces 13 101 12 [1,7,3,0,9,6,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step301464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301465⟩, True.intro⟩, True.intro⟩, step301466⟩, True.intro⟩, step301467⟩, True.intro⟩, step301468⟩, True.intro⟩
  decide +kernel

theorem step132762 : Forces 13 101 11 [1,7,3,0,9,6,0,4,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step209154
  decide +kernel

theorem step73304 : Forces 13 101 10 [1,7,3,0,9,6,0,4,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step132762
  decide +kernel

theorem step73305 : Forces 13 101 10 [1,7,3,0,0,6,9,4,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025271e58841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step73306 : Forces 13 101 10 [1,7,3,0,0,6,0,4,9,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step73307 : Forces 13 101 10 [1,7,3,0,0,6,0,4,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step34231 : Forces 13 101 9 [1,7,3,0,0,6,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step73302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73303⟩, step73304⟩, True.intro⟩, step73305⟩, True.intro⟩, step73306⟩, True.intro⟩, step73307⟩, True.intro⟩
  decide +kernel

theorem step15234 : Forces 13 101 8 [1,7,3,0,0,6,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step34231
  decide +kernel

theorem step15235 : Forces 13 101 8 [1,0,3,7,0,6,0,4,0,5,0,2] [] Required := by
  refine priced 10004 [(156,p 0x64c5a8c98941528e62241481ca31a3082),(313,p 0x64c5a8c98941528e61e314818a3122082),(1094,p 0x64c5a8a94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step34232 : Forces 13 101 9 [1,0,3,0,7,6,0,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step132763 : Forces 13 101 11 [1,8,3,0,7,6,0,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step132764 : Forces 13 101 11 [1,8,3,10,7,6,0,4,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step132765 : Forces 13 101 11 [1,8,3,0,7,6,10,4,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x19316a326250312714930a49488e41872083902),(1618,p 0xc98b5152528162106),(147,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step132766 : Forces 13 101 11 [1,8,3,0,7,6,0,4,10,5,0,2] [] Required := by
  refine priced 10002 [(577,p 0x19316a18b48c5a0a92730839468c41862083102),(385,p 0x3262d444839858841842082102),(576,p 0x62d620e7122106),(770,p 0xc5ac41ce),(577,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step132767 : Forces 13 101 11 [1,8,3,0,7,6,0,4,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step73308 : Forces 13 101 10 [1,8,3,0,7,6,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step132763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132764⟩, True.intro⟩, True.intro⟩, step132765⟩, True.intro⟩, step132766⟩, True.intro⟩, step132767⟩, True.intro⟩
  decide +kernel

theorem step34233 : Forces 13 101 9 [1,8,3,0,7,6,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step73308
  decide +kernel

theorem step34234 : Forces 13 101 9 [1,0,3,8,7,6,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step34235 : Forces 13 101 9 [1,0,3,0,7,6,8,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34236 : Forces 13 101 9 [1,0,3,0,7,6,0,4,8,5,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step34237 : Forces 13 101 9 [1,0,3,0,7,6,0,4,0,5,8,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step15236 : Forces 13 101 8 [1,0,3,0,7,6,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step34232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34233⟩, True.intro⟩, step34234⟩, True.intro⟩, True.intro⟩, step34235⟩, True.intro⟩, step34236⟩, True.intro⟩, step34237⟩, True.intro⟩
  decide +kernel

theorem step15237 : Forces 13 101 8 [1,0,3,0,0,6,7,4,0,5,0,2] [] Required := by
  refine priced 10000 [(326,p 0x64c5a8c98940c49c624c55120831e3882),(435,p 0x19316a2a4a5034b10830e1882),(652,p 0x19316a2a4a5034910830e1882),(435,p 0x64c5a8992940d10840e1882)] ?_
  decide +kernel

theorem step15238 : Forces 13 101 8 [1,0,3,0,0,6,0,4,7,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step34238 : Forces 13 101 9 [1,0,3,0,0,6,0,4,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step34239 : Forces 13 101 9 [1,8,3,0,0,6,0,4,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34240 : Forces 13 101 9 [1,0,3,8,0,6,0,4,0,5,7,2] [] Required := by
  refine priced 10000 [(172,p 0xc98941930e622414820a31a3082),(345,p 0xc98941320e622314818a3122082),(345,p 0xc94941120e61e314818a3122082),(690,p 0x5494a0890730d14a4122082)] ?_
  decide +kernel

theorem step34241 : Forces 13 101 9 [1,0,3,0,8,6,0,4,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step34242 : Forces 13 101 9 [1,0,3,0,0,6,8,4,0,5,7,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step34243 : Forces 13 101 9 [1,0,3,0,0,6,0,4,8,5,7,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step15239 : Forces 13 101 8 [1,0,3,0,0,6,0,4,0,5,7,2] [] Required := by
  refine splitGap ?_ step34238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34239⟩, True.intro⟩, step34240⟩, step34241⟩, True.intro⟩, step34242⟩, True.intro⟩, step34243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7024 : Forces 13 101 7 [1,0,3,0,0,6,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step15233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15234⟩, True.intro⟩, step15235⟩, step15236⟩, True.intro⟩, step15237⟩, True.intro⟩, step15238⟩, True.intro⟩, step15239⟩, True.intro⟩
  decide +kernel

theorem step15240 : Forces 13 101 8 [1,0,3,0,0,0,6,4,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step15241 : Forces 13 101 8 [1,7,3,0,0,0,6,4,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step15242 : Forces 13 101 8 [1,0,3,7,0,0,6,4,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 10 ?_
  decide +kernel

theorem step34244 : Forces 13 101 9 [1,0,3,0,7,0,6,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34245 : Forces 13 101 9 [1,8,3,0,7,0,6,4,0,5,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262d454a4a0524e44831458a41842082102),(1111,p 0x325ad4)] ?_
  decide +kernel

theorem step34246 : Forces 13 101 9 [1,0,3,8,7,0,6,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step34247 : Forces 13 101 9 [1,0,3,0,7,8,6,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34248 : Forces 13 101 9 [1,0,3,0,7,0,6,4,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step34249 : Forces 13 101 9 [1,0,3,0,7,0,6,4,0,5,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step15243 : Forces 13 101 8 [1,0,3,0,7,0,6,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step34244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34245⟩, True.intro⟩, step34246⟩, True.intro⟩, step34247⟩, True.intro⟩, True.intro⟩, step34248⟩, True.intro⟩, step34249⟩, True.intro⟩
  decide +kernel

theorem step15244 : Forces 13 101 8 [1,0,3,0,0,7,6,4,0,5,0,2] [] Required := by
  refine priced 10000 [(326,p 0x64c5a8c98940c49c624c55120831e3882),(435,p 0x19316a2a4a5034b10830e1882),(652,p 0x19316a2a4a5034910830e1882),(435,p 0x64c5a8992940d10840e1882)] ?_
  decide +kernel

theorem step15245 : Forces 13 101 8 [1,0,3,0,0,0,6,4,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step34250 : Forces 13 101 9 [1,0,3,0,0,0,6,4,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step34251 : Forces 13 101 9 [1,8,3,0,0,0,6,4,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34252 : Forces 13 101 9 [1,0,3,8,0,0,6,4,0,5,7,2] [] Required := by
  refine priced 10003 [(385,p 0xc98940c49caa2414820a3162882),(577,p 0xa92940949c89e294814a3122082),(576,p 0xa92940949c896294814a3122082)] ?_
  decide +kernel

theorem step209155 : Forces 13 101 12 [1,0,3,0,8,0,6,4,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209156 : Forces 13 101 12 [1,11,3,0,8,0,6,4,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step209157 : Forces 13 101 12 [1,0,3,11,8,0,6,4,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step209158 : Forces 13 101 12 [1,0,3,0,8,11,6,4,0,5,7,2] [] Required := by
  refine priced 4 [(1,p 0x15252812938b14830e1882)] ?_
  decide +kernel

theorem step209159 : Forces 13 101 12 [1,0,3,0,8,0,6,4,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step132768 : Forces 13 101 11 [1,0,3,0,8,0,6,4,0,5,7,2] [] Required := by
  refine splitGap ?_ step209155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209156⟩, True.intro⟩, step209157⟩, True.intro⟩, step209158⟩, True.intro⟩, True.intro⟩, step209159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73309 : Forces 13 101 10 [1,0,3,0,8,0,6,4,0,5,7,2] [] Required := by
  refine advance 6 8 ?_ step132768
  decide +kernel

theorem step34253 : Forces 13 101 9 [1,0,3,0,8,0,6,4,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step73309
  decide +kernel

theorem step34254 : Forces 13 101 9 [1,0,3,0,0,8,6,4,0,5,7,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step34255 : Forces 13 101 9 [1,0,3,0,0,0,6,4,8,5,7,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step15246 : Forces 13 101 8 [1,0,3,0,0,0,6,4,0,5,7,2] [] Required := by
  refine splitGap ?_ step34250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34251⟩, True.intro⟩, step34252⟩, step34253⟩, step34254⟩, True.intro⟩, True.intro⟩, step34255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7025 : Forces 13 101 7 [1,0,3,0,0,0,6,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step15240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15241⟩, True.intro⟩, step15242⟩, step15243⟩, step15244⟩, True.intro⟩, True.intro⟩, step15245⟩, True.intro⟩, step15246⟩, True.intro⟩
  decide +kernel

theorem step7026 : Forces 13 101 7 [1,0,3,0,0,0,0,4,6,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0xc98b50c5a462d05d54d120831a3082),(104,p 0xc98b50c5a462d05d54cf1c831a3082),(48,p 0xc98b50c5a462d05d544f1c831a3082),(19,p 0xc98b50c5a462d05d144f1c83162882),(200,p 0xc98b50c5a462d05d144d1883162882),(200,p 0xc98b50c5a462d055144d1883162882),(19,p 0xc98b50c5a45ad055144d1883162882),(19,p 0xc98b50c5a45ad04513cd1483162882),(57,p 0xc98b50c5a45ad04513cb1483122082),(38,p 0x64c5a862d24513cb1483122082),(19,p 0x3262d445134b1483122082),(915,p 0x3262d444f34910830e1882)] ?_
  decide +kernel

theorem step15247 : Forces 13 101 8 [1,0,3,0,0,0,0,4,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step15248 : Forces 13 101 8 [1,7,3,0,0,0,0,4,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15249 : Forces 13 101 8 [1,0,3,7,0,0,0,4,0,5,6,2] [] Required := by
  refine priced 9999 [(138,p 0x19312832ba2414820a31a3082),(181,p 0x19312832aa2414820a3162882),(69,p 0x1931282689a314818a3162882),(293,p 0x1931282289a314814a3122082),(810,p 0x1525282289a294814a3122082)] ?_
  decide +kernel

theorem step73310 : Forces 13 101 10 [1,0,3,0,7,0,0,4,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73311 : Forces 13 101 10 [1,9,3,0,7,0,0,4,0,5,6,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73312 : Forces 13 101 10 [1,0,3,9,7,0,0,4,0,5,6,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step132769 : Forces 13 101 11 [1,0,3,0,7,9,0,4,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132770 : Forces 13 101 11 [1,10,3,0,7,9,0,4,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132771 : Forces 13 101 11 [1,0,3,10,7,9,0,4,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step132772 : Forces 13 101 11 [1,0,3,0,7,9,10,4,0,5,6,2] [] Required := by
  refine priced 10004 [(455,p 0x19312814938d1883122082),(909,p 0xa92940b14830e1882),(909,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step132773 : Forces 13 101 11 [1,0,3,0,7,9,0,4,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step73313 : Forces 13 101 10 [1,0,3,0,7,9,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step132769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132770⟩, True.intro⟩, step132771⟩, True.intro⟩, True.intro⟩, step132772⟩, True.intro⟩, step132773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73314 : Forces 13 101 10 [1,0,3,0,7,0,9,4,0,5,6,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step73315 : Forces 13 101 10 [1,0,3,0,7,0,0,4,9,5,6,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step34256 : Forces 13 101 9 [1,0,3,0,7,0,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step73310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73311⟩, True.intro⟩, step73312⟩, True.intro⟩, step73313⟩, step73314⟩, True.intro⟩, step73315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15250 : Forces 13 101 8 [1,0,3,0,7,0,0,4,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step34256
  decide +kernel

theorem step15251 : Forces 13 101 8 [1,0,3,0,0,7,0,4,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step15252 : Forces 13 101 8 [1,0,3,0,0,0,7,4,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step15253 : Forces 13 101 8 [1,0,3,0,0,0,0,4,7,5,6,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step7027 : Forces 13 101 7 [1,0,3,0,0,0,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step15247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15248⟩, True.intro⟩, step15249⟩, step15250⟩, step15251⟩, step15252⟩, True.intro⟩, step15253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2831 : Forces 13 101 6 [1,0,3,0,0,0,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step7020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7021⟩, True.intro⟩, step7022⟩, step7023⟩, step7024⟩, step7025⟩, True.intro⟩, step7026⟩, True.intro⟩, step7027⟩, True.intro⟩
  decide +kernel

theorem step7028 : Forces 13 101 7 [1,0,3,0,0,0,0,4,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step7029 : Forces 13 101 7 [1,6,3,0,0,0,0,4,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7030 : Forces 13 101 7 [1,0,3,6,0,0,0,4,0,0,5,2] [] Required := by
  refine priced 10000 [(127,p 0x65931282a9a241481ca3162882),(542,p 0x6593128268a2314818a3122082),(95,p 0x65525282689a314818a3122082),(765,p 0x65525282689a294814a3122082),(95,p 0x65525282289a294814a3122082),(32,p 0xa528318c),(96,p 0x318c)] ?_
  decide +kernel

end Pure13L101
