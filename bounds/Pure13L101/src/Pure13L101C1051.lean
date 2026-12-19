import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7092 : Forces 13 101 7 [1,0,3,0,0,0,0,5,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f1483162882),(1,p 0x19316a324a504d13cd1083122082),(1,p 0x64c5a899294113cd14840e1882)] ?_
  decide +kernel

theorem step7093 : Forces 13 101 7 [1,6,3,0,0,0,0,5,0,4,0,2] [] Required := by
  refine priced 10002 [(313,p 0xc98b51931282a9a268c41852082902),(312,p 0xc98b51931282a8a268c41852082902),(625,p 0xc98b51529282289a58841842082102),(313,p 0x3262d45494a089e6922106),(1250,p 0xb5ac79a294a)] ?_
  decide +kernel

theorem step7094 : Forces 13 101 7 [1,0,3,6,0,0,0,5,0,4,0,2] [] Required := by
  refine priced 9998 [(339,p 0xc98b51931282eaa2414818a3162882),(169,p 0xc98b51931282a9a2394818a3162882),(678,p 0xc98b51529282289a314814a3122082),(255,p 0x64c5a8a94941144b14a4122082),(84,p 0xc98b51134b14a40e1882)] ?_
  decide +kernel

theorem step15389 : Forces 13 101 8 [1,0,3,0,6,0,0,5,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73541 : Forces 13 101 10 [1,7,3,0,6,0,0,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step73542 : Forces 13 101 10 [1,7,3,9,6,0,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step301524 : Forces 13 101 13 [1,7,3,0,6,9,0,5,0,4,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step301525 : Forces 13 101 13 [1,7,3,12,6,9,0,5,0,4,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step376195 : Forces 13 101 14 [1,7,3,0,6,9,12,5,0,4,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step376196 : Forces 13 101 14 [1,7,3,13,6,9,12,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c),(1,p 0x3262d46494a04a4e),(1,p 0x19316a264a50)] ?_
  decide +kernel

theorem step376197 : Forces 13 101 14 [1,7,3,0,6,9,12,5,13,4,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step376198 : Forces 13 101 14 [1,7,3,0,6,9,12,5,0,4,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step301526 : Forces 13 101 13 [1,7,3,0,6,9,12,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step376195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376197⟩, True.intro⟩, step376198⟩, True.intro⟩
  decide +kernel

theorem step301527 : Forces 13 101 13 [1,7,3,0,6,9,0,5,12,4,0,2] [] Required := by
  refine priced 9998 [(526,p 0x19316a18b48c5a0a94730839478c41862083102),(263,p 0x19316a18b48c5a0a92730839468c41862083102),(1843,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step376199 : Forces 13 101 14 [1,7,3,0,6,9,0,5,0,4,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step376200 : Forces 13 101 14 [1,7,3,13,6,9,0,5,0,4,12,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step376201 : Forces 13 101 14 [1,7,3,0,6,9,13,5,0,4,12,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step376202 : Forces 13 101 14 [1,7,3,0,6,9,0,5,13,4,12,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step301528 : Forces 13 101 13 [1,7,3,0,6,9,0,5,0,4,12,2] [] Required := by
  refine splitGap ?_ step376199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376200⟩, True.intro⟩, True.intro⟩, step376201⟩, True.intro⟩, step376202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209261 : Forces 13 101 12 [1,7,3,0,6,9,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step301524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301525⟩, True.intro⟩, True.intro⟩, step301526⟩, True.intro⟩, step301527⟩, True.intro⟩, step301528⟩, True.intro⟩
  decide +kernel

theorem step132947 : Forces 13 101 11 [1,7,3,0,6,9,0,5,0,4,0,2] [] Required := by
  refine advance 0 3 ?_ step209261
  decide +kernel

theorem step73543 : Forces 13 101 10 [1,7,3,0,6,9,0,5,0,4,0,2] [] Required := by
  refine advance 1 3 ?_ step132947
  decide +kernel

theorem step301529 : Forces 13 101 13 [1,7,3,0,6,0,9,5,0,4,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step301530 : Forces 13 101 13 [1,7,3,12,6,0,9,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step376203 : Forces 13 101 14 [1,7,3,0,6,12,9,5,0,4,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step376204 : Forces 13 101 14 [1,7,3,13,6,12,9,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c),(1,p 0x3262d46494a04a4e),(1,p 0x19316a264a50)] ?_
  decide +kernel

theorem step376205 : Forces 13 101 14 [1,7,3,0,6,12,9,5,13,4,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step446476 : Forces 13 101 17 [1,7,3,0,6,12,9,5,0,4,13,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446477 : Forces 13 101 17 [1,7,3,16,6,12,9,5,0,4,13,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step446478 : Forces 13 101 17 [1,7,3,0,6,12,9,5,16,4,13,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step438233 : Forces 13 101 16 [1,7,3,0,6,12,9,5,0,4,13,2] [] Required := by
  refine splitGap ?_ step446476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417562 : Forces 13 101 15 [1,7,3,0,6,12,9,5,0,4,13,2] [] Required := by
  refine advance 10 12 ?_ step438233
  decide +kernel

theorem step376206 : Forces 13 101 14 [1,7,3,0,6,12,9,5,0,4,13,2] [] Required := by
  refine advance 6 8 ?_ step417562
  decide +kernel

theorem step301531 : Forces 13 101 13 [1,7,3,0,6,12,9,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step376203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376205⟩, True.intro⟩, step376206⟩, True.intro⟩
  decide +kernel

theorem step301532 : Forces 13 101 13 [1,7,3,0,6,0,9,5,12,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step301533 : Forces 13 101 13 [1,7,3,0,6,0,9,5,0,4,12,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step209262 : Forces 13 101 12 [1,7,3,0,6,0,9,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step301529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301530⟩, True.intro⟩, step301531⟩, True.intro⟩, True.intro⟩, step301532⟩, True.intro⟩, step301533⟩, True.intro⟩
  decide +kernel

theorem step132948 : Forces 13 101 11 [1,7,3,0,6,0,9,5,0,4,0,2] [] Required := by
  refine advance 0 3 ?_ step209262
  decide +kernel

theorem step73544 : Forces 13 101 10 [1,7,3,0,6,0,9,5,0,4,0,2] [] Required := by
  refine advance 1 3 ?_ step132948
  decide +kernel

theorem step73545 : Forces 13 101 10 [1,7,3,0,6,0,0,5,9,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step73546 : Forces 13 101 10 [1,7,3,0,6,0,0,5,0,4,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step34434 : Forces 13 101 9 [1,7,3,0,6,0,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step73541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73542⟩, True.intro⟩, step73543⟩, step73544⟩, True.intro⟩, step73545⟩, True.intro⟩, step73546⟩, True.intro⟩
  decide +kernel

theorem step15390 : Forces 13 101 8 [1,7,3,0,6,0,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step34434
  decide +kernel

theorem step15391 : Forces 13 101 8 [1,0,3,7,6,0,0,5,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step34435 : Forces 13 101 9 [1,0,3,0,6,7,0,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step132949 : Forces 13 101 11 [1,8,3,0,6,7,0,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step132950 : Forces 13 101 11 [1,8,3,10,6,7,0,5,0,4,0,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step132951 : Forces 13 101 11 [1,8,3,0,6,7,10,5,0,4,0,2] [] Required := by
  refine priced 10000 [(294,p 0x19316a326250312714930a49488e41872083902),(1618,p 0xc98b5152528162106),(147,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step132952 : Forces 13 101 11 [1,8,3,0,6,7,0,5,10,4,0,2] [] Required := by
  refine priced 10002 [(577,p 0x19316a18b48c5a0a92730839468c41862083102),(385,p 0x3262d444839858841842082102),(576,p 0x62d620e7122106),(770,p 0xc5ac41ce),(577,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step132953 : Forces 13 101 11 [1,8,3,0,6,7,0,5,0,4,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step73547 : Forces 13 101 10 [1,8,3,0,6,7,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step132949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132950⟩, True.intro⟩, True.intro⟩, step132951⟩, True.intro⟩, step132952⟩, True.intro⟩, step132953⟩, True.intro⟩
  decide +kernel

theorem step34436 : Forces 13 101 9 [1,8,3,0,6,7,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step73547
  decide +kernel

theorem step34437 : Forces 13 101 9 [1,0,3,8,6,7,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step34438 : Forces 13 101 9 [1,0,3,0,6,7,8,5,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step34439 : Forces 13 101 9 [1,0,3,0,6,7,0,5,8,4,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step73548 : Forces 13 101 10 [1,0,3,0,6,7,0,5,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step73549 : Forces 13 101 10 [1,9,3,0,6,7,0,5,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73550 : Forces 13 101 10 [1,0,3,9,6,7,0,5,0,4,8,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step73551 : Forces 13 101 10 [1,0,3,0,6,7,9,5,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step73552 : Forces 13 101 10 [1,0,3,0,6,7,0,5,9,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step34440 : Forces 13 101 9 [1,0,3,0,6,7,0,5,0,4,8,2] [] Required := by
  refine splitGap ?_ step73548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73549⟩, True.intro⟩, step73550⟩, True.intro⟩, True.intro⟩, step73551⟩, True.intro⟩, step73552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15392 : Forces 13 101 8 [1,0,3,0,6,7,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step34435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34436⟩, True.intro⟩, step34437⟩, True.intro⟩, True.intro⟩, step34438⟩, True.intro⟩, step34439⟩, True.intro⟩, step34440⟩, True.intro⟩
  decide +kernel

theorem step34441 : Forces 13 101 9 [1,0,3,0,6,0,7,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34442 : Forces 13 101 9 [1,8,3,0,6,0,7,5,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step34443 : Forces 13 101 9 [1,0,3,8,6,0,7,5,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step34444 : Forces 13 101 9 [1,0,3,0,6,8,7,5,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34445 : Forces 13 101 9 [1,0,3,0,6,0,7,5,8,4,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step34446 : Forces 13 101 9 [1,0,3,0,6,0,7,5,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step15393 : Forces 13 101 8 [1,0,3,0,6,0,7,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step34441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34442⟩, True.intro⟩, step34443⟩, True.intro⟩, step34444⟩, True.intro⟩, True.intro⟩, step34445⟩, True.intro⟩, step34446⟩, True.intro⟩
  decide +kernel

theorem step15394 : Forces 13 101 8 [1,0,3,0,6,0,0,5,7,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step34447 : Forces 13 101 9 [1,0,3,0,6,0,0,5,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step34448 : Forces 13 101 9 [1,8,3,0,6,0,0,5,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34449 : Forces 13 101 9 [1,0,3,8,6,0,0,5,0,4,7,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step132954 : Forces 13 101 11 [1,0,3,0,6,8,0,5,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132955 : Forces 13 101 11 [1,10,3,0,6,8,0,5,0,4,7,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132956 : Forces 13 101 11 [1,0,3,10,6,8,0,5,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step132957 : Forces 13 101 11 [1,0,3,0,6,8,10,5,0,4,7,2] [] Required := by
  refine priced 10004 [(455,p 0x19312814938d1883122082),(909,p 0xa92940b14830e1882),(909,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step132958 : Forces 13 101 11 [1,0,3,0,6,8,0,5,10,4,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step73553 : Forces 13 101 10 [1,0,3,0,6,8,0,5,0,4,7,2] [] Required := by
  refine splitGap ?_ step132954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132955⟩, True.intro⟩, step132956⟩, True.intro⟩, True.intro⟩, step132957⟩, True.intro⟩, step132958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34450 : Forces 13 101 9 [1,0,3,0,6,8,0,5,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step73553
  decide +kernel

theorem step34451 : Forces 13 101 9 [1,0,3,0,6,0,8,5,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step34452 : Forces 13 101 9 [1,0,3,0,6,0,0,5,8,4,7,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step15395 : Forces 13 101 8 [1,0,3,0,6,0,0,5,0,4,7,2] [] Required := by
  refine splitGap ?_ step34447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34448⟩, True.intro⟩, step34449⟩, True.intro⟩, step34450⟩, step34451⟩, True.intro⟩, step34452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7095 : Forces 13 101 7 [1,0,3,0,6,0,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step15389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15390⟩, True.intro⟩, step15391⟩, True.intro⟩, step15392⟩, step15393⟩, True.intro⟩, step15394⟩, True.intro⟩, step15395⟩, True.intro⟩
  decide +kernel

theorem step15396 : Forces 13 101 8 [1,0,3,0,0,6,0,5,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step15397 : Forces 13 101 8 [1,7,3,0,0,6,0,5,0,4,0,2] [] Required := by
  refine priced 10001 [(417,p 0x64c5a8c98941524e62268c41862083102),(416,p 0x64c5a8a94941120e61e58a41842082102),(417,p 0x19316a2a4a504483986922106),(833,p 0x19316a2a4a504473986922106),(417,p 0x294a)] ?_
  decide +kernel

theorem step15398 : Forces 13 101 8 [1,0,3,7,0,6,0,5,0,4,0,2] [] Required := by
  refine priced 10004 [(156,p 0x64c5a8c98941528e62241481ca31a3082),(313,p 0x64c5a8c98941528e61e314818a3122082),(1094,p 0x64c5a8a94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step34453 : Forces 13 101 9 [1,0,3,0,7,6,0,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step132959 : Forces 13 101 11 [1,8,3,0,7,6,0,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step132960 : Forces 13 101 11 [1,8,3,10,7,6,0,5,0,4,0,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step132961 : Forces 13 101 11 [1,8,3,0,7,6,10,5,0,4,0,2] [] Required := by
  refine priced 10000 [(294,p 0x19316a326250312714930a49488e41872083902),(1618,p 0xc98b5152528162106),(147,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step132962 : Forces 13 101 11 [1,8,3,0,7,6,0,5,10,4,0,2] [] Required := by
  refine priced 10002 [(577,p 0x19316a18b48c5a0a92730839468c41862083102),(385,p 0x3262d444839858841842082102),(576,p 0x62d620e7122106),(770,p 0xc5ac41ce),(577,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step132963 : Forces 13 101 11 [1,8,3,0,7,6,0,5,0,4,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step73554 : Forces 13 101 10 [1,8,3,0,7,6,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step132959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132960⟩, True.intro⟩, True.intro⟩, step132961⟩, True.intro⟩, step132962⟩, True.intro⟩, step132963⟩, True.intro⟩
  decide +kernel

theorem step34454 : Forces 13 101 9 [1,8,3,0,7,6,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step73554
  decide +kernel

theorem step34455 : Forces 13 101 9 [1,0,3,8,7,6,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step34456 : Forces 13 101 9 [1,0,3,0,7,6,8,5,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step34457 : Forces 13 101 9 [1,0,3,0,7,6,0,5,8,4,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step73555 : Forces 13 101 10 [1,0,3,0,7,6,0,5,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step73556 : Forces 13 101 10 [1,9,3,0,7,6,0,5,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73557 : Forces 13 101 10 [1,0,3,9,7,6,0,5,0,4,8,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step73558 : Forces 13 101 10 [1,0,3,0,7,6,9,5,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step73559 : Forces 13 101 10 [1,0,3,0,7,6,0,5,9,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step34458 : Forces 13 101 9 [1,0,3,0,7,6,0,5,0,4,8,2] [] Required := by
  refine splitGap ?_ step73555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73556⟩, True.intro⟩, step73557⟩, True.intro⟩, True.intro⟩, step73558⟩, True.intro⟩, step73559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15399 : Forces 13 101 8 [1,0,3,0,7,6,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step34453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34454⟩, True.intro⟩, step34455⟩, True.intro⟩, True.intro⟩, step34456⟩, True.intro⟩, step34457⟩, True.intro⟩, step34458⟩, True.intro⟩
  decide +kernel

theorem step15400 : Forces 13 101 8 [1,0,3,0,0,6,7,5,0,4,0,2] [] Required := by
  refine priced 10005 [(323,p 0x64c5a8c98940c49c624c55120831e3882),(161,p 0x64c5a8c98940a49c524c44f1883162882),(564,p 0x19316a2a525034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step15401 : Forces 13 101 8 [1,0,3,0,0,6,0,5,7,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step15402 : Forces 13 101 8 [1,0,3,0,0,6,0,5,0,4,7,2] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step7096 : Forces 13 101 7 [1,0,3,0,0,6,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step15396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15397⟩, True.intro⟩, step15398⟩, step15399⟩, True.intro⟩, step15400⟩, True.intro⟩, step15401⟩, True.intro⟩, step15402⟩, True.intro⟩
  decide +kernel

theorem step15403 : Forces 13 101 8 [1,0,3,0,0,0,6,5,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step15404 : Forces 13 101 8 [1,7,3,0,0,0,6,5,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step15405 : Forces 13 101 8 [1,0,3,7,0,0,6,5,0,4,0,2] [] Required := by
  refine priced 10002 [(189,p 0x64c5a8c98940c49cca241481ca3162882),(283,p 0x64c5a8c98940c49c8a239481ca3162882),(94,p 0x64c5a8c94940a49c89a294814a3122082),(943,p 0x3262d45494a089a294814a3122082),(189,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step34459 : Forces 13 101 9 [1,0,3,0,7,0,6,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34460 : Forces 13 101 9 [1,8,3,0,7,0,6,5,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step34461 : Forces 13 101 9 [1,0,3,8,7,0,6,5,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step34462 : Forces 13 101 9 [1,0,3,0,7,8,6,5,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34463 : Forces 13 101 9 [1,0,3,0,7,0,6,5,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step73560 : Forces 13 101 10 [1,0,3,0,7,0,6,5,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step73561 : Forces 13 101 10 [1,9,3,0,7,0,6,5,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73562 : Forces 13 101 10 [1,0,3,9,7,0,6,5,0,4,8,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step73563 : Forces 13 101 10 [1,0,3,0,7,9,6,5,0,4,8,2] [] Required := by
  refine priced 10003 [(333,p 0x32625031271493112083162882),(334,p 0x3262502d2712930d1883122082),(1333,p 0x12948910830e1882)] ?_
  decide +kernel

theorem step73564 : Forces 13 101 10 [1,0,3,0,7,0,6,5,9,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step34464 : Forces 13 101 9 [1,0,3,0,7,0,6,5,0,4,8,2] [] Required := by
  refine splitGap ?_ step73560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73561⟩, True.intro⟩, step73562⟩, True.intro⟩, step73563⟩, True.intro⟩, True.intro⟩, step73564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15406 : Forces 13 101 8 [1,0,3,0,7,0,6,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step34459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34460⟩, True.intro⟩, step34461⟩, True.intro⟩, step34462⟩, True.intro⟩, True.intro⟩, step34463⟩, True.intro⟩, step34464⟩, True.intro⟩
  decide +kernel

theorem step15407 : Forces 13 101 8 [1,0,3,0,0,7,6,5,0,4,0,2] [] Required := by
  refine priced 10005 [(323,p 0x64c5a8c98940c49c624c55120831e3882),(161,p 0x64c5a8c98940a49c524c44f1883162882),(564,p 0x19316a2a525034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step15408 : Forces 13 101 8 [1,0,3,0,0,0,6,5,7,4,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step15409 : Forces 13 101 8 [1,0,3,0,0,0,6,5,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step7097 : Forces 13 101 7 [1,0,3,0,0,0,6,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step15403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15404⟩, True.intro⟩, step15405⟩, step15406⟩, step15407⟩, True.intro⟩, True.intro⟩, step15408⟩, True.intro⟩, step15409⟩, True.intro⟩
  decide +kernel

theorem step7098 : Forces 13 101 7 [1,0,3,0,0,0,0,5,6,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f1483162882),(1,p 0x64c5a862d24d13cd1083122082),(1,p 0xc98b5113cd14840e1882)] ?_
  decide +kernel

theorem step15410 : Forces 13 101 8 [1,0,3,0,0,0,0,5,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step15411 : Forces 13 101 8 [1,7,3,0,0,0,0,5,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15412 : Forces 13 101 8 [1,0,3,7,0,0,0,5,0,4,6,2] [] Required := by
  refine collision 2 4 9 11 10 ?_
  decide +kernel

theorem step73565 : Forces 13 101 10 [1,0,3,0,7,0,0,5,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73566 : Forces 13 101 10 [1,9,3,0,7,0,0,5,0,4,6,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step73567 : Forces 13 101 10 [1,0,3,9,7,0,0,5,0,4,6,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step209263 : Forces 13 101 12 [1,0,3,0,7,9,0,5,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step209264 : Forces 13 101 12 [1,11,3,0,7,9,0,5,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step209265 : Forces 13 101 12 [1,0,3,11,7,9,0,5,0,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step209266 : Forces 13 101 12 [1,0,3,0,7,9,11,5,0,4,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step209267 : Forces 13 101 12 [1,0,3,0,7,9,0,5,11,4,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step132964 : Forces 13 101 11 [1,0,3,0,7,9,0,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step209263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209264⟩, True.intro⟩, step209265⟩, True.intro⟩, True.intro⟩, step209266⟩, True.intro⟩, step209267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73568 : Forces 13 101 10 [1,0,3,0,7,9,0,5,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step132964
  decide +kernel

theorem step209268 : Forces 13 101 12 [1,0,3,0,7,0,9,5,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209269 : Forces 13 101 12 [1,11,3,0,7,0,9,5,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step209270 : Forces 13 101 12 [1,0,3,11,7,0,9,5,0,4,6,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step376207 : Forces 13 101 14 [1,0,3,0,7,11,9,5,0,4,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376208 : Forces 13 101 14 [1,13,3,0,7,11,9,5,0,4,6,2] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step376209 : Forces 13 101 14 [1,0,3,13,7,11,9,5,0,4,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step376210 : Forces 13 101 14 [1,0,3,0,7,11,9,5,13,4,6,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step301534 : Forces 13 101 13 [1,0,3,0,7,11,9,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step376207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376208⟩, True.intro⟩, step376209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209271 : Forces 13 101 12 [1,0,3,0,7,11,9,5,0,4,6,2] [] Required := by
  refine advance 9 12 ?_ step301534
  decide +kernel

theorem step209272 : Forces 13 101 12 [1,0,3,0,7,0,9,5,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step132965 : Forces 13 101 11 [1,0,3,0,7,0,9,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step209268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209269⟩, True.intro⟩, step209270⟩, True.intro⟩, step209271⟩, True.intro⟩, True.intro⟩, step209272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73569 : Forces 13 101 10 [1,0,3,0,7,0,9,5,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step132965
  decide +kernel

theorem step73570 : Forces 13 101 10 [1,0,3,0,7,0,0,5,9,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step34465 : Forces 13 101 9 [1,0,3,0,7,0,0,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step73565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73566⟩, True.intro⟩, step73567⟩, True.intro⟩, step73568⟩, step73569⟩, True.intro⟩, step73570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15413 : Forces 13 101 8 [1,0,3,0,7,0,0,5,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step34465
  decide +kernel

theorem step15414 : Forces 13 101 8 [1,0,3,0,0,7,0,5,0,4,6,2] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step15415 : Forces 13 101 8 [1,0,3,0,0,0,7,5,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step15416 : Forces 13 101 8 [1,0,3,0,0,0,0,5,7,4,6,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step7099 : Forces 13 101 7 [1,0,3,0,0,0,0,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step15410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15411⟩, True.intro⟩, step15412⟩, step15413⟩, step15414⟩, step15415⟩, True.intro⟩, step15416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2848 : Forces 13 101 6 [1,0,3,0,0,0,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step7092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7093⟩, True.intro⟩, step7094⟩, step7095⟩, step7096⟩, step7097⟩, True.intro⟩, step7098⟩, True.intro⟩, step7099⟩, True.intro⟩
  decide +kernel

theorem step2849 : Forces 13 101 6 [1,0,3,0,0,0,0,0,5,4,0,2] [] Required := by
  refine priced 10003 [(179,p 0x19316a18b49955544f18831a3082),(178,p 0x19316a18b4955533cd1883162882),(536,p 0x19316a18b4954d13cb1483122082),(536,p 0x19316a18b4954cf3cb14830e1882),(178,p 0xc98b5133cf34910830e1882),(179,p 0x62d644f3cd10840e1882)] ?_
  decide +kernel

end Pure13L101
