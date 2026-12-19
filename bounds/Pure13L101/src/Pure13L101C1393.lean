import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8270 : Forces 13 101 7 [1,0,5,0,0,0,0,3,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f1483162882),(1,p 0x19316a324a504d13cd1083122082),(1,p 0x64c5a899294113cd14840e1882)] ?_
  decide +kernel

theorem step39599 : Forces 13 101 9 [1,6,5,0,0,0,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step39600 : Forces 13 101 9 [1,6,5,8,0,0,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(893,p 0x64c5a8a94941344d18a40a51852882942),(536,p 0xc98b51529282689a2948),(357,p 0xc98b51529282279a2948),(178,p 0xc98b51325282279a2948),(179,p 0x3262d44c94a089e294a),(357,p 0x3262d44c94a089a294a)] ?_
  decide +kernel

theorem step82587 : Forces 13 101 10 [1,6,5,0,8,0,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step82588 : Forces 13 101 10 [1,6,5,9,8,0,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step143392 : Forces 13 101 11 [1,6,5,0,8,9,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143393 : Forces 13 101 11 [1,6,5,10,8,9,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143394 : Forces 13 101 11 [1,6,5,0,8,9,10,3,0,4,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94940949c68a41842082102),(6,p 0xc98b5152928162106),(1,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step143395 : Forces 13 101 11 [1,6,5,0,8,9,0,3,10,4,0,2] [] Required := by
  refine collision 4 6 7 10 17 ?_
  decide +kernel

theorem step143396 : Forces 13 101 11 [1,6,5,0,8,9,0,3,0,4,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step82589 : Forces 13 101 10 [1,6,5,0,8,9,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143393⟩, True.intro⟩, True.intro⟩, step143394⟩, True.intro⟩, step143395⟩, True.intro⟩, step143396⟩, True.intro⟩
  decide +kernel

theorem step82590 : Forces 13 101 10 [1,6,5,0,8,0,9,3,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step82591 : Forces 13 101 10 [1,6,5,0,8,0,0,3,9,4,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step82592 : Forces 13 101 10 [1,6,5,0,8,0,0,3,0,4,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step39601 : Forces 13 101 9 [1,6,5,0,8,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82588⟩, True.intro⟩, step82589⟩, step82590⟩, True.intro⟩, step82591⟩, True.intro⟩, step82592⟩, True.intro⟩
  decide +kernel

theorem step82593 : Forces 13 101 10 [1,6,5,0,0,8,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step82594 : Forces 13 101 10 [1,6,5,9,0,8,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step143397 : Forces 13 101 11 [1,6,5,0,9,8,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143398 : Forces 13 101 11 [1,6,5,10,9,8,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143399 : Forces 13 101 11 [1,6,5,0,9,8,10,3,0,4,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94940949c68a41842082102),(6,p 0xc98b5152928162106),(1,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step143400 : Forces 13 101 11 [1,6,5,0,9,8,0,3,10,4,0,2] [] Required := by
  refine collision 4 6 7 10 17 ?_
  decide +kernel

theorem step143401 : Forces 13 101 11 [1,6,5,0,9,8,0,3,0,4,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step82595 : Forces 13 101 10 [1,6,5,0,9,8,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143398⟩, True.intro⟩, True.intro⟩, step143399⟩, True.intro⟩, step143400⟩, True.intro⟩, step143401⟩, True.intro⟩
  decide +kernel

theorem step82596 : Forces 13 101 10 [1,6,5,0,0,8,9,3,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step82597 : Forces 13 101 10 [1,6,5,0,0,8,0,3,9,4,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step82598 : Forces 13 101 10 [1,6,5,0,0,8,0,3,0,4,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step39602 : Forces 13 101 9 [1,6,5,0,0,8,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82594⟩, step82595⟩, True.intro⟩, step82596⟩, True.intro⟩, step82597⟩, True.intro⟩, step82598⟩, True.intro⟩
  decide +kernel

theorem step39603 : Forces 13 101 9 [1,6,5,0,0,0,8,3,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step39604 : Forces 13 101 9 [1,6,5,0,0,0,0,3,8,4,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step39605 : Forces 13 101 9 [1,6,5,0,0,0,0,3,0,4,8,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step17824 : Forces 13 101 8 [1,6,5,0,0,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39600⟩, step39601⟩, step39602⟩, step39603⟩, True.intro⟩, step39604⟩, True.intro⟩, step39605⟩, True.intro⟩
  decide +kernel

theorem step8271 : Forces 13 101 7 [1,6,5,0,0,0,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step17824
  decide +kernel

theorem step8272 : Forces 13 101 7 [1,0,5,6,0,0,0,3,0,4,0,2] [] Required := by
  refine priced 10003 [(413,p 0xc98b51931282eaa2394818a3162882),(46,p 0xc98b5193128268a2314818a3162882),(963,p 0xc98b51529282289a314814a3122082),(92,p 0x64c5a8a94941144b14a4122082)] ?_
  decide +kernel

theorem step17825 : Forces 13 101 8 [1,0,5,0,6,0,0,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82599 : Forces 13 101 10 [1,7,5,0,6,0,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step82600 : Forces 13 101 10 [1,7,5,9,6,0,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step143402 : Forces 13 101 11 [1,7,5,0,6,9,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143403 : Forces 13 101 11 [1,7,5,10,6,9,0,3,0,4,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step143404 : Forces 13 101 11 [1,7,5,0,6,9,10,3,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step143405 : Forces 13 101 11 [1,7,5,0,6,9,0,3,10,4,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step143406 : Forces 13 101 11 [1,7,5,0,6,9,0,3,0,4,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step82601 : Forces 13 101 10 [1,7,5,0,6,9,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143403⟩, True.intro⟩, True.intro⟩, step143404⟩, True.intro⟩, step143405⟩, True.intro⟩, step143406⟩, True.intro⟩
  decide +kernel

theorem step82602 : Forces 13 101 10 [1,7,5,0,6,0,9,3,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step82603 : Forces 13 101 10 [1,7,5,0,6,0,0,3,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step82604 : Forces 13 101 10 [1,7,5,0,6,0,0,3,0,4,9,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step39606 : Forces 13 101 9 [1,7,5,0,6,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82600⟩, True.intro⟩, step82601⟩, step82602⟩, True.intro⟩, step82603⟩, True.intro⟩, step82604⟩, True.intro⟩
  decide +kernel

theorem step17826 : Forces 13 101 8 [1,7,5,0,6,0,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step39606
  decide +kernel

theorem step17827 : Forces 13 101 8 [1,0,5,7,6,0,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step39607 : Forces 13 101 9 [1,0,5,0,6,7,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step39608 : Forces 13 101 9 [1,8,5,0,6,7,0,3,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step39609 : Forces 13 101 9 [1,0,5,8,6,7,0,3,0,4,0,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step39610 : Forces 13 101 9 [1,0,5,0,6,7,8,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39611 : Forces 13 101 9 [1,0,5,0,6,7,0,3,8,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step82605 : Forces 13 101 10 [1,0,5,0,6,7,0,3,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step82606 : Forces 13 101 10 [1,9,5,0,6,7,0,3,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step82607 : Forces 13 101 10 [1,0,5,9,6,7,0,3,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step82608 : Forces 13 101 10 [1,0,5,0,6,7,9,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step82609 : Forces 13 101 10 [1,0,5,0,6,7,0,3,9,4,8,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39612 : Forces 13 101 9 [1,0,5,0,6,7,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step82605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82606⟩, True.intro⟩, step82607⟩, True.intro⟩, True.intro⟩, step82608⟩, True.intro⟩, step82609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17828 : Forces 13 101 8 [1,0,5,0,6,7,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39608⟩, True.intro⟩, step39609⟩, True.intro⟩, True.intro⟩, step39610⟩, True.intro⟩, step39611⟩, True.intro⟩, step39612⟩, True.intro⟩
  decide +kernel

theorem step39613 : Forces 13 101 9 [1,0,5,0,6,0,7,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step39614 : Forces 13 101 9 [1,8,5,0,6,0,7,3,0,4,0,2] [] Required := by
  refine priced 9998 [(370,p 0x3262d464c4a0524e44831468a41852082902),(371,p 0x3262d45ca4a0524e44831458a41842082102),(740,p 0x3262d454a4a04a4e44831458a41842082102),(741,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step39615 : Forces 13 101 9 [1,0,5,8,6,0,7,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step39616 : Forces 13 101 9 [1,0,5,0,6,8,7,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39617 : Forces 13 101 9 [1,0,5,0,6,0,7,3,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step39618 : Forces 13 101 9 [1,0,5,0,6,0,7,3,0,4,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17829 : Forces 13 101 8 [1,0,5,0,6,0,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39614⟩, True.intro⟩, step39615⟩, True.intro⟩, step39616⟩, True.intro⟩, True.intro⟩, step39617⟩, True.intro⟩, step39618⟩, True.intro⟩
  decide +kernel

theorem step17830 : Forces 13 101 8 [1,0,5,0,6,0,0,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f1483162882),(1,p 0x3262d431692688e628d1083122082),(1,p 0x64c5a889e318a14840e1882)] ?_
  decide +kernel

theorem step39619 : Forces 13 101 9 [1,0,5,0,6,0,0,3,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step39620 : Forces 13 101 9 [1,8,5,0,6,0,0,3,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39621 : Forces 13 101 9 [1,0,5,8,6,0,0,3,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step143407 : Forces 13 101 11 [1,0,5,0,6,8,0,3,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step143408 : Forces 13 101 11 [1,10,5,0,6,8,0,3,0,4,7,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143409 : Forces 13 101 11 [1,0,5,10,6,8,0,3,0,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step143410 : Forces 13 101 11 [1,0,5,0,6,8,10,3,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143411 : Forces 13 101 11 [1,0,5,0,6,8,0,3,10,4,7,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82610 : Forces 13 101 10 [1,0,5,0,6,8,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step143407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143408⟩, True.intro⟩, step143409⟩, True.intro⟩, True.intro⟩, step143410⟩, True.intro⟩, step143411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39622 : Forces 13 101 9 [1,0,5,0,6,8,0,3,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step82610
  decide +kernel

theorem step39623 : Forces 13 101 9 [1,0,5,0,6,0,8,3,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step39624 : Forces 13 101 9 [1,0,5,0,6,0,0,3,8,4,7,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17831 : Forces 13 101 8 [1,0,5,0,6,0,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step39619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39620⟩, True.intro⟩, step39621⟩, True.intro⟩, step39622⟩, step39623⟩, True.intro⟩, step39624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8273 : Forces 13 101 7 [1,0,5,0,6,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17826⟩, True.intro⟩, step17827⟩, True.intro⟩, step17828⟩, step17829⟩, True.intro⟩, step17830⟩, True.intro⟩, step17831⟩, True.intro⟩
  decide +kernel

theorem step17832 : Forces 13 101 8 [1,0,5,0,0,6,0,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step82611 : Forces 13 101 10 [1,7,5,0,0,6,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step82612 : Forces 13 101 10 [1,7,5,9,0,6,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step143412 : Forces 13 101 11 [1,7,5,0,9,6,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143413 : Forces 13 101 11 [1,7,5,10,9,6,0,3,0,4,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step143414 : Forces 13 101 11 [1,7,5,0,9,6,10,3,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step143415 : Forces 13 101 11 [1,7,5,0,9,6,0,3,10,4,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step143416 : Forces 13 101 11 [1,7,5,0,9,6,0,3,0,4,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step82613 : Forces 13 101 10 [1,7,5,0,9,6,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143413⟩, True.intro⟩, True.intro⟩, step143414⟩, True.intro⟩, step143415⟩, True.intro⟩, step143416⟩, True.intro⟩
  decide +kernel

theorem step82614 : Forces 13 101 10 [1,7,5,0,0,6,9,3,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step82615 : Forces 13 101 10 [1,7,5,0,0,6,0,3,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step82616 : Forces 13 101 10 [1,7,5,0,0,6,0,3,0,4,9,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step39625 : Forces 13 101 9 [1,7,5,0,0,6,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82612⟩, step82613⟩, True.intro⟩, step82614⟩, True.intro⟩, step82615⟩, True.intro⟩, step82616⟩, True.intro⟩
  decide +kernel

theorem step17833 : Forces 13 101 8 [1,7,5,0,0,6,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step39625
  decide +kernel

theorem step17834 : Forces 13 101 8 [1,0,5,7,0,6,0,3,0,4,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step39626 : Forces 13 101 9 [1,0,5,0,7,6,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step39627 : Forces 13 101 9 [1,8,5,0,7,6,0,3,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step39628 : Forces 13 101 9 [1,0,5,8,7,6,0,3,0,4,0,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step39629 : Forces 13 101 9 [1,0,5,0,7,6,8,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39630 : Forces 13 101 9 [1,0,5,0,7,6,0,3,8,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step82617 : Forces 13 101 10 [1,0,5,0,7,6,0,3,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step82618 : Forces 13 101 10 [1,9,5,0,7,6,0,3,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step82619 : Forces 13 101 10 [1,0,5,9,7,6,0,3,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step82620 : Forces 13 101 10 [1,0,5,0,7,6,9,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step82621 : Forces 13 101 10 [1,0,5,0,7,6,0,3,9,4,8,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39631 : Forces 13 101 9 [1,0,5,0,7,6,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step82617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82618⟩, True.intro⟩, step82619⟩, True.intro⟩, True.intro⟩, step82620⟩, True.intro⟩, step82621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17835 : Forces 13 101 8 [1,0,5,0,7,6,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39627⟩, True.intro⟩, step39628⟩, True.intro⟩, True.intro⟩, step39629⟩, True.intro⟩, step39630⟩, True.intro⟩, step39631⟩, True.intro⟩
  decide +kernel

theorem step17836 : Forces 13 101 8 [1,0,5,0,0,6,7,3,0,4,0,2] [] Required := by
  refine priced 10000 [(372,p 0x64c5a8c98940c49c624c4d120831a3082),(27,p 0x64c5a8c98940a49c524c44d1483122082),(399,p 0x64c5a8a94940a49c4a4c44b1083122082),(279,p 0x19316a264a5034b10830e1882),(372,p 0x3262d42c910830e1882),(280,p 0xc98b50b10840e1882)] ?_
  decide +kernel

theorem step17837 : Forces 13 101 8 [1,0,5,0,0,6,0,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f1483162882),(1,p 0x3262d431692641cc3cd1083122082),(1,p 0x64c5a888e730d14840e1882)] ?_
  decide +kernel

theorem step39632 : Forces 13 101 9 [1,0,5,0,0,6,0,3,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step39633 : Forces 13 101 9 [1,8,5,0,0,6,0,3,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39634 : Forces 13 101 9 [1,0,5,8,0,6,0,3,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step143417 : Forces 13 101 11 [1,0,5,0,8,6,0,3,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step143418 : Forces 13 101 11 [1,10,5,0,8,6,0,3,0,4,7,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143419 : Forces 13 101 11 [1,0,5,10,8,6,0,3,0,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step143420 : Forces 13 101 11 [1,0,5,0,8,6,10,3,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143421 : Forces 13 101 11 [1,0,5,0,8,6,0,3,10,4,7,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82622 : Forces 13 101 10 [1,0,5,0,8,6,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step143417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143418⟩, True.intro⟩, step143419⟩, True.intro⟩, True.intro⟩, step143420⟩, True.intro⟩, step143421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39635 : Forces 13 101 9 [1,0,5,0,8,6,0,3,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step82622
  decide +kernel

theorem step39636 : Forces 13 101 9 [1,0,5,0,0,6,8,3,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step39637 : Forces 13 101 9 [1,0,5,0,0,6,0,3,8,4,7,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17838 : Forces 13 101 8 [1,0,5,0,0,6,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step39632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39633⟩, True.intro⟩, step39634⟩, step39635⟩, True.intro⟩, step39636⟩, True.intro⟩, step39637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8274 : Forces 13 101 7 [1,0,5,0,0,6,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17833⟩, True.intro⟩, step17834⟩, step17835⟩, True.intro⟩, step17836⟩, True.intro⟩, step17837⟩, True.intro⟩, step17838⟩, True.intro⟩
  decide +kernel

theorem step17839 : Forces 13 101 8 [1,0,5,0,0,0,6,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step17840 : Forces 13 101 8 [1,7,5,0,0,0,6,3,0,4,0,2] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c94940a49c8a258a41842082102),(1111,p 0x64c5a8a94940949c89e58a41842082102),(223,p 0x19316a2a52502527227962106),(666,p 0xc98b5094a47962108)] ?_
  decide +kernel

theorem step17841 : Forces 13 101 8 [1,0,5,7,0,0,6,3,0,4,0,2] [] Required := by
  refine priced 10002 [(714,p 0x64c5a8c98940c49c8a241481ca3162882),(715,p 0x64c5a8992941114a5122082)] ?_
  decide +kernel

theorem step39638 : Forces 13 101 9 [1,0,5,0,7,0,6,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step39639 : Forces 13 101 9 [1,8,5,0,7,0,6,3,0,4,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step39640 : Forces 13 101 9 [1,0,5,8,7,0,6,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step39641 : Forces 13 101 9 [1,0,5,0,7,8,6,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39642 : Forces 13 101 9 [1,0,5,0,7,0,6,3,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step39643 : Forces 13 101 9 [1,0,5,0,7,0,6,3,0,4,8,2] [] Required := by
  refine priced 9998 [(481,p 0xc98940c49c99062911c83162882),(288,p 0xc98940c49c990628f1883162882),(577,p 0x318c10840e1882),(769,p 0x18c60a1082)] ?_
  decide +kernel

theorem step17842 : Forces 13 101 8 [1,0,5,0,7,0,6,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39639⟩, True.intro⟩, step39640⟩, True.intro⟩, step39641⟩, True.intro⟩, True.intro⟩, step39642⟩, True.intro⟩, step39643⟩, True.intro⟩
  decide +kernel

theorem step17843 : Forces 13 101 8 [1,0,5,0,0,7,6,3,0,4,0,2] [] Required := by
  refine priced 10000 [(372,p 0x64c5a8c98940c49c624c4d120831a3082),(27,p 0x64c5a8c98940a49c524c44d1483122082),(399,p 0x64c5a8a94940a49c4a4c44b1083122082),(279,p 0x19316a264a5034b10830e1882),(372,p 0x3262d42c910830e1882),(280,p 0xc98b50b10840e1882)] ?_
  decide +kernel

theorem step17844 : Forces 13 101 8 [1,0,5,0,0,0,6,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step17845 : Forces 13 101 8 [1,0,5,0,0,0,6,3,0,4,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8275 : Forces 13 101 7 [1,0,5,0,0,0,6,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17840⟩, True.intro⟩, step17841⟩, step17842⟩, step17843⟩, True.intro⟩, True.intro⟩, step17844⟩, True.intro⟩, step17845⟩, True.intro⟩
  decide +kernel

theorem step8276 : Forces 13 101 7 [1,0,5,0,0,0,0,3,6,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f1483162882),(1,p 0x64c5a862d24d13cd1083122082),(1,p 0xc98b5113cd14840e1882)] ?_
  decide +kernel

theorem step17846 : Forces 13 101 8 [1,0,5,0,0,0,0,3,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step17847 : Forces 13 101 8 [1,7,5,0,0,0,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17848 : Forces 13 101 8 [1,0,5,7,0,0,0,3,0,4,6,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step82623 : Forces 13 101 10 [1,0,5,0,7,0,0,3,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82624 : Forces 13 101 10 [1,9,5,0,7,0,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step82625 : Forces 13 101 10 [1,0,5,9,7,0,0,3,0,4,6,2] [] Required := by
  refine priced 10000 [(1071,p 0xc989413448314318818c3162882),(358,p 0x4a5244d18c50e1882),(714,p 0x318c)] ?_
  decide +kernel

theorem step221331 : Forces 13 101 12 [1,0,5,0,7,9,0,3,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step221332 : Forces 13 101 12 [1,11,5,0,7,9,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step221333 : Forces 13 101 12 [1,0,5,11,7,9,0,3,0,4,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step385019 : Forces 13 101 14 [1,0,5,0,7,9,11,3,0,4,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step385020 : Forces 13 101 14 [1,13,5,0,7,9,11,3,0,4,6,2] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step385021 : Forces 13 101 14 [1,0,5,13,7,9,11,3,0,4,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step385022 : Forces 13 101 14 [1,0,5,0,7,9,11,3,13,4,6,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step314611 : Forces 13 101 13 [1,0,5,0,7,9,11,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step385019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step385020⟩, True.intro⟩, step385021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221334 : Forces 13 101 12 [1,0,5,0,7,9,11,3,0,4,6,2] [] Required := by
  refine advance 9 12 ?_ step314611
  decide +kernel

theorem step221335 : Forces 13 101 12 [1,0,5,0,7,9,0,3,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step143422 : Forces 13 101 11 [1,0,5,0,7,9,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step221331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221332⟩, True.intro⟩, step221333⟩, True.intro⟩, True.intro⟩, step221334⟩, True.intro⟩, step221335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82626 : Forces 13 101 10 [1,0,5,0,7,9,0,3,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step143422
  decide +kernel

theorem step82627 : Forces 13 101 10 [1,0,5,0,7,0,9,3,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step82628 : Forces 13 101 10 [1,0,5,0,7,0,0,3,9,4,6,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step39644 : Forces 13 101 9 [1,0,5,0,7,0,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step82623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82624⟩, True.intro⟩, step82625⟩, True.intro⟩, step82626⟩, step82627⟩, True.intro⟩, step82628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17849 : Forces 13 101 8 [1,0,5,0,7,0,0,3,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step39644
  decide +kernel

theorem step82629 : Forces 13 101 10 [1,0,5,0,0,7,0,3,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step82630 : Forces 13 101 10 [1,9,5,0,0,7,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step82631 : Forces 13 101 10 [1,0,5,9,0,7,0,3,0,4,6,2] [] Required := by
  refine priced 10003 [(938,p 0xc98941320e622314818a3122082),(312,p 0xb94941120e61a314814a3122082),(313,p 0x2239cc14a50e1882),(625,p 0x41ce14a50a1082)] ?_
  decide +kernel

theorem step221336 : Forces 13 101 12 [1,0,5,0,9,7,0,3,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step221337 : Forces 13 101 12 [1,11,5,0,9,7,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step221338 : Forces 13 101 12 [1,0,5,11,9,7,0,3,0,4,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step221339 : Forces 13 101 12 [1,0,5,0,9,7,11,3,0,4,6,2] [] Required := by
  refine priced 9998 [(139,p 0x326250312714931120831a3082),(694,p 0x19312814938d1883122082),(1111,p 0x12948910830e1882)] ?_
  decide +kernel

theorem step221340 : Forces 13 101 12 [1,0,5,0,9,7,0,3,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step143423 : Forces 13 101 11 [1,0,5,0,9,7,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step221336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221337⟩, True.intro⟩, step221338⟩, True.intro⟩, True.intro⟩, step221339⟩, True.intro⟩, step221340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82632 : Forces 13 101 10 [1,0,5,0,9,7,0,3,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step143423
  decide +kernel

theorem step82633 : Forces 13 101 10 [1,0,5,0,0,7,9,3,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step82634 : Forces 13 101 10 [1,0,5,0,0,7,0,3,9,4,6,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step39645 : Forces 13 101 9 [1,0,5,0,0,7,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step82629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82630⟩, True.intro⟩, step82631⟩, step82632⟩, True.intro⟩, step82633⟩, True.intro⟩, step82634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17850 : Forces 13 101 8 [1,0,5,0,0,7,0,3,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step39645
  decide +kernel

theorem step17851 : Forces 13 101 8 [1,0,5,0,0,0,7,3,0,4,6,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step17852 : Forces 13 101 8 [1,0,5,0,0,0,0,3,7,4,6,2] [] Required := by
  refine collision 7 9 9 11 10 ?_
  decide +kernel

theorem step8277 : Forces 13 101 7 [1,0,5,0,0,0,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step17846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17847⟩, True.intro⟩, step17848⟩, step17849⟩, step17850⟩, step17851⟩, True.intro⟩, step17852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3173 : Forces 13 101 6 [1,0,5,0,0,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step8270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8271⟩, True.intro⟩, step8272⟩, step8273⟩, step8274⟩, step8275⟩, True.intro⟩, step8276⟩, True.intro⟩, step8277⟩, True.intro⟩
  decide +kernel

end Pure13L101
