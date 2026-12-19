import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8121 : Forces 13 101 7 [1,0,4,0,0,0,0,3,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f1483162882),(1,p 0x19316a324a504d13cd1083122082),(1,p 0x64c5a899294113cd14840e1882)] ?_
  decide +kernel

theorem step39056 : Forces 13 101 9 [1,6,4,0,0,0,0,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step39057 : Forces 13 101 9 [1,6,4,8,0,0,0,3,0,5,0,2] [] Required := by
  refine priced 10001 [(893,p 0x64c5a8a94941344d18a40a51852882942),(536,p 0xc98b51529282689a2948),(357,p 0xc98b51529282279a2948),(178,p 0xc98b51325282279a2948),(179,p 0x3262d44c94a089e294a),(357,p 0x3262d44c94a089a294a)] ?_
  decide +kernel

theorem step81687 : Forces 13 101 10 [1,6,4,0,8,0,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81688 : Forces 13 101 10 [1,6,4,9,8,0,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step313934 : Forces 13 101 13 [1,6,4,0,8,9,0,3,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step313935 : Forces 13 101 13 [1,6,4,12,8,9,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step384524 : Forces 13 101 14 [1,6,4,0,8,9,12,3,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step384525 : Forces 13 101 14 [1,6,4,13,8,9,12,3,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step384526 : Forces 13 101 14 [1,6,4,0,8,9,12,3,13,5,0,2] [] Required := by
  refine collision 5 7 7 10 21 ?_
  decide +kernel

theorem step384527 : Forces 13 101 14 [1,6,4,0,8,9,12,3,0,5,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step313936 : Forces 13 101 13 [1,6,4,0,8,9,12,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step384524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384526⟩, True.intro⟩, step384527⟩, True.intro⟩
  decide +kernel

theorem step313937 : Forces 13 101 13 [1,6,4,0,8,9,0,3,12,5,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step313938 : Forces 13 101 13 [1,6,4,0,8,9,0,3,0,5,12,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step220635 : Forces 13 101 12 [1,6,4,0,8,9,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step313934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313935⟩, True.intro⟩, True.intro⟩, step313936⟩, True.intro⟩, step313937⟩, True.intro⟩, step313938⟩, True.intro⟩
  decide +kernel

theorem step142495 : Forces 13 101 11 [1,6,4,0,8,9,0,3,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step220635
  decide +kernel

theorem step81689 : Forces 13 101 10 [1,6,4,0,8,9,0,3,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step142495
  decide +kernel

theorem step81690 : Forces 13 101 10 [1,6,4,0,8,0,9,3,0,5,0,2] [] Required := by
  refine priced 5001 [(263,p 0x3262d464c4a0524e44831468a41852082902),(88,p 0x3262d45ca4a0524e44831458a41842082102),(351,p 0x3262d454a4a04a4e44831458a41842082102),(526,p 0xc5ac318c)] ?_
  decide +kernel

theorem step81691 : Forces 13 101 10 [1,6,4,0,8,0,0,3,9,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step81692 : Forces 13 101 10 [1,6,4,0,8,0,0,3,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step39058 : Forces 13 101 9 [1,6,4,0,8,0,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step81687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81688⟩, True.intro⟩, step81689⟩, step81690⟩, True.intro⟩, step81691⟩, True.intro⟩, step81692⟩, True.intro⟩
  decide +kernel

theorem step81693 : Forces 13 101 10 [1,6,4,0,0,8,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step81694 : Forces 13 101 10 [1,6,4,9,0,8,0,3,0,5,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step313939 : Forces 13 101 13 [1,6,4,0,9,8,0,3,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step313940 : Forces 13 101 13 [1,6,4,12,9,8,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step313941 : Forces 13 101 13 [1,6,4,0,9,8,12,3,0,5,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x3262d454a4a058841842082102),(833,p 0xc98b5152928122106)] ?_
  decide +kernel

theorem step313942 : Forces 13 101 13 [1,6,4,0,9,8,0,3,12,5,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step313943 : Forces 13 101 13 [1,6,4,0,9,8,0,3,0,5,12,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step220636 : Forces 13 101 12 [1,6,4,0,9,8,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step313939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313940⟩, True.intro⟩, True.intro⟩, step313941⟩, True.intro⟩, step313942⟩, True.intro⟩, step313943⟩, True.intro⟩
  decide +kernel

theorem step142496 : Forces 13 101 11 [1,6,4,0,9,8,0,3,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step220636
  decide +kernel

theorem step81695 : Forces 13 101 10 [1,6,4,0,9,8,0,3,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step142496
  decide +kernel

theorem step81696 : Forces 13 101 10 [1,6,4,0,0,8,9,3,0,5,0,2] [] Required := by
  refine priced 10001 [(1471,p 0x19316a2a525025272258841842082102),(294,p 0xc98b51525281a58841842082102),(588,p 0x3262d45494a06922106),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step81697 : Forces 13 101 10 [1,6,4,0,0,8,0,3,9,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e62689041862083102),(104,p 0x3262d4316918b41728e62678e41862083102),(48,p 0x3262d4316918b41728e62278e41862083102),(19,p 0x3262d4316918b41720e62278e41852082902),(200,p 0x3262d4316918b41720e62268c41852082902),(200,p 0x3262d4316918b41520e62268c41852082902),(19,p 0x3262d4316916b41520e62268c41852082902),(19,p 0x3262d4316916b41120e61e68a41852082902),(57,p 0x3262d4316916b41120e61e58a41842082102),(38,p 0x19316a18b49120e61e58a41842082102),(19,p 0xc98b51120e61a58a41842082102),(915,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step81698 : Forces 13 101 10 [1,6,4,0,0,8,0,3,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step39059 : Forces 13 101 9 [1,6,4,0,0,8,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step81693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81694⟩, step81695⟩, True.intro⟩, step81696⟩, True.intro⟩, step81697⟩, True.intro⟩, step81698⟩, True.intro⟩
  decide +kernel

theorem step39060 : Forces 13 101 9 [1,6,4,0,0,0,8,3,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step39061 : Forces 13 101 9 [1,6,4,0,0,0,0,3,8,5,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step39062 : Forces 13 101 9 [1,6,4,0,0,0,0,3,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step17539 : Forces 13 101 8 [1,6,4,0,0,0,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39057⟩, step39058⟩, step39059⟩, step39060⟩, True.intro⟩, step39061⟩, True.intro⟩, step39062⟩, True.intro⟩
  decide +kernel

theorem step8122 : Forces 13 101 7 [1,6,4,0,0,0,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step17539
  decide +kernel

theorem step8123 : Forces 13 101 7 [1,0,4,6,0,0,0,3,0,5,0,2] [] Required := by
  refine priced 10002 [(250,p 0xc98b51931282eaa2414820a31a3082),(179,p 0xc98b51931282689e314818a3122082),(35,p 0xc98b51529282689e314818a3122082),(179,p 0xc98b51529282689a314818a3122082),(643,p 0xc98b51529282689a294814a3122082),(214,p 0xc98b51529282289a294814a3122082)] ?_
  decide +kernel

theorem step17540 : Forces 13 101 8 [1,0,4,0,6,0,0,3,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step81699 : Forces 13 101 10 [1,7,4,0,6,0,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81700 : Forces 13 101 10 [1,7,4,9,6,0,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step142497 : Forces 13 101 11 [1,7,4,0,6,9,0,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142498 : Forces 13 101 11 [1,7,4,10,6,9,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142499 : Forces 13 101 11 [1,7,4,0,6,9,10,3,0,5,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8a94940949c68a41842082102),(1250,p 0x64c5a8a94940949c58841842082102),(833,p 0x3262d44c94a02108)] ?_
  decide +kernel

theorem step142500 : Forces 13 101 11 [1,7,4,0,6,9,0,3,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step142501 : Forces 13 101 11 [1,7,4,0,6,9,0,3,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step81701 : Forces 13 101 10 [1,7,4,0,6,9,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step142497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142498⟩, True.intro⟩, True.intro⟩, step142499⟩, True.intro⟩, step142500⟩, True.intro⟩, step142501⟩, True.intro⟩
  decide +kernel

theorem step81702 : Forces 13 101 10 [1,7,4,0,6,0,9,3,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81703 : Forces 13 101 10 [1,7,4,0,6,0,0,3,9,5,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step81704 : Forces 13 101 10 [1,7,4,0,6,0,0,3,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step39063 : Forces 13 101 9 [1,7,4,0,6,0,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step81699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81700⟩, True.intro⟩, step81701⟩, step81702⟩, True.intro⟩, step81703⟩, True.intro⟩, step81704⟩, True.intro⟩
  decide +kernel

theorem step17541 : Forces 13 101 8 [1,7,4,0,6,0,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step39063
  decide +kernel

theorem step17542 : Forces 13 101 8 [1,0,4,7,6,0,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step39064 : Forces 13 101 9 [1,0,4,0,6,7,0,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step39065 : Forces 13 101 9 [1,8,4,0,6,7,0,3,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step39066 : Forces 13 101 9 [1,0,4,8,6,7,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39067 : Forces 13 101 9 [1,0,4,0,6,7,8,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39068 : Forces 13 101 9 [1,0,4,0,6,7,0,3,8,5,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step39069 : Forces 13 101 9 [1,0,4,0,6,7,0,3,0,5,8,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step17543 : Forces 13 101 8 [1,0,4,0,6,7,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39065⟩, True.intro⟩, step39066⟩, True.intro⟩, True.intro⟩, step39067⟩, True.intro⟩, step39068⟩, True.intro⟩, step39069⟩, True.intro⟩
  decide +kernel

theorem step39070 : Forces 13 101 9 [1,0,4,0,6,0,7,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step39071 : Forces 13 101 9 [1,8,4,0,6,0,7,3,0,5,0,2] [] Required := by
  refine priced 10000 [(600,p 0x3262d464c4a0524e44831468a41852082902),(733,p 0x3262d454a4a04a4e44831458a41842082102),(67,p 0xc98b515292812939120c5162106),(1000,p 0xc5ac318c)] ?_
  decide +kernel

theorem step39072 : Forces 13 101 9 [1,0,4,8,6,0,7,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step39073 : Forces 13 101 9 [1,0,4,0,6,8,7,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39074 : Forces 13 101 9 [1,0,4,0,6,0,7,3,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step39075 : Forces 13 101 9 [1,0,4,0,6,0,7,3,0,5,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17544 : Forces 13 101 8 [1,0,4,0,6,0,7,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39071⟩, True.intro⟩, step39072⟩, True.intro⟩, step39073⟩, True.intro⟩, True.intro⟩, step39074⟩, True.intro⟩, step39075⟩, True.intro⟩
  decide +kernel

theorem step17545 : Forces 13 101 8 [1,0,4,0,6,0,0,3,7,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step39076 : Forces 13 101 9 [1,0,4,0,6,0,0,3,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step39077 : Forces 13 101 9 [1,8,4,0,6,0,0,3,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39078 : Forces 13 101 9 [1,0,4,8,6,0,0,3,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step39079 : Forces 13 101 9 [1,0,4,0,6,8,0,3,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step142502 : Forces 13 101 11 [1,0,4,0,6,0,8,3,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142503 : Forces 13 101 11 [1,10,4,0,6,0,8,3,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step142504 : Forces 13 101 11 [1,0,4,10,6,0,8,3,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step142505 : Forces 13 101 11 [1,0,4,0,6,10,8,3,0,5,7,2] [] Required := by
  refine priced 10000 [(833,p 0x17292812938b14830e1882),(1667,p 0xa92940b14830e1882)] ?_
  decide +kernel

theorem step142506 : Forces 13 101 11 [1,0,4,0,6,0,8,3,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step81705 : Forces 13 101 10 [1,0,4,0,6,0,8,3,0,5,7,2] [] Required := by
  refine splitGap ?_ step142502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142503⟩, True.intro⟩, step142504⟩, True.intro⟩, step142505⟩, True.intro⟩, True.intro⟩, step142506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39080 : Forces 13 101 9 [1,0,4,0,6,0,8,3,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step81705
  decide +kernel

theorem step39081 : Forces 13 101 9 [1,0,4,0,6,0,0,3,8,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step17546 : Forces 13 101 8 [1,0,4,0,6,0,0,3,0,5,7,2] [] Required := by
  refine splitGap ?_ step39076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39077⟩, True.intro⟩, step39078⟩, True.intro⟩, step39079⟩, step39080⟩, True.intro⟩, step39081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8124 : Forces 13 101 7 [1,0,4,0,6,0,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step17540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17541⟩, True.intro⟩, step17542⟩, True.intro⟩, step17543⟩, step17544⟩, True.intro⟩, step17545⟩, True.intro⟩, step17546⟩, True.intro⟩
  decide +kernel

theorem step17547 : Forces 13 101 8 [1,0,4,0,0,6,0,3,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step81706 : Forces 13 101 10 [1,7,4,0,0,6,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step81707 : Forces 13 101 10 [1,7,4,9,0,6,0,3,0,5,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step142507 : Forces 13 101 11 [1,7,4,0,9,6,0,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142508 : Forces 13 101 11 [1,7,4,10,9,6,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142509 : Forces 13 101 11 [1,7,4,0,9,6,10,3,0,5,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8a94940949c68a41842082102),(1250,p 0x64c5a8a94940949c58841842082102),(833,p 0x3262d44c94a02108)] ?_
  decide +kernel

theorem step142510 : Forces 13 101 11 [1,7,4,0,9,6,0,3,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step142511 : Forces 13 101 11 [1,7,4,0,9,6,0,3,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step81708 : Forces 13 101 10 [1,7,4,0,9,6,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step142507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142508⟩, True.intro⟩, True.intro⟩, step142509⟩, True.intro⟩, step142510⟩, True.intro⟩, step142511⟩, True.intro⟩
  decide +kernel

theorem step81709 : Forces 13 101 10 [1,7,4,0,0,6,9,3,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81710 : Forces 13 101 10 [1,7,4,0,0,6,0,3,9,5,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step81711 : Forces 13 101 10 [1,7,4,0,0,6,0,3,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step39082 : Forces 13 101 9 [1,7,4,0,0,6,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step81706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81707⟩, step81708⟩, True.intro⟩, step81709⟩, True.intro⟩, step81710⟩, True.intro⟩, step81711⟩, True.intro⟩
  decide +kernel

theorem step17548 : Forces 13 101 8 [1,7,4,0,0,6,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step39082
  decide +kernel

theorem step17549 : Forces 13 101 8 [1,0,4,7,0,6,0,3,0,5,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step39083 : Forces 13 101 9 [1,0,4,0,7,6,0,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step39084 : Forces 13 101 9 [1,8,4,0,7,6,0,3,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step39085 : Forces 13 101 9 [1,0,4,8,7,6,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39086 : Forces 13 101 9 [1,0,4,0,7,6,8,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39087 : Forces 13 101 9 [1,0,4,0,7,6,0,3,8,5,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step39088 : Forces 13 101 9 [1,0,4,0,7,6,0,3,0,5,8,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step17550 : Forces 13 101 8 [1,0,4,0,7,6,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39084⟩, True.intro⟩, step39085⟩, True.intro⟩, True.intro⟩, step39086⟩, True.intro⟩, step39087⟩, True.intro⟩, step39088⟩, True.intro⟩
  decide +kernel

theorem step17551 : Forces 13 101 8 [1,0,4,0,0,6,7,3,0,5,0,2] [] Required := by
  refine priced 10000 [(372,p 0x64c5a8c98940c49c624c4d120831a3082),(27,p 0x64c5a8c98940a49c524c44d1483122082),(399,p 0x64c5a8a94940a49c4a4c44b1083122082),(279,p 0x19316a264a5034b10830e1882),(372,p 0x3262d42c910830e1882),(280,p 0xc98b50b10840e1882)] ?_
  decide +kernel

theorem step17552 : Forces 13 101 8 [1,0,4,0,0,6,0,3,7,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step39089 : Forces 13 101 9 [1,0,4,0,0,6,0,3,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step39090 : Forces 13 101 9 [1,8,4,0,0,6,0,3,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39091 : Forces 13 101 9 [1,0,4,8,0,6,0,3,0,5,7,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step39092 : Forces 13 101 9 [1,0,4,0,8,6,0,3,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step39093 : Forces 13 101 9 [1,0,4,0,0,6,8,3,0,5,7,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step39094 : Forces 13 101 9 [1,0,4,0,0,6,0,3,8,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step17553 : Forces 13 101 8 [1,0,4,0,0,6,0,3,0,5,7,2] [] Required := by
  refine splitGap ?_ step39089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39090⟩, True.intro⟩, step39091⟩, step39092⟩, True.intro⟩, step39093⟩, True.intro⟩, step39094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8125 : Forces 13 101 7 [1,0,4,0,0,6,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step17547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17548⟩, True.intro⟩, step17549⟩, step17550⟩, True.intro⟩, step17551⟩, True.intro⟩, step17552⟩, True.intro⟩, step17553⟩, True.intro⟩
  decide +kernel

theorem step17554 : Forces 13 101 8 [1,0,4,0,0,0,6,3,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step17555 : Forces 13 101 8 [1,7,4,0,0,0,6,3,0,5,0,2] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c94940a49c8a258a41842082102),(1111,p 0x64c5a8a94940949c89e58a41842082102),(223,p 0x19316a2a52502527227962106),(666,p 0xc98b5094a47962108)] ?_
  decide +kernel

theorem step17556 : Forces 13 101 8 [1,0,4,7,0,0,6,3,0,5,0,2] [] Required := by
  refine priced 10002 [(714,p 0x64c5a8c98940c49c8a241481ca3162882),(715,p 0x64c5a8992941114a5122082)] ?_
  decide +kernel

theorem step39095 : Forces 13 101 9 [1,0,4,0,7,0,6,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step39096 : Forces 13 101 9 [1,8,4,0,7,0,6,3,0,5,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step39097 : Forces 13 101 9 [1,0,4,8,7,0,6,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step39098 : Forces 13 101 9 [1,0,4,0,7,8,6,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39099 : Forces 13 101 9 [1,0,4,0,7,0,6,3,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step220637 : Forces 13 101 12 [1,0,4,0,7,0,6,3,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step220638 : Forces 13 101 12 [1,11,4,0,7,0,6,3,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step220639 : Forces 13 101 12 [1,0,4,11,7,0,6,3,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step220640 : Forces 13 101 12 [1,0,4,0,7,11,6,3,0,5,8,2] [] Required := by
  refine priced 9998 [(571,p 0x64c4a0624e29261292911c83162882),(1286,p 0x12948910830e1882),(143,p 0x25290a1082)] ?_
  decide +kernel

theorem step220641 : Forces 13 101 12 [1,0,4,0,7,0,6,3,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step142512 : Forces 13 101 11 [1,0,4,0,7,0,6,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step220637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220638⟩, True.intro⟩, step220639⟩, True.intro⟩, step220640⟩, True.intro⟩, True.intro⟩, step220641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81712 : Forces 13 101 10 [1,0,4,0,7,0,6,3,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step142512
  decide +kernel

theorem step39100 : Forces 13 101 9 [1,0,4,0,7,0,6,3,0,5,8,2] [] Required := by
  refine advance 6 8 ?_ step81712
  decide +kernel

theorem step17557 : Forces 13 101 8 [1,0,4,0,7,0,6,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39096⟩, True.intro⟩, step39097⟩, True.intro⟩, step39098⟩, True.intro⟩, True.intro⟩, step39099⟩, True.intro⟩, step39100⟩, True.intro⟩
  decide +kernel

theorem step17558 : Forces 13 101 8 [1,0,4,0,0,7,6,3,0,5,0,2] [] Required := by
  refine priced 10000 [(372,p 0x64c5a8c98940c49c624c4d120831a3082),(27,p 0x64c5a8c98940a49c524c44d1483122082),(399,p 0x64c5a8a94940a49c4a4c44b1083122082),(279,p 0x19316a264a5034b10830e1882),(372,p 0x3262d42c910830e1882),(280,p 0xc98b50b10840e1882)] ?_
  decide +kernel

theorem step17559 : Forces 13 101 8 [1,0,4,0,0,0,6,3,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step17560 : Forces 13 101 8 [1,0,4,0,0,0,6,3,0,5,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8126 : Forces 13 101 7 [1,0,4,0,0,0,6,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step17554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17555⟩, True.intro⟩, step17556⟩, step17557⟩, step17558⟩, True.intro⟩, True.intro⟩, step17559⟩, True.intro⟩, step17560⟩, True.intro⟩
  decide +kernel

theorem step8127 : Forces 13 101 7 [1,0,4,0,0,0,0,3,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f1483162882),(1,p 0x64c5a862d24d13cd1083122082),(1,p 0xc98b5113cd14840e1882)] ?_
  decide +kernel

theorem step17561 : Forces 13 101 8 [1,0,4,0,0,0,0,3,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step17562 : Forces 13 101 8 [1,7,4,0,0,0,0,3,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17563 : Forces 13 101 8 [1,0,4,7,0,0,0,3,0,5,6,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step81713 : Forces 13 101 10 [1,0,4,0,7,0,0,3,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step81714 : Forces 13 101 10 [1,9,4,0,7,0,0,3,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step81715 : Forces 13 101 10 [1,0,4,9,7,0,0,3,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step142513 : Forces 13 101 11 [1,0,4,0,7,9,0,3,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142514 : Forces 13 101 11 [1,10,4,0,7,9,0,3,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step142515 : Forces 13 101 11 [1,0,4,10,7,9,0,3,0,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step142516 : Forces 13 101 11 [1,0,4,0,7,9,10,3,0,5,6,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step142517 : Forces 13 101 11 [1,0,4,0,7,9,0,3,10,5,6,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step81716 : Forces 13 101 10 [1,0,4,0,7,9,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step142513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142514⟩, True.intro⟩, step142515⟩, True.intro⟩, True.intro⟩, step142516⟩, True.intro⟩, step142517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142518 : Forces 13 101 11 [1,0,4,0,7,0,9,3,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142519 : Forces 13 101 11 [1,10,4,0,7,0,9,3,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step142520 : Forces 13 101 11 [1,0,4,10,7,0,9,3,0,5,6,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60a1082),(1428,p 0xa1082)] ?_
  decide +kernel

theorem step142521 : Forces 13 101 11 [1,0,4,0,7,10,9,3,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0xa94940b14830e1882)] ?_
  decide +kernel

theorem step142522 : Forces 13 101 11 [1,0,4,0,7,0,9,3,10,5,6,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step81717 : Forces 13 101 10 [1,0,4,0,7,0,9,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step142518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142519⟩, True.intro⟩, step142520⟩, True.intro⟩, step142521⟩, True.intro⟩, True.intro⟩, step142522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81718 : Forces 13 101 10 [1,0,4,0,7,0,0,3,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step39101 : Forces 13 101 9 [1,0,4,0,7,0,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step81713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81714⟩, True.intro⟩, step81715⟩, True.intro⟩, step81716⟩, step81717⟩, True.intro⟩, step81718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17564 : Forces 13 101 8 [1,0,4,0,7,0,0,3,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step39101
  decide +kernel

theorem step81719 : Forces 13 101 10 [1,0,4,0,0,7,0,3,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step81720 : Forces 13 101 10 [1,9,4,0,0,7,0,3,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step81721 : Forces 13 101 10 [1,0,4,9,0,7,0,3,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step142523 : Forces 13 101 11 [1,0,4,0,9,7,0,3,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142524 : Forces 13 101 11 [1,10,4,0,9,7,0,3,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step142525 : Forces 13 101 11 [1,0,4,10,9,7,0,3,0,5,6,2] [] Required := by
  refine priced 10000 [(411,p 0x1931282a49cc20e5162882),(222,p 0x1931282649cc20e5162882),(126,p 0x192d282641cc20e5162882),(159,p 0x1729282641cc20e5162882),(601,p 0x992941120e60e1882),(32,p 0x264a5020e70e1882),(31,p 0x4a5220e70e1882)] ?_
  decide +kernel

theorem step142526 : Forces 13 101 11 [1,0,4,0,9,7,10,3,0,5,6,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step142527 : Forces 13 101 11 [1,0,4,0,9,7,0,3,10,5,6,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step81722 : Forces 13 101 10 [1,0,4,0,9,7,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step142523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142524⟩, True.intro⟩, step142525⟩, True.intro⟩, True.intro⟩, step142526⟩, True.intro⟩, step142527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81723 : Forces 13 101 10 [1,0,4,0,0,7,9,3,0,5,6,2] [] Required := by
  refine priced 10005 [(385,p 0xc98940c49c624c4d120831a3082),(384,p 0x2a4a5034b10830e1882),(769,p 0x2a4a5034910830e1882),(385,p 0x34910830e1882)] ?_
  decide +kernel

theorem step81724 : Forces 13 101 10 [1,0,4,0,0,7,0,3,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step39102 : Forces 13 101 9 [1,0,4,0,0,7,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step81719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81720⟩, True.intro⟩, step81721⟩, step81722⟩, True.intro⟩, step81723⟩, True.intro⟩, step81724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17565 : Forces 13 101 8 [1,0,4,0,0,7,0,3,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step39102
  decide +kernel

theorem step17566 : Forces 13 101 8 [1,0,4,0,0,0,7,3,0,5,6,2] [] Required := by
  refine priced 10003 [(278,p 0x1931281893934511c83162882),(625,p 0x19312814939144d1483122082),(139,p 0x12949134910830e1882),(1736,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step17567 : Forces 13 101 8 [1,0,4,0,0,0,0,3,7,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step8128 : Forces 13 101 7 [1,0,4,0,0,0,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step17561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17562⟩, True.intro⟩, step17563⟩, step17564⟩, step17565⟩, step17566⟩, True.intro⟩, step17567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3133 : Forces 13 101 6 [1,0,4,0,0,0,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step8121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8122⟩, True.intro⟩, step8123⟩, step8124⟩, step8125⟩, step8126⟩, True.intro⟩, step8127⟩, True.intro⟩, step8128⟩, True.intro⟩
  decide +kernel

end Pure13L101
