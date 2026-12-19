import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8709 : Forces 13 101 7 [1,0,5,0,0,0,0,4,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f1483162882),(1,p 0x19316a324a504d13cd1083122082),(1,p 0x64c5a899294113cd14840e1882)] ?_
  decide +kernel

theorem step41648 : Forces 13 101 9 [1,6,5,0,0,0,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step41649 : Forces 13 101 9 [1,6,5,8,0,0,0,4,0,3,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94941344d18a40a51852882942),(257,p 0xc98b51529282689a2948),(769,p 0xc98b51529282289a2948),(513,p 0xc98b51325282279a2948),(256,p 0x1e318c)] ?_
  decide +kernel

theorem step86104 : Forces 13 101 10 [1,6,5,0,8,0,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step86105 : Forces 13 101 10 [1,6,5,9,8,0,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step147386 : Forces 13 101 11 [1,6,5,0,8,9,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147387 : Forces 13 101 11 [1,6,5,10,8,9,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step147388 : Forces 13 101 11 [1,6,5,0,8,9,10,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41842082102),(2,p 0xc98b5152928162106),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step147389 : Forces 13 101 11 [1,6,5,0,8,9,0,4,10,3,0,2] [] Required := by
  refine collision 4 6 7 10 17 ?_
  decide +kernel

theorem step147390 : Forces 13 101 11 [1,6,5,0,8,9,0,4,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step86106 : Forces 13 101 10 [1,6,5,0,8,9,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147387⟩, True.intro⟩, True.intro⟩, step147388⟩, True.intro⟩, step147389⟩, True.intro⟩, step147390⟩, True.intro⟩
  decide +kernel

theorem step147391 : Forces 13 101 11 [1,6,5,0,8,0,9,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147392 : Forces 13 101 11 [1,6,5,10,8,0,9,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step147393 : Forces 13 101 11 [1,6,5,0,8,10,9,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41842082102),(2,p 0xc98b5152928162106),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step147394 : Forces 13 101 11 [1,6,5,0,8,0,9,4,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147395 : Forces 13 101 11 [1,6,5,0,8,0,9,4,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step86107 : Forces 13 101 10 [1,6,5,0,8,0,9,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147392⟩, True.intro⟩, step147393⟩, True.intro⟩, True.intro⟩, step147394⟩, True.intro⟩, step147395⟩, True.intro⟩
  decide +kernel

theorem step86108 : Forces 13 101 10 [1,6,5,0,8,0,0,4,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step86109 : Forces 13 101 10 [1,6,5,0,8,0,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step41650 : Forces 13 101 9 [1,6,5,0,8,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86105⟩, True.intro⟩, step86106⟩, step86107⟩, True.intro⟩, step86108⟩, True.intro⟩, step86109⟩, True.intro⟩
  decide +kernel

theorem step86110 : Forces 13 101 10 [1,6,5,0,0,8,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step86111 : Forces 13 101 10 [1,6,5,9,0,8,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step147396 : Forces 13 101 11 [1,6,5,0,9,8,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147397 : Forces 13 101 11 [1,6,5,10,9,8,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step147398 : Forces 13 101 11 [1,6,5,0,9,8,10,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41842082102),(2,p 0xc98b5152928162106),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step147399 : Forces 13 101 11 [1,6,5,0,9,8,0,4,10,3,0,2] [] Required := by
  refine collision 4 6 7 10 17 ?_
  decide +kernel

theorem step147400 : Forces 13 101 11 [1,6,5,0,9,8,0,4,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step86112 : Forces 13 101 10 [1,6,5,0,9,8,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147397⟩, True.intro⟩, True.intro⟩, step147398⟩, True.intro⟩, step147399⟩, True.intro⟩, step147400⟩, True.intro⟩
  decide +kernel

theorem step86113 : Forces 13 101 10 [1,6,5,0,0,8,9,4,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step86114 : Forces 13 101 10 [1,6,5,0,0,8,0,4,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step86115 : Forces 13 101 10 [1,6,5,0,0,8,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step41651 : Forces 13 101 9 [1,6,5,0,0,8,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86111⟩, step86112⟩, True.intro⟩, step86113⟩, True.intro⟩, step86114⟩, True.intro⟩, step86115⟩, True.intro⟩
  decide +kernel

theorem step41652 : Forces 13 101 9 [1,6,5,0,0,0,8,4,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step41653 : Forces 13 101 9 [1,6,5,0,0,0,0,4,8,3,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step41654 : Forces 13 101 9 [1,6,5,0,0,0,0,4,0,3,8,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step18885 : Forces 13 101 8 [1,6,5,0,0,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41649⟩, step41650⟩, step41651⟩, step41652⟩, True.intro⟩, step41653⟩, True.intro⟩, step41654⟩, True.intro⟩
  decide +kernel

theorem step8710 : Forces 13 101 7 [1,6,5,0,0,0,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18885
  decide +kernel

theorem step8711 : Forces 13 101 7 [1,0,5,6,0,0,0,4,0,3,0,2] [] Required := by
  refine priced 10003 [(413,p 0xc98b51931282eaa2394818a3162882),(46,p 0xc98b5193128268a2314818a3162882),(963,p 0xc98b51529282289a314814a3122082),(92,p 0x64c5a8a94941144b14a4122082)] ?_
  decide +kernel

theorem step18886 : Forces 13 101 8 [1,0,5,0,6,0,0,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step86116 : Forces 13 101 10 [1,7,5,0,6,0,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step86117 : Forces 13 101 10 [1,7,5,9,6,0,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step147401 : Forces 13 101 11 [1,7,5,0,6,9,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147402 : Forces 13 101 11 [1,7,5,10,6,9,0,4,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step147403 : Forces 13 101 11 [1,7,5,0,6,9,10,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41842082102),(2,p 0xc98b5152928162106),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step147404 : Forces 13 101 11 [1,7,5,0,6,9,0,4,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step147405 : Forces 13 101 11 [1,7,5,0,6,9,0,4,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step86118 : Forces 13 101 10 [1,7,5,0,6,9,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147402⟩, True.intro⟩, True.intro⟩, step147403⟩, True.intro⟩, step147404⟩, True.intro⟩, step147405⟩, True.intro⟩
  decide +kernel

theorem step86119 : Forces 13 101 10 [1,7,5,0,6,0,9,4,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step86120 : Forces 13 101 10 [1,7,5,0,6,0,0,4,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step86121 : Forces 13 101 10 [1,7,5,0,6,0,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step41655 : Forces 13 101 9 [1,7,5,0,6,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86117⟩, True.intro⟩, step86118⟩, step86119⟩, True.intro⟩, step86120⟩, True.intro⟩, step86121⟩, True.intro⟩
  decide +kernel

theorem step18887 : Forces 13 101 8 [1,7,5,0,6,0,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41655
  decide +kernel

theorem step18888 : Forces 13 101 8 [1,0,5,7,6,0,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step41656 : Forces 13 101 9 [1,0,5,0,6,7,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step41657 : Forces 13 101 9 [1,8,5,0,6,7,0,4,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step41658 : Forces 13 101 9 [1,0,5,8,6,7,0,4,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step41659 : Forces 13 101 9 [1,0,5,0,6,7,8,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41660 : Forces 13 101 9 [1,0,5,0,6,7,0,4,8,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step41661 : Forces 13 101 9 [1,0,5,0,6,7,0,4,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step18889 : Forces 13 101 8 [1,0,5,0,6,7,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41657⟩, True.intro⟩, step41658⟩, True.intro⟩, True.intro⟩, step41659⟩, True.intro⟩, step41660⟩, True.intro⟩, step41661⟩, True.intro⟩
  decide +kernel

theorem step41662 : Forces 13 101 9 [1,0,5,0,6,0,7,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step147406 : Forces 13 101 11 [1,8,5,0,6,0,7,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147407 : Forces 13 101 11 [1,8,5,10,6,0,7,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step147408 : Forces 13 101 11 [1,8,5,0,6,10,7,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41842082102),(2,p 0xc98b5152928162106),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step147409 : Forces 13 101 11 [1,8,5,0,6,0,7,4,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step147410 : Forces 13 101 11 [1,8,5,0,6,0,7,4,0,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step86122 : Forces 13 101 10 [1,8,5,0,6,0,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147407⟩, True.intro⟩, step147408⟩, True.intro⟩, True.intro⟩, step147409⟩, True.intro⟩, step147410⟩, True.intro⟩
  decide +kernel

theorem step41663 : Forces 13 101 9 [1,8,5,0,6,0,7,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step86122
  decide +kernel

theorem step41664 : Forces 13 101 9 [1,0,5,8,6,0,7,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41665 : Forces 13 101 9 [1,0,5,0,6,8,7,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41666 : Forces 13 101 9 [1,0,5,0,6,0,7,4,8,3,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step41667 : Forces 13 101 9 [1,0,5,0,6,0,7,4,0,3,8,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step18890 : Forces 13 101 8 [1,0,5,0,6,0,7,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41663⟩, True.intro⟩, step41664⟩, True.intro⟩, step41665⟩, True.intro⟩, True.intro⟩, step41666⟩, True.intro⟩, step41667⟩, True.intro⟩
  decide +kernel

theorem step18891 : Forces 13 101 8 [1,0,5,0,6,0,0,4,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f1483162882),(1,p 0x3262d431692688e628d1083122082),(1,p 0x64c5a889e318a14840e1882)] ?_
  decide +kernel

theorem step41668 : Forces 13 101 9 [1,0,5,0,6,0,0,4,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step41669 : Forces 13 101 9 [1,8,5,0,6,0,0,4,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41670 : Forces 13 101 9 [1,0,5,8,6,0,0,4,0,3,7,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step225398 : Forces 13 101 12 [1,0,5,0,6,8,0,4,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step225399 : Forces 13 101 12 [1,11,5,0,6,8,0,4,0,3,7,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225400 : Forces 13 101 12 [1,0,5,11,6,8,0,4,0,3,7,2] [] Required := by
  refine priced 10002 [(714,p 0x1931282241cc20e5122082),(715,p 0x1929282241cc1ce50e1882),(714,p 0xf1ce60a1082),(714,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step225401 : Forces 13 101 12 [1,0,5,0,6,8,11,4,0,3,7,2] [] Required := by
  refine priced 40 [(4,p 0xc94940d14830e1882),(1,p 0xa92940d14830e1882),(4,p 0xa92940b10830e1882),(1,p 0x12948b10830e1882)] ?_
  decide +kernel

theorem step225402 : Forces 13 101 12 [1,0,5,0,6,8,0,4,11,3,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step147411 : Forces 13 101 11 [1,0,5,0,6,8,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step225398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225399⟩, True.intro⟩, step225400⟩, True.intro⟩, True.intro⟩, step225401⟩, True.intro⟩, step225402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86123 : Forces 13 101 10 [1,0,5,0,6,8,0,4,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step147411
  decide +kernel

theorem step41671 : Forces 13 101 9 [1,0,5,0,6,8,0,4,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step86123
  decide +kernel

theorem step41672 : Forces 13 101 9 [1,0,5,0,6,0,8,4,0,3,7,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step41673 : Forces 13 101 9 [1,0,5,0,6,0,0,4,8,3,7,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step18892 : Forces 13 101 8 [1,0,5,0,6,0,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step41668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41669⟩, True.intro⟩, step41670⟩, True.intro⟩, step41671⟩, step41672⟩, True.intro⟩, step41673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8712 : Forces 13 101 7 [1,0,5,0,6,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step18886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18887⟩, True.intro⟩, step18888⟩, True.intro⟩, step18889⟩, step18890⟩, True.intro⟩, step18891⟩, True.intro⟩, step18892⟩, True.intro⟩
  decide +kernel

theorem step18893 : Forces 13 101 8 [1,0,5,0,0,6,0,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step86124 : Forces 13 101 10 [1,7,5,0,0,6,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step86125 : Forces 13 101 10 [1,7,5,9,0,6,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step147412 : Forces 13 101 11 [1,7,5,0,9,6,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147413 : Forces 13 101 11 [1,7,5,10,9,6,0,4,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step147414 : Forces 13 101 11 [1,7,5,0,9,6,10,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41842082102),(2,p 0xc98b5152928162106),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step147415 : Forces 13 101 11 [1,7,5,0,9,6,0,4,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step147416 : Forces 13 101 11 [1,7,5,0,9,6,0,4,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step86126 : Forces 13 101 10 [1,7,5,0,9,6,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147413⟩, True.intro⟩, True.intro⟩, step147414⟩, True.intro⟩, step147415⟩, True.intro⟩, step147416⟩, True.intro⟩
  decide +kernel

theorem step86127 : Forces 13 101 10 [1,7,5,0,0,6,9,4,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step86128 : Forces 13 101 10 [1,7,5,0,0,6,0,4,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step86129 : Forces 13 101 10 [1,7,5,0,0,6,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step41674 : Forces 13 101 9 [1,7,5,0,0,6,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86125⟩, step86126⟩, True.intro⟩, step86127⟩, True.intro⟩, step86128⟩, True.intro⟩, step86129⟩, True.intro⟩
  decide +kernel

theorem step18894 : Forces 13 101 8 [1,7,5,0,0,6,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41674
  decide +kernel

theorem step18895 : Forces 13 101 8 [1,0,5,7,0,6,0,4,0,3,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step41675 : Forces 13 101 9 [1,0,5,0,7,6,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step41676 : Forces 13 101 9 [1,8,5,0,7,6,0,4,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step41677 : Forces 13 101 9 [1,0,5,8,7,6,0,4,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step41678 : Forces 13 101 9 [1,0,5,0,7,6,8,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41679 : Forces 13 101 9 [1,0,5,0,7,6,0,4,8,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step41680 : Forces 13 101 9 [1,0,5,0,7,6,0,4,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step18896 : Forces 13 101 8 [1,0,5,0,7,6,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41676⟩, True.intro⟩, step41677⟩, True.intro⟩, True.intro⟩, step41678⟩, True.intro⟩, step41679⟩, True.intro⟩, step41680⟩, True.intro⟩
  decide +kernel

theorem step18897 : Forces 13 101 8 [1,0,5,0,0,6,7,4,0,3,0,2] [] Required := by
  refine priced 10000 [(147,p 0x64c5a8c98940c49c624c45120831e3882),(147,p 0x64c5a8c98940c49c624c45120831a3082),(147,p 0x64c5a8c98940a49c524c45120831a3082),(735,p 0x19316a2a525034910830e1882),(589,p 0x64c5a84a5234910830e1882)] ?_
  decide +kernel

theorem step18898 : Forces 13 101 8 [1,0,5,0,0,6,0,4,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f1483162882),(1,p 0x3262d431692641cc3cd1083122082),(1,p 0x64c5a888e730d14840e1882)] ?_
  decide +kernel

theorem step41681 : Forces 13 101 9 [1,0,5,0,0,6,0,4,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step41682 : Forces 13 101 9 [1,8,5,0,0,6,0,4,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41683 : Forces 13 101 9 [1,0,5,8,0,6,0,4,0,3,7,2] [] Required := by
  refine priced 100 [(2,p 0xc98941524e622394818a3122082),(13,p 0xc94941120e61e314814a3122082),(4,p 0x2239cc14a50a1082),(1,p 0x111ce60a1082)] ?_
  decide +kernel

theorem step225403 : Forces 13 101 12 [1,0,5,0,8,6,0,4,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step225404 : Forces 13 101 12 [1,11,5,0,8,6,0,4,0,3,7,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225405 : Forces 13 101 12 [1,0,5,11,8,6,0,4,0,3,7,2] [] Required := by
  refine priced 10002 [(714,p 0x1931282241cc20e5122082),(715,p 0x1929282241cc1ce50e1882),(714,p 0xf1ce60a1082),(714,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step225406 : Forces 13 101 12 [1,0,5,0,8,6,11,4,0,3,7,2] [] Required := by
  refine priced 10000 [(214,p 0x64c4a0624e29261292911c83162882),(143,p 0x1931281493911c83162882),(1786,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step225407 : Forces 13 101 12 [1,0,5,0,8,6,0,4,11,3,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step147417 : Forces 13 101 11 [1,0,5,0,8,6,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step225403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225404⟩, True.intro⟩, step225405⟩, True.intro⟩, True.intro⟩, step225406⟩, True.intro⟩, step225407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86130 : Forces 13 101 10 [1,0,5,0,8,6,0,4,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step147417
  decide +kernel

theorem step41684 : Forces 13 101 9 [1,0,5,0,8,6,0,4,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step86130
  decide +kernel

theorem step41685 : Forces 13 101 9 [1,0,5,0,0,6,8,4,0,3,7,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step41686 : Forces 13 101 9 [1,0,5,0,0,6,0,4,8,3,7,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step18899 : Forces 13 101 8 [1,0,5,0,0,6,0,4,0,3,7,2] [] Required := by
  refine splitGap ?_ step41681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41682⟩, True.intro⟩, step41683⟩, step41684⟩, True.intro⟩, step41685⟩, True.intro⟩, step41686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8713 : Forces 13 101 7 [1,0,5,0,0,6,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step18893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18894⟩, True.intro⟩, step18895⟩, step18896⟩, True.intro⟩, step18897⟩, True.intro⟩, step18898⟩, True.intro⟩, step18899⟩, True.intro⟩
  decide +kernel

theorem step18900 : Forces 13 101 8 [1,0,5,0,0,0,6,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step18901 : Forces 13 101 8 [1,7,5,0,0,0,6,4,0,3,0,2] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c94940a49c8a258a41842082102),(1111,p 0x64c5a8a94940949c89e58a41842082102),(223,p 0x19316a2a52502527227962106),(666,p 0xc98b5094a47962108)] ?_
  decide +kernel

theorem step18902 : Forces 13 101 8 [1,0,5,7,0,0,6,4,0,3,0,2] [] Required := by
  refine priced 9998 [(549,p 0x64c5a8c98940c49caa241481ca3162882),(55,p 0x64c5a8c94940a49c89a294814a3122082),(275,p 0x3262d45494a089a294814a3122082),(247,p 0x64c5a8525244d14a4122082),(275,p 0x64c5a852523cb14a4122082),(247,p 0x3262d414a50a1082)] ?_
  decide +kernel

theorem step41687 : Forces 13 101 9 [1,0,5,0,7,0,6,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step41688 : Forces 13 101 9 [1,8,5,0,7,0,6,4,0,3,0,2] [] Required := by
  refine priced 10002 [(290,p 0x3262d464a4a0524e44831468a41852082902),(507,p 0x3262d464a4a0524e44831458a41842082102),(725,p 0x3262d454a4a04a4e44831458a41842082102),(579,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step41689 : Forces 13 101 9 [1,0,5,8,7,0,6,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41690 : Forces 13 101 9 [1,0,5,0,7,8,6,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41691 : Forces 13 101 9 [1,0,5,0,7,0,6,4,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step41692 : Forces 13 101 9 [1,0,5,0,7,0,6,4,0,3,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step18903 : Forces 13 101 8 [1,0,5,0,7,0,6,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41688⟩, True.intro⟩, step41689⟩, True.intro⟩, step41690⟩, True.intro⟩, True.intro⟩, step41691⟩, True.intro⟩, step41692⟩, True.intro⟩
  decide +kernel

theorem step18904 : Forces 13 101 8 [1,0,5,0,0,7,6,4,0,3,0,2] [] Required := by
  refine priced 10000 [(147,p 0x64c5a8c98940c49c624c45120831e3882),(147,p 0x64c5a8c98940c49c624c45120831a3082),(147,p 0x64c5a8c98940a49c524c45120831a3082),(735,p 0x19316a2a525034910830e1882),(589,p 0x64c5a84a5234910830e1882)] ?_
  decide +kernel

theorem step18905 : Forces 13 101 8 [1,0,5,0,0,0,6,4,7,3,0,2] [] Required := by
  refine collision 6 8 8 10 10 ?_
  decide +kernel

theorem step18906 : Forces 13 101 8 [1,0,5,0,0,0,6,4,0,3,7,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step8714 : Forces 13 101 7 [1,0,5,0,0,0,6,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step18900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18901⟩, True.intro⟩, step18902⟩, step18903⟩, step18904⟩, True.intro⟩, True.intro⟩, step18905⟩, True.intro⟩, step18906⟩, True.intro⟩
  decide +kernel

theorem step8715 : Forces 13 101 7 [1,0,5,0,0,0,0,4,6,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f1483162882),(1,p 0x64c5a862d24d13cd1083122082),(1,p 0xc98b5113cd14840e1882)] ?_
  decide +kernel

theorem step18907 : Forces 13 101 8 [1,0,5,0,0,0,0,4,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step18908 : Forces 13 101 8 [1,7,5,0,0,0,0,4,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18909 : Forces 13 101 8 [1,0,5,7,0,0,0,4,0,3,6,2] [] Required := by
  refine priced 10002 [(673,p 0x1931282a8a2314818a3162882),(385,p 0x1931282289a314814a3122082),(192,p 0x12949144d14a40e1882),(769,p 0x44f14a50a1082)] ?_
  decide +kernel

theorem step147418 : Forces 13 101 11 [1,0,5,0,7,0,0,4,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step147419 : Forces 13 101 11 [1,10,5,0,7,0,0,4,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step147420 : Forces 13 101 11 [1,0,5,10,7,0,0,4,0,3,6,2] [] Required := by
  refine priced 9998 [(769,p 0xc989415448314398818c3162882),(769,p 0x2a4a5044f18c50e1882),(385,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step318566 : Forces 13 101 13 [1,0,5,0,7,10,0,4,0,3,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step318567 : Forces 13 101 13 [1,12,5,0,7,10,0,4,0,3,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step318568 : Forces 13 101 13 [1,0,5,12,7,10,0,4,0,3,6,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step387549 : Forces 13 101 14 [1,0,5,0,7,10,12,4,0,3,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step441383 : Forces 13 101 16 [1,13,5,0,7,10,12,4,0,3,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step441384 : Forces 13 101 16 [1,13,5,15,7,10,12,4,0,3,6,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step441385 : Forces 13 101 16 [1,13,5,0,7,10,12,4,15,3,6,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step424365 : Forces 13 101 15 [1,13,5,0,7,10,12,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step441383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387550 : Forces 13 101 14 [1,13,5,0,7,10,12,4,0,3,6,2] [] Required := by
  refine advance 0 2 ?_ step424365
  decide +kernel

theorem step387551 : Forces 13 101 14 [1,0,5,13,7,10,12,4,0,3,6,2] [] Required := by
  refine priced 10000 [(833,p 0x3262502927162882),(834,p 0x29290e1882)] ?_
  decide +kernel

theorem step387552 : Forces 13 101 14 [1,0,5,0,7,10,12,4,13,3,6,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step318569 : Forces 13 101 13 [1,0,5,0,7,10,12,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step387549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387550⟩, True.intro⟩, step387551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318570 : Forces 13 101 13 [1,0,5,0,7,10,0,4,12,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step225408 : Forces 13 101 12 [1,0,5,0,7,10,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step318566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318567⟩, True.intro⟩, step318568⟩, True.intro⟩, True.intro⟩, step318569⟩, True.intro⟩, step318570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147421 : Forces 13 101 11 [1,0,5,0,7,10,0,4,0,3,6,2] [] Required := by
  refine advance 9 12 ?_ step225408
  decide +kernel

theorem step147422 : Forces 13 101 11 [1,0,5,0,7,0,10,4,0,3,6,2] [] Required := by
  refine priced 10000 [(333,p 0xc98940a49c890628f1883162882),(667,p 0xc98940a49c890628d1483122082),(1667,p 0x318c10840a1082),(666,p 0x318c)] ?_
  decide +kernel

theorem step147423 : Forces 13 101 11 [1,0,5,0,7,0,0,4,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step86131 : Forces 13 101 10 [1,0,5,0,7,0,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step147418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147419⟩, True.intro⟩, step147420⟩, True.intro⟩, step147421⟩, step147422⟩, True.intro⟩, step147423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41693 : Forces 13 101 9 [1,0,5,0,7,0,0,4,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step86131
  decide +kernel

theorem step18910 : Forces 13 101 8 [1,0,5,0,7,0,0,4,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41693
  decide +kernel

theorem step18911 : Forces 13 101 8 [1,0,5,0,0,7,0,4,0,3,6,2] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step18912 : Forces 13 101 8 [1,0,5,0,0,0,7,4,0,3,6,2] [] Required := by
  refine collision 6 8 9 12 11 ?_
  decide +kernel

theorem step18913 : Forces 13 101 8 [1,0,5,0,0,0,0,4,7,3,6,2] [] Required := by
  refine collision 7 9 9 12 11 ?_
  decide +kernel

theorem step8716 : Forces 13 101 7 [1,0,5,0,0,0,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step18907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18908⟩, True.intro⟩, step18909⟩, step18910⟩, step18911⟩, step18912⟩, True.intro⟩, step18913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3292 : Forces 13 101 6 [1,0,5,0,0,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step8709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8710⟩, True.intro⟩, step8711⟩, step8712⟩, step8713⟩, step8714⟩, True.intro⟩, step8715⟩, True.intro⟩, step8716⟩, True.intro⟩
  decide +kernel

end Pure13L101
