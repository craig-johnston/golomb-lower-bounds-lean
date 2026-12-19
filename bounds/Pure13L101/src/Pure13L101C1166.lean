import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16178 : Forces 13 101 8 [1,0,6,0,3,0,0,4,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step76564 : Forces 13 101 10 [1,7,6,0,3,0,0,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76565 : Forces 13 101 10 [1,7,6,9,3,0,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step136688 : Forces 13 101 11 [1,7,6,0,3,9,0,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step136689 : Forces 13 101 11 [1,7,6,10,3,9,0,4,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136690 : Forces 13 101 11 [1,7,6,0,3,9,10,4,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step136691 : Forces 13 101 11 [1,7,6,0,3,9,0,4,10,5,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step136692 : Forces 13 101 11 [1,7,6,0,3,9,0,4,0,5,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step76566 : Forces 13 101 10 [1,7,6,0,3,9,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step136688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136689⟩, True.intro⟩, True.intro⟩, step136690⟩, True.intro⟩, step136691⟩, True.intro⟩, step136692⟩, True.intro⟩
  decide +kernel

theorem step76567 : Forces 13 101 10 [1,7,6,0,3,0,9,4,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step76568 : Forces 13 101 10 [1,7,6,0,3,0,0,4,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step76569 : Forces 13 101 10 [1,7,6,0,3,0,0,4,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step36130 : Forces 13 101 9 [1,7,6,0,3,0,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step76564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76565⟩, True.intro⟩, step76566⟩, step76567⟩, True.intro⟩, step76568⟩, True.intro⟩, step76569⟩, True.intro⟩
  decide +kernel

theorem step16179 : Forces 13 101 8 [1,7,6,0,3,0,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step36130
  decide +kernel

theorem step16180 : Forces 13 101 8 [1,0,6,7,3,0,0,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step36131 : Forces 13 101 9 [1,0,6,0,3,7,0,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step213420 : Forces 13 101 12 [1,8,6,0,3,7,0,4,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step213421 : Forces 13 101 12 [1,8,6,11,3,7,0,4,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213422 : Forces 13 101 12 [1,8,6,0,3,7,11,4,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step213423 : Forces 13 101 12 [1,8,6,0,3,7,0,4,11,5,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step306095 : Forces 13 101 13 [1,8,6,0,3,7,0,4,0,5,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step306096 : Forces 13 101 13 [1,8,6,12,3,7,0,4,0,5,11,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step306097 : Forces 13 101 13 [1,8,6,0,3,7,12,4,0,5,11,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step306098 : Forces 13 101 13 [1,8,6,0,3,7,0,4,12,5,11,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step213424 : Forces 13 101 12 [1,8,6,0,3,7,0,4,0,5,11,2] [] Required := by
  refine splitGap ?_ step306095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306096⟩, True.intro⟩, True.intro⟩, step306097⟩, True.intro⟩, step306098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136693 : Forces 13 101 11 [1,8,6,0,3,7,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step213420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213421⟩, True.intro⟩, True.intro⟩, step213422⟩, True.intro⟩, step213423⟩, True.intro⟩, step213424⟩, True.intro⟩
  decide +kernel

theorem step76570 : Forces 13 101 10 [1,8,6,0,3,7,0,4,0,5,0,2] [] Required := by
  refine advance 4 6 ?_ step136693
  decide +kernel

theorem step36132 : Forces 13 101 9 [1,8,6,0,3,7,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step76570
  decide +kernel

theorem step36133 : Forces 13 101 9 [1,0,6,8,3,7,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step36134 : Forces 13 101 9 [1,0,6,0,3,7,8,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36135 : Forces 13 101 9 [1,0,6,0,3,7,0,4,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step36136 : Forces 13 101 9 [1,0,6,0,3,7,0,4,0,5,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16181 : Forces 13 101 8 [1,0,6,0,3,7,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step36131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36132⟩, True.intro⟩, step36133⟩, True.intro⟩, True.intro⟩, step36134⟩, True.intro⟩, step36135⟩, True.intro⟩, step36136⟩, True.intro⟩
  decide +kernel

theorem step36137 : Forces 13 101 9 [1,0,6,0,3,0,7,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step136694 : Forces 13 101 11 [1,8,6,0,3,0,7,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136695 : Forces 13 101 11 [1,8,6,10,3,0,7,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step136696 : Forces 13 101 11 [1,8,6,0,3,10,7,4,0,5,0,2] [] Required := by
  refine priced 9998 [(93,p 0x19316a326250312718930c494a9041882084102),(185,p 0x19316a326250312718930c494a9041872083902),(92,p 0x19316a326250292714930a49489041872083902),(1297,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step136697 : Forces 13 101 11 [1,8,6,0,3,0,7,4,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step136698 : Forces 13 101 11 [1,8,6,0,3,0,7,4,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step76571 : Forces 13 101 10 [1,8,6,0,3,0,7,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step136694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136695⟩, True.intro⟩, step136696⟩, True.intro⟩, True.intro⟩, step136697⟩, True.intro⟩, step136698⟩, True.intro⟩
  decide +kernel

theorem step36138 : Forces 13 101 9 [1,8,6,0,3,0,7,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step76571
  decide +kernel

theorem step36139 : Forces 13 101 9 [1,0,6,8,3,0,7,4,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step36140 : Forces 13 101 9 [1,0,6,0,3,8,7,4,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step36141 : Forces 13 101 9 [1,0,6,0,3,0,7,4,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step76572 : Forces 13 101 10 [1,0,6,0,3,0,7,4,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step76573 : Forces 13 101 10 [1,9,6,0,3,0,7,4,0,5,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step76574 : Forces 13 101 10 [1,0,6,9,3,0,7,4,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step76575 : Forces 13 101 10 [1,0,6,0,3,9,7,4,0,5,8,2] [] Required := by
  refine priced 8 [(1,p 0x15252812938d14830e1882),(1,p 0x15252812938b10830e1882)] ?_
  decide +kernel

theorem step76576 : Forces 13 101 10 [1,0,6,0,3,0,7,4,9,5,8,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step36142 : Forces 13 101 9 [1,0,6,0,3,0,7,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step76572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76573⟩, True.intro⟩, step76574⟩, True.intro⟩, step76575⟩, True.intro⟩, True.intro⟩, step76576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16182 : Forces 13 101 8 [1,0,6,0,3,0,7,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step36137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36138⟩, True.intro⟩, step36139⟩, True.intro⟩, step36140⟩, True.intro⟩, True.intro⟩, step36141⟩, True.intro⟩, step36142⟩, True.intro⟩
  decide +kernel

theorem step16183 : Forces 13 101 8 [1,0,6,0,3,0,0,4,7,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step36143 : Forces 13 101 9 [1,0,6,0,3,0,0,4,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step36144 : Forces 13 101 9 [1,8,6,0,3,0,0,4,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step36145 : Forces 13 101 9 [1,0,6,8,3,0,0,4,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step136699 : Forces 13 101 11 [1,0,6,0,3,8,0,4,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136700 : Forces 13 101 11 [1,10,6,0,3,8,0,4,0,5,7,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step136701 : Forces 13 101 11 [1,0,6,10,3,8,0,4,0,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step136702 : Forces 13 101 11 [1,0,6,0,3,8,10,4,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step136703 : Forces 13 101 11 [1,0,6,0,3,8,0,4,10,5,7,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step76577 : Forces 13 101 10 [1,0,6,0,3,8,0,4,0,5,7,2] [] Required := by
  refine splitGap ?_ step136699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136700⟩, True.intro⟩, step136701⟩, True.intro⟩, True.intro⟩, step136702⟩, True.intro⟩, step136703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36146 : Forces 13 101 9 [1,0,6,0,3,8,0,4,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step76577
  decide +kernel

theorem step36147 : Forces 13 101 9 [1,0,6,0,3,0,8,4,0,5,7,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step36148 : Forces 13 101 9 [1,0,6,0,3,0,0,4,8,5,7,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step16184 : Forces 13 101 8 [1,0,6,0,3,0,0,4,0,5,7,2] [] Required := by
  refine splitGap ?_ step36143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36144⟩, True.intro⟩, step36145⟩, True.intro⟩, step36146⟩, step36147⟩, True.intro⟩, step36148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7435 : Forces 13 101 7 [1,0,6,0,3,0,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step16178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16179⟩, True.intro⟩, step16180⟩, True.intro⟩, step16181⟩, step16182⟩, True.intro⟩, step16183⟩, True.intro⟩, step16184⟩, True.intro⟩
  decide +kernel

theorem step7436 : Forces 13 101 7 [1,0,0,6,3,0,0,4,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51931282a89062883106962882)] ?_
  decide +kernel

theorem step16185 : Forces 13 101 8 [1,0,0,0,3,6,0,4,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step136704 : Forces 13 101 11 [1,7,0,0,3,6,0,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step136705 : Forces 13 101 11 [1,7,10,0,3,6,0,4,0,5,0,2] [] Required := by
  refine priced 10004 [(370,p 0x3262d464c4a0b94730a39488e41862083102),(186,p 0x3262d464c4a0a94730939488c41862083102),(185,p 0x3262d464c4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step136706 : Forces 13 101 11 [1,7,0,10,3,6,0,4,0,5,0,2] [] Required := by
  refine priced 21 [(1,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step136707 : Forces 13 101 11 [1,7,0,0,3,6,10,4,0,5,0,2] [] Required := by
  refine priced 9998 [(93,p 0x3262d464c4a0624e312618929544818840c2),(185,p 0x3262d464c4a0624e312618929544718838c2),(92,p 0x3262d464c4a0524e292614929144718838c2),(1297,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step136708 : Forces 13 101 11 [1,7,0,0,3,6,0,4,10,5,0,2] [] Required := by
  refine priced 9997 [(714,p 0x3262d4316918b41528e612728f34618830c2),(357,p 0x19316a16b4911ce60e728b1c318818c2),(358,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step213425 : Forces 13 101 12 [1,7,0,0,3,6,0,4,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step378892 : Forces 13 101 14 [1,7,11,0,3,6,0,4,0,5,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step378893 : Forces 13 101 14 [1,7,11,13,3,6,0,4,0,5,10,2] [] Required := by
  refine priced 10001 [(335,p 0x64c4a0992730839441c8),(439,p 0x3262504c939841ca),(105,p 0x32625044839841ca),(167,p 0x1525282241cc),(460,p 0x1325282241cc)] ?_
  decide +kernel

theorem step378894 : Forces 13 101 14 [1,7,11,0,3,6,13,4,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step378895 : Forces 13 101 14 [1,7,11,0,3,6,0,4,13,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step306099 : Forces 13 101 13 [1,7,11,0,3,6,0,4,0,5,10,2] [] Required := by
  refine splitGap ?_ step378892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378893⟩, True.intro⟩, True.intro⟩, step378894⟩, True.intro⟩, step378895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213426 : Forces 13 101 12 [1,7,11,0,3,6,0,4,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step306099
  decide +kernel

theorem step213427 : Forces 13 101 12 [1,7,0,11,3,6,0,4,0,5,10,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0a94730939441c834618830c2),(435,p 0x64c4a0a92730839441c834618830c2),(218,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step213428 : Forces 13 101 12 [1,7,0,0,3,6,11,4,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step213429 : Forces 13 101 12 [1,7,0,0,3,6,0,4,11,5,10,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step136709 : Forces 13 101 11 [1,7,0,0,3,6,0,4,0,5,10,2] [] Required := by
  refine splitGap ?_ step213425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213426⟩, step213427⟩, True.intro⟩, True.intro⟩, step213428⟩, True.intro⟩, step213429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76578 : Forces 13 101 10 [1,7,0,0,3,6,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step136704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136705⟩, step136706⟩, True.intro⟩, True.intro⟩, step136707⟩, True.intro⟩, step136708⟩, True.intro⟩, step136709⟩, True.intro⟩
  decide +kernel

theorem step36149 : Forces 13 101 9 [1,7,0,0,3,6,0,4,0,5,0,2] [] Required := by
  refine advance 4 6 ?_ step76578
  decide +kernel

theorem step16186 : Forces 13 101 8 [1,7,0,0,3,6,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step36149
  decide +kernel

theorem step36150 : Forces 13 101 9 [1,0,7,0,3,6,0,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step36151 : Forces 13 101 9 [1,8,7,0,3,6,0,4,0,5,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step36152 : Forces 13 101 9 [1,0,7,8,3,6,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step36153 : Forces 13 101 9 [1,0,7,0,3,6,8,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36154 : Forces 13 101 9 [1,0,7,0,3,6,0,4,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step36155 : Forces 13 101 9 [1,0,7,0,3,6,0,4,0,5,8,2] [] Required := by
  refine priced 40 [(1,p 0xc98941524e610728d1883162882),(1,p 0xc98941320e610728d1883162882),(4,p 0xb94941120e610728d14830e1882),(4,p 0xa1082)] ?_
  decide +kernel

theorem step16187 : Forces 13 101 8 [1,0,7,0,3,6,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step36150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36151⟩, True.intro⟩, step36152⟩, True.intro⟩, True.intro⟩, step36153⟩, True.intro⟩, step36154⟩, True.intro⟩, step36155⟩, True.intro⟩
  decide +kernel

theorem step16188 : Forces 13 101 8 [1,0,0,7,3,6,0,4,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step16189 : Forces 13 101 8 [1,0,0,0,3,6,7,4,0,5,0,2] [] Required := by
  refine priced 10002 [(75,p 0x3262d464c4a0524e25261e6962882),(298,p 0x3262d464c4a0524e25261e5962882),(75,p 0x3262d464c4a04a4e25261e5962882),(74,p 0x19316a32625025271e5962882),(299,p 0x19316a32625025271a5962882),(75,p 0xc98b51929281a5961882),(149,p 0xc98b51525281a38e1882),(373,p 0x3262d429291638e1882),(149,p 0x3262d425291638e1882),(75,p 0x19316a0a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step16190 : Forces 13 101 8 [1,0,0,0,3,6,0,4,7,5,0,2] [] Required := by
  refine priced 10002 [(75,p 0x64c5a862d231682a49cc20e51e6962882),(298,p 0x64c5a862d231682a49cc20e51e5962882),(75,p 0x64c5a862d231682649cc20e51e5962882),(74,p 0x64c5a862d231682641cc20e51e5962882),(299,p 0x64c5a862d231682641cc20e51a5962882),(75,p 0x3262d431692241cc20e51a5961882),(149,p 0x19316a2239cc1ce51a38e1882),(373,p 0x19316a2239cc1ce51638e1882),(149,p 0xc98b50f1ce61638e1882),(75,p 0x3262d41ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step16191 : Forces 13 101 8 [1,0,0,0,3,6,0,4,0,5,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7437 : Forces 13 101 7 [1,0,0,0,3,6,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step16185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16186⟩, step16187⟩, step16188⟩, True.intro⟩, True.intro⟩, step16189⟩, True.intro⟩, step16190⟩, True.intro⟩, step16191⟩, True.intro⟩
  decide +kernel

theorem step16192 : Forces 13 101 8 [1,0,0,0,3,0,6,4,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step76579 : Forces 13 101 10 [1,7,0,0,3,0,6,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213430 : Forces 13 101 12 [1,7,9,0,3,0,6,4,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step213431 : Forces 13 101 12 [1,7,9,11,3,0,6,4,0,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x3262d464a4a0524e4483143988)] ?_
  decide +kernel

theorem step213432 : Forces 13 101 12 [1,7,9,0,3,11,6,4,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step213433 : Forces 13 101 12 [1,7,9,0,3,0,6,4,11,5,0,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step213434 : Forces 13 101 12 [1,7,9,0,3,0,6,4,0,5,11,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step136710 : Forces 13 101 11 [1,7,9,0,3,0,6,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step213430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213431⟩, True.intro⟩, step213432⟩, True.intro⟩, True.intro⟩, step213433⟩, True.intro⟩, step213434⟩, True.intro⟩
  decide +kernel

theorem step76580 : Forces 13 101 10 [1,7,9,0,3,0,6,4,0,5,0,2] [] Required := by
  refine advance 6 8 ?_ step136710
  decide +kernel

theorem step76581 : Forces 13 101 10 [1,7,0,9,3,0,6,4,0,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2),(1,p 0x62d6)] ?_
  decide +kernel

theorem step76582 : Forces 13 101 10 [1,7,0,0,3,9,6,4,0,5,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76583 : Forces 13 101 10 [1,7,0,0,3,0,6,4,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step306100 : Forces 13 101 13 [1,7,0,0,3,0,6,4,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step378896 : Forces 13 101 14 [1,7,12,0,3,0,6,4,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378897 : Forces 13 101 14 [1,7,12,13,3,0,6,4,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step378898 : Forces 13 101 14 [1,7,12,0,3,13,6,4,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step378899 : Forces 13 101 14 [1,7,12,0,3,0,6,4,13,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step306101 : Forces 13 101 13 [1,7,12,0,3,0,6,4,0,5,9,2] [] Required := by
  refine splitGap ?_ step378896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378897⟩, True.intro⟩, step378898⟩, True.intro⟩, True.intro⟩, step378899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306102 : Forces 13 101 13 [1,7,0,12,3,0,6,4,0,5,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step306103 : Forces 13 101 13 [1,7,0,0,3,12,6,4,0,5,9,2] [] Required := by
  refine priced 33 [(1,p 0x64c4a0624e2d261492912c518828c2),(8,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step306104 : Forces 13 101 13 [1,7,0,0,3,0,6,4,12,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step213435 : Forces 13 101 12 [1,7,0,0,3,0,6,4,0,5,9,2] [] Required := by
  refine splitGap ?_ step306100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306101⟩, step306102⟩, True.intro⟩, step306103⟩, True.intro⟩, True.intro⟩, step306104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136711 : Forces 13 101 11 [1,7,0,0,3,0,6,4,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step213435
  decide +kernel

theorem step76584 : Forces 13 101 10 [1,7,0,0,3,0,6,4,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step136711
  decide +kernel

theorem step36156 : Forces 13 101 9 [1,7,0,0,3,0,6,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step76579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76580⟩, step76581⟩, True.intro⟩, step76582⟩, True.intro⟩, True.intro⟩, step76583⟩, True.intro⟩, step76584⟩, True.intro⟩
  decide +kernel

theorem step16193 : Forces 13 101 8 [1,7,0,0,3,0,6,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step36156
  decide +kernel

theorem step36157 : Forces 13 101 9 [1,0,7,0,3,0,6,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step36158 : Forces 13 101 9 [1,8,7,0,3,0,6,4,0,5,0,2] [] Required := by
  refine priced 9998 [(769,p 0x3262d464a4a0524e44831468a41852082902),(769,p 0xc98b515292812939120c5162906),(2308,p 0x5ad6)] ?_
  decide +kernel

theorem step36159 : Forces 13 101 9 [1,0,7,8,3,0,6,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step36160 : Forces 13 101 9 [1,0,7,0,3,8,6,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36161 : Forces 13 101 9 [1,0,7,0,3,0,6,4,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step36162 : Forces 13 101 9 [1,0,7,0,3,0,6,4,0,5,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step16194 : Forces 13 101 8 [1,0,7,0,3,0,6,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step36157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36158⟩, True.intro⟩, step36159⟩, True.intro⟩, step36160⟩, True.intro⟩, True.intro⟩, step36161⟩, True.intro⟩, step36162⟩, True.intro⟩
  decide +kernel

theorem step16195 : Forces 13 101 8 [1,0,0,7,3,0,6,4,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 10 ?_
  decide +kernel

theorem step16196 : Forces 13 101 8 [1,0,0,0,3,7,6,4,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 10 ?_
  decide +kernel

theorem step16197 : Forces 13 101 8 [1,0,0,0,3,0,6,4,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step16198 : Forces 13 101 8 [1,0,0,0,3,0,6,4,0,5,7,2] [] Required := by
  refine priced 10003 [(702,p 0x19312818939324c5227962882),(87,p 0x12948f1cc51638e1882),(88,p 0x12948f18c51638a1082),(263,p 0x18c61638a1082),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step7438 : Forces 13 101 7 [1,0,0,0,3,0,6,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step16192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16193⟩, step16194⟩, step16195⟩, True.intro⟩, step16196⟩, True.intro⟩, True.intro⟩, step16197⟩, True.intro⟩, step16198⟩, True.intro⟩
  decide +kernel

theorem step7439 : Forces 13 101 7 [1,0,0,0,3,0,0,4,6,5,0,2] [] Required := by
  refine priced 10002 [(75,p 0xc98b50c5a462d055320c51e6962882),(298,p 0xc98b50c5a462d055320c51e5962882),(75,p 0xc98b50c5a462d04d320c51e5962882),(74,p 0xc98b50c5a462d04d120c51e5962882),(299,p 0xc98b50c5a462d04d120c51a5962882),(75,p 0x64c5a862d245120c51a5961882),(149,p 0x3262d444f1cc51a38e1882),(373,p 0x3262d444f1cc51638e1882),(149,p 0x3262d43cf18c51638e1882),(75,p 0x3262d41ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step16199 : Forces 13 101 8 [1,0,0,0,3,0,0,4,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step16200 : Forces 13 101 8 [1,7,0,0,3,0,0,4,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step76585 : Forces 13 101 10 [1,0,7,0,3,0,0,4,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step76586 : Forces 13 101 10 [1,9,7,0,3,0,0,4,0,5,6,2] [] Required := by
  refine priced 9998 [(833,p 0xc98941544831468c41852082902),(834,p 0x99294113463142108),(833,p 0x113463142108)] ?_
  decide +kernel

theorem step76587 : Forces 13 101 10 [1,0,7,9,3,0,0,4,0,5,6,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step136712 : Forces 13 101 11 [1,0,7,0,3,9,0,4,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136713 : Forces 13 101 11 [1,10,7,0,3,9,0,4,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step136714 : Forces 13 101 11 [1,0,7,10,3,9,0,4,0,5,6,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136715 : Forces 13 101 11 [1,0,7,0,3,9,10,4,0,5,6,2] [] Required := by
  refine priced 10000 [(714,p 0x19292812938d14830e1882),(1607,p 0xa92940b14830e1882),(179,p 0x25290e1882)] ?_
  decide +kernel

theorem step136716 : Forces 13 101 11 [1,0,7,0,3,9,0,4,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step76588 : Forces 13 101 10 [1,0,7,0,3,9,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step136712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136713⟩, True.intro⟩, step136714⟩, True.intro⟩, True.intro⟩, step136715⟩, True.intro⟩, step136716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76589 : Forces 13 101 10 [1,0,7,0,3,0,9,4,0,5,6,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step76590 : Forces 13 101 10 [1,0,7,0,3,0,0,4,9,5,6,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step36163 : Forces 13 101 9 [1,0,7,0,3,0,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step76585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76586⟩, True.intro⟩, step76587⟩, True.intro⟩, step76588⟩, step76589⟩, True.intro⟩, step76590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16201 : Forces 13 101 8 [1,0,7,0,3,0,0,4,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step36163
  decide +kernel

theorem step16202 : Forces 13 101 8 [1,0,0,7,3,0,0,4,0,5,6,2] [] Required := by
  refine priced 10003 [(57,p 0x1931283299262883106962882),(227,p 0x1931282e89062883106962882),(511,p 0x1931282689062883106962882),(228,p 0x1931282689062873105962882),(57,p 0x4a5244d18c50a1082),(170,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step16203 : Forces 13 101 8 [1,0,0,0,3,7,0,4,0,5,6,2] [] Required := by
  refine priced 9998 [(333,p 0x1931282641cc20e51a6962882),(1000,p 0x192d282241cc20e51a58e1882),(1667,p 0x1ce71238a1082)] ?_
  decide +kernel

theorem step16204 : Forces 13 101 8 [1,0,0,0,3,0,7,4,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step16205 : Forces 13 101 8 [1,0,0,0,3,0,0,4,7,5,6,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step7440 : Forces 13 101 7 [1,0,0,0,3,0,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step16199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16200⟩, step16201⟩, step16202⟩, True.intro⟩, step16203⟩, step16204⟩, True.intro⟩, step16205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7441 : Forces 13 101 7 [1,0,0,0,3,0,0,4,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step7442 : Forces 13 101 7 [1,6,0,0,3,0,0,4,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

end Pure13L101
