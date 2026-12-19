import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5967 : Forces 13 101 7 [1,0,0,0,0,5,0,2,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939889e5962882),(1,p 0x19316a324a504c839879a4922082),(1,p 0x19316a264a5044739869638e1882)] ?_
  decide +kernel

theorem step28315 : Forces 13 101 9 [1,6,0,0,0,5,0,2,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60675 : Forces 13 101 10 [1,6,8,0,0,5,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step60676 : Forces 13 101 10 [1,6,8,9,0,5,0,2,0,4,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step60677 : Forces 13 101 10 [1,6,8,0,9,5,0,2,0,4,0,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step60678 : Forces 13 101 10 [1,6,8,0,0,5,9,2,0,4,0,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step60679 : Forces 13 101 10 [1,6,8,0,0,5,0,2,9,4,0,3] [] Required := by
  refine collision 0 3 7 10 15 ?_
  decide +kernel

theorem step60680 : Forces 13 101 10 [1,6,8,0,0,5,0,2,0,4,9,3] [] Required := by
  refine priced 10000 [(833,p 0xa94941120e61a68841842082102),(1667,p 0x2a52504483986962106)] ?_
  decide +kernel

theorem step28316 : Forces 13 101 9 [1,6,8,0,0,5,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60676⟩, step60677⟩, True.intro⟩, step60678⟩, True.intro⟩, step60679⟩, True.intro⟩, step60680⟩, True.intro⟩
  decide +kernel

theorem step60681 : Forces 13 101 10 [1,6,0,8,0,5,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60682 : Forces 13 101 10 [1,6,9,8,0,5,0,2,0,4,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step60683 : Forces 13 101 10 [1,6,0,8,9,5,0,2,0,4,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60684 : Forces 13 101 10 [1,6,0,8,0,5,9,2,0,4,0,3] [] Required := by
  refine priced 5000 [(263,p 0x3262d464c4a05a4e292622414834518828c2),(329,p 0xc98b51529281e314824418820c2),(66,p 0xc98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step60685 : Forces 13 101 10 [1,6,0,8,0,5,0,2,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113216 : Forces 13 101 11 [1,6,0,8,0,5,0,2,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113217 : Forces 13 101 11 [1,6,10,8,0,5,0,2,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step113218 : Forces 13 101 11 [1,6,0,8,10,5,0,2,0,4,9,3] [] Required := by
  refine priced 9998 [(417,p 0x64c4a0b94730939441c834618830c2),(416,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step113219 : Forces 13 101 11 [1,6,0,8,0,5,10,2,0,4,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step113220 : Forces 13 101 11 [1,6,0,8,0,5,0,2,10,4,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60686 : Forces 13 101 10 [1,6,0,8,0,5,0,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step113216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113217⟩, True.intro⟩, step113218⟩, True.intro⟩, step113219⟩, True.intro⟩, step113220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28317 : Forces 13 101 9 [1,6,0,8,0,5,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60682⟩, True.intro⟩, step60683⟩, True.intro⟩, step60684⟩, True.intro⟩, step60685⟩, True.intro⟩, step60686⟩, True.intro⟩
  decide +kernel

theorem step60687 : Forces 13 101 10 [1,6,0,0,8,5,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step113221 : Forces 13 101 11 [1,6,9,0,8,5,0,2,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step113222 : Forces 13 101 11 [1,6,9,10,8,5,0,2,0,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step113223 : Forces 13 101 11 [1,6,9,0,8,5,10,2,0,4,0,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step113224 : Forces 13 101 11 [1,6,9,0,8,5,0,2,10,4,0,3] [] Required := by
  refine collision 0 3 7 10 16 ?_
  decide +kernel

theorem step113225 : Forces 13 101 11 [1,6,9,0,8,5,0,2,0,4,10,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step60688 : Forces 13 101 10 [1,6,9,0,8,5,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step113221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113222⟩, True.intro⟩, True.intro⟩, step113223⟩, True.intro⟩, step113224⟩, True.intro⟩, step113225⟩, True.intro⟩
  decide +kernel

theorem step60689 : Forces 13 101 10 [1,6,0,9,8,5,0,2,0,4,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60690 : Forces 13 101 10 [1,6,0,0,8,5,9,2,0,4,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60691 : Forces 13 101 10 [1,6,0,0,8,5,0,2,9,4,0,3] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step60692 : Forces 13 101 10 [1,6,0,0,8,5,0,2,0,4,9,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step28318 : Forces 13 101 9 [1,6,0,0,8,5,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60688⟩, step60689⟩, True.intro⟩, True.intro⟩, step60690⟩, True.intro⟩, step60691⟩, True.intro⟩, step60692⟩, True.intro⟩
  decide +kernel

theorem step28319 : Forces 13 101 9 [1,6,0,0,0,5,8,2,0,4,0,3] [] Required := by
  refine priced 10002 [(383,p 0x64c5a8c98940b49c524c45134518828c2),(43,p 0x64c5a8c98940a49c524c44d2c418820c2),(595,p 0x3262d454a4a04a4e44d24418820c2),(766,p 0x19316a264a503491c318818c2),(766,p 0xb5ac2108)] ?_
  decide +kernel

theorem step28320 : Forces 13 101 9 [1,6,0,0,0,5,0,2,8,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60693 : Forces 13 101 10 [1,6,0,0,0,5,0,2,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60694 : Forces 13 101 10 [1,6,9,0,0,5,0,2,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step113226 : Forces 13 101 11 [1,6,0,9,0,5,0,2,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113227 : Forces 13 101 11 [1,6,10,9,0,5,0,2,0,4,8,3] [] Required := by
  refine priced 10000 [(714,p 0x1931282241cc4462902946),(1429,p 0xa92941120e61a2948),(714,p 0x294a)] ?_
  decide +kernel

theorem step113228 : Forces 13 101 11 [1,6,0,9,10,5,0,2,0,4,8,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step113229 : Forces 13 101 11 [1,6,0,9,0,5,10,2,0,4,8,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step113230 : Forces 13 101 11 [1,6,0,9,0,5,0,2,10,4,8,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60695 : Forces 13 101 10 [1,6,0,9,0,5,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step113226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113227⟩, True.intro⟩, step113228⟩, True.intro⟩, step113229⟩, True.intro⟩, step113230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113231 : Forces 13 101 11 [1,6,0,0,9,5,0,2,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step358113 : Forces 13 101 14 [1,6,10,0,9,5,0,2,0,4,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step450530 : Forces 13 101 19 [1,6,10,13,9,5,0,2,0,4,8,3] [18] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step450531 : Forces 13 101 19 [1,6,10,13,9,5,18,2,0,4,8,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step450532 : Forces 13 101 19 [1,6,10,13,9,5,0,2,18,4,8,3] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step449391 : Forces 13 101 18 [1,6,10,13,9,5,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step450530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450531⟩, True.intro⟩, step450532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445129 : Forces 13 101 17 [1,6,10,13,9,5,0,2,0,4,8,3] [] Required := by
  refine advance 0 3 ?_ step449391
  decide +kernel

theorem step434021 : Forces 13 101 16 [1,6,10,13,9,5,0,2,0,4,8,3] [] Required := by
  refine advance 1 3 ?_ step445129
  decide +kernel

theorem step408423 : Forces 13 101 15 [1,6,10,13,9,5,0,2,0,4,8,3] [] Required := by
  refine advance 9 12 ?_ step434021
  decide +kernel

theorem step358114 : Forces 13 101 14 [1,6,10,13,9,5,0,2,0,4,8,3] [] Required := by
  refine advance 4 6 ?_ step408423
  decide +kernel

theorem step358115 : Forces 13 101 14 [1,6,10,0,9,5,13,2,0,4,8,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358116 : Forces 13 101 14 [1,6,10,0,9,5,0,2,13,4,8,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step268663 : Forces 13 101 13 [1,6,10,0,9,5,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step358113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358114⟩, True.intro⟩, True.intro⟩, step358115⟩, True.intro⟩, step358116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180825 : Forces 13 101 12 [1,6,10,0,9,5,0,2,0,4,8,3] [] Required := by
  refine advance 9 11 ?_ step268663
  decide +kernel

theorem step113232 : Forces 13 101 11 [1,6,10,0,9,5,0,2,0,4,8,3] [] Required := by
  refine advance 10 12 ?_ step180825
  decide +kernel

theorem step113233 : Forces 13 101 11 [1,6,0,10,9,5,0,2,0,4,8,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step113234 : Forces 13 101 11 [1,6,0,0,9,5,10,2,0,4,8,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step113235 : Forces 13 101 11 [1,6,0,0,9,5,0,2,10,4,8,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60696 : Forces 13 101 10 [1,6,0,0,9,5,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step113231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113232⟩, step113233⟩, True.intro⟩, True.intro⟩, step113234⟩, True.intro⟩, step113235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60697 : Forces 13 101 10 [1,6,0,0,0,5,9,2,0,4,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60698 : Forces 13 101 10 [1,6,0,0,0,5,0,2,9,4,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28321 : Forces 13 101 9 [1,6,0,0,0,5,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step60693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60694⟩, step60695⟩, step60696⟩, True.intro⟩, step60697⟩, True.intro⟩, step60698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12972 : Forces 13 101 8 [1,6,0,0,0,5,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step28315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28316⟩, step28317⟩, step28318⟩, True.intro⟩, step28319⟩, True.intro⟩, step28320⟩, True.intro⟩, step28321⟩, True.intro⟩
  decide +kernel

theorem step5968 : Forces 13 101 7 [1,6,0,0,0,5,0,2,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step12972
  decide +kernel

theorem step5969 : Forces 13 101 7 [1,0,6,0,0,5,0,2,0,4,0,3] [] Required := by
  refine priced 10000 [(116,p 0xc98b51931282a51cc45118831a3082),(233,p 0xc98b51931282641cc44d1883162882),(232,p 0xc98b5192d282241cc44d1883122082),(698,p 0xc98b51529282241cc34b10830e1882),(698,p 0xc98b51525282241cc34b10830e1882)] ?_
  decide +kernel

theorem step12973 : Forces 13 101 8 [1,0,0,6,0,5,0,2,0,4,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step12974 : Forces 13 101 8 [1,7,0,6,0,5,0,2,0,4,0,3] [] Required := by
  refine priced 9997 [(294,p 0x64c5a8c98941728e622414834618830c2),(294,p 0x64c5a8c98941728e622414834518828c2),(588,p 0x64c5a8a94941120e61a314824418820c2),(2353,p 0x5ad6)] ?_
  decide +kernel

theorem step12975 : Forces 13 101 8 [1,0,7,6,0,5,0,2,0,4,0,3] [] Required := by
  refine priced 10002 [(515,p 0x64c5a8c98941728e622414818a31a3082),(73,p 0x64c5a8c96941120e61a314814a3122082),(588,p 0x3262d454a4a0890730d14a4122082),(221,p 0x3262d44c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step12976 : Forces 13 101 8 [1,0,0,6,7,5,0,2,0,4,0,3] [] Required := by
  refine priced 9998 [(833,p 0x64c5a8c98941528e610728839069a3082),(834,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step12977 : Forces 13 101 8 [1,0,0,6,0,5,7,2,0,4,0,3] [] Required := by
  refine priced 10004 [(328,p 0x64c5a8c98940c49c624c44829089e3882),(410,p 0x64c5a8c96940a49c524c4482906922082),(246,p 0xc98b5094a44922082),(737,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step12978 : Forces 13 101 8 [1,0,0,6,0,5,0,2,7,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step28322 : Forces 13 101 9 [1,0,0,6,0,5,0,2,0,4,7,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step268664 : Forces 13 101 13 [1,8,0,6,0,5,0,2,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step268665 : Forces 13 101 13 [1,8,12,6,0,5,0,2,0,4,7,3] [] Required := by
  refine priced 10001 [(1667,p 0xb94941120e61a3148),(833,p 0x992941120e61a3148)] ?_
  decide +kernel

theorem step268666 : Forces 13 101 13 [1,8,0,6,12,5,0,2,0,4,7,3] [] Required := by
  refine priced 10002 [(208,p 0x64c4a0b92730839441c834518828c2),(625,p 0x64c4a0990730839441c834518828c2),(209,p 0x64c4a0990730839441c834418820c2)] ?_
  decide +kernel

theorem step268667 : Forces 13 101 13 [1,8,0,6,0,5,12,2,0,4,7,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step268668 : Forces 13 101 13 [1,8,0,6,0,5,0,2,12,4,7,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step180826 : Forces 13 101 12 [1,8,0,6,0,5,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step268664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268665⟩, True.intro⟩, step268666⟩, True.intro⟩, step268667⟩, True.intro⟩, step268668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113236 : Forces 13 101 11 [1,8,0,6,0,5,0,2,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step180826
  decide +kernel

theorem step60699 : Forces 13 101 10 [1,8,0,6,0,5,0,2,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step113236
  decide +kernel

theorem step28323 : Forces 13 101 9 [1,8,0,6,0,5,0,2,0,4,7,3] [] Required := by
  refine advance 0 2 ?_ step60699
  decide +kernel

theorem step28324 : Forces 13 101 9 [1,0,8,6,0,5,0,2,0,4,7,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step28325 : Forces 13 101 9 [1,0,0,6,8,5,0,2,0,4,7,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step28326 : Forces 13 101 9 [1,0,0,6,0,5,8,2,0,4,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step28327 : Forces 13 101 9 [1,0,0,6,0,5,0,2,8,4,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step12979 : Forces 13 101 8 [1,0,0,6,0,5,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step28322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28323⟩, step28324⟩, True.intro⟩, step28325⟩, True.intro⟩, step28326⟩, True.intro⟩, step28327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5970 : Forces 13 101 7 [1,0,0,6,0,5,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step12973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12974⟩, step12975⟩, True.intro⟩, step12976⟩, True.intro⟩, step12977⟩, True.intro⟩, step12978⟩, True.intro⟩, step12979⟩, True.intro⟩
  decide +kernel

theorem step12980 : Forces 13 101 8 [1,0,0,0,6,5,0,2,0,4,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step60700 : Forces 13 101 10 [1,7,0,0,6,5,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step60701 : Forces 13 101 10 [1,7,9,0,6,5,0,2,0,4,0,3] [] Required := by
  refine priced 68 [(4,p 0x3262d464c4a0a94730939488c41862083102),(1,p 0x3262d464c4a0a92730939468c41852082902),(1,p 0x3262d454a4a089073083942908)] ?_
  decide +kernel

theorem step60702 : Forces 13 101 10 [1,7,0,9,6,5,0,2,0,4,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60703 : Forces 13 101 10 [1,7,0,0,6,5,9,2,0,4,0,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step60704 : Forces 13 101 10 [1,7,0,0,6,5,0,2,9,4,0,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step113237 : Forces 13 101 11 [1,7,0,0,6,5,0,2,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step408424 : Forces 13 101 15 [1,7,10,0,6,5,0,2,0,4,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step408425 : Forces 13 101 15 [1,7,10,14,6,5,0,2,0,4,9,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c8)] ?_
  decide +kernel

theorem step408426 : Forces 13 101 15 [1,7,10,0,6,5,14,2,0,4,9,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step408427 : Forces 13 101 15 [1,7,10,0,6,5,0,2,14,4,9,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step358117 : Forces 13 101 14 [1,7,10,0,6,5,0,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step408424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408425⟩, True.intro⟩, True.intro⟩, step408426⟩, True.intro⟩, step408427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268669 : Forces 13 101 13 [1,7,10,0,6,5,0,2,0,4,9,3] [] Required := by
  refine advance 9 11 ?_ step358117
  decide +kernel

theorem step180827 : Forces 13 101 12 [1,7,10,0,6,5,0,2,0,4,9,3] [] Required := by
  refine advance 10 12 ?_ step268669
  decide +kernel

theorem step113238 : Forces 13 101 11 [1,7,10,0,6,5,0,2,0,4,9,3] [] Required := by
  refine advance 4 6 ?_ step180827
  decide +kernel

theorem step113239 : Forces 13 101 11 [1,7,0,10,6,5,0,2,0,4,9,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step113240 : Forces 13 101 11 [1,7,0,0,6,5,10,2,0,4,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step113241 : Forces 13 101 11 [1,7,0,0,6,5,0,2,10,4,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60705 : Forces 13 101 10 [1,7,0,0,6,5,0,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step113237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113238⟩, step113239⟩, True.intro⟩, True.intro⟩, step113240⟩, True.intro⟩, step113241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28328 : Forces 13 101 9 [1,7,0,0,6,5,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60701⟩, step60702⟩, True.intro⟩, True.intro⟩, step60703⟩, True.intro⟩, step60704⟩, True.intro⟩, step60705⟩, True.intro⟩
  decide +kernel

theorem step12981 : Forces 13 101 8 [1,7,0,0,6,5,0,2,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step28328
  decide +kernel

theorem step12982 : Forces 13 101 8 [1,0,7,0,6,5,0,2,0,4,0,3] [] Required := by
  refine priced 10001 [(328,p 0x64c5a8c98941524e610729118831a3082),(492,p 0x64c5a8c98941320e610728d1883122082),(491,p 0x64c5a8a94941120e610728b10830e1882),(287,p 0x192d6a0a1082),(615,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step12983 : Forces 13 101 8 [1,0,0,7,6,5,0,2,0,4,0,3] [] Required := by
  refine priced 9998 [(833,p 0x64c5a8c98941528e610728839069a3082),(834,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step12984 : Forces 13 101 8 [1,0,0,0,6,5,7,2,0,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25261e5962882),(1,p 0x19316a324a5025271a4922082),(1,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step12985 : Forces 13 101 8 [1,0,0,0,6,5,0,2,7,4,0,3] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step12986 : Forces 13 101 8 [1,0,0,0,6,5,0,2,0,4,7,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step5971 : Forces 13 101 7 [1,0,0,0,6,5,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step12980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12981⟩, step12982⟩, step12983⟩, True.intro⟩, True.intro⟩, step12984⟩, True.intro⟩, step12985⟩, True.intro⟩, step12986⟩, True.intro⟩
  decide +kernel

theorem step5972 : Forces 13 101 7 [1,0,0,0,0,5,6,2,0,4,0,3] [] Required := by
  refine priced 10006 [(179,p 0xc98b519312818938c498aa289e3882),(357,p 0xc98b519312814938a49889e6922082),(1071,p 0x3262d44c94a069638e1882),(357,p 0x62d625291238e1882)] ?_
  decide +kernel

theorem step5973 : Forces 13 101 7 [1,0,0,0,0,5,0,2,6,4,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c939889e5962882),(1,p 0x64c5a862d24c839879a4922082),(1,p 0x3262d444739869638e1882)] ?_
  decide +kernel

theorem step12987 : Forces 13 101 8 [1,0,0,0,0,5,0,2,0,4,6,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step180828 : Forces 13 101 12 [1,7,0,0,0,5,0,2,0,4,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step180829 : Forces 13 101 12 [1,7,11,0,0,5,0,2,0,4,6,3] [] Required := by
  refine priced 4 [(1,p 0x2a52504483986962106),(1,p 0x162108)] ?_
  decide +kernel

theorem step268670 : Forces 13 101 13 [1,7,0,11,0,5,0,2,0,4,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step268671 : Forces 13 101 13 [1,7,12,11,0,5,0,2,0,4,6,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step408428 : Forces 13 101 15 [1,7,0,11,12,5,0,2,0,4,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step434022 : Forces 13 101 16 [1,7,14,11,12,5,0,2,0,4,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434023 : Forces 13 101 16 [1,7,14,11,12,5,15,2,0,4,6,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step434024 : Forces 13 101 16 [1,7,14,11,12,5,0,2,15,4,6,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step408429 : Forces 13 101 15 [1,7,14,11,12,5,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step434022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434023⟩, True.intro⟩, step434024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434025 : Forces 13 101 16 [1,7,0,11,12,5,14,2,0,4,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434026 : Forces 13 101 16 [1,7,15,11,12,5,14,2,0,4,6,3] [] Required := by
  refine collision 1 4 4 8 33 ?_
  decide +kernel

theorem step434027 : Forces 13 101 16 [1,7,0,11,12,5,14,2,15,4,6,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step408430 : Forces 13 101 15 [1,7,0,11,12,5,14,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step434025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408431 : Forces 13 101 15 [1,7,0,11,12,5,0,2,14,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step358118 : Forces 13 101 14 [1,7,0,11,12,5,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step408428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408430⟩, True.intro⟩, step408431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268672 : Forces 13 101 13 [1,7,0,11,12,5,0,2,0,4,6,3] [] Required := by
  refine advance 9 12 ?_ step358118
  decide +kernel

theorem step268673 : Forces 13 101 13 [1,7,0,11,0,5,12,2,0,4,6,3] [] Required := by
  refine priced 9 [(1,p 0x326250252722314824418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step268674 : Forces 13 101 13 [1,7,0,11,0,5,0,2,12,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180830 : Forces 13 101 12 [1,7,0,11,0,5,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step268670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268671⟩, True.intro⟩, step268672⟩, True.intro⟩, step268673⟩, True.intro⟩, step268674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268675 : Forces 13 101 13 [1,7,0,0,11,5,0,2,0,4,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step268676 : Forces 13 101 13 [1,7,12,0,11,5,0,2,0,4,6,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e6162106),(1,p 0x2108)] ?_
  decide +kernel

theorem step408432 : Forces 13 101 15 [1,7,0,12,11,5,0,2,0,4,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step434028 : Forces 13 101 16 [1,7,14,12,11,5,0,2,0,4,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434029 : Forces 13 101 16 [1,7,14,12,11,5,15,2,0,4,6,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step434030 : Forces 13 101 16 [1,7,14,12,11,5,0,2,15,4,6,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step408433 : Forces 13 101 15 [1,7,14,12,11,5,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step434028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434029⟩, True.intro⟩, step434030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408434 : Forces 13 101 15 [1,7,0,12,11,5,14,2,0,4,6,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step408435 : Forces 13 101 15 [1,7,0,12,11,5,0,2,14,4,6,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step358119 : Forces 13 101 14 [1,7,0,12,11,5,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step408432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408434⟩, True.intro⟩, step408435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268677 : Forces 13 101 13 [1,7,0,12,11,5,0,2,0,4,6,3] [] Required := by
  refine advance 9 12 ?_ step358119
  decide +kernel

theorem step268678 : Forces 13 101 13 [1,7,0,0,11,5,12,2,0,4,6,3] [] Required := by
  refine priced 9 [(1,p 0x19312812938d24418820c2),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step268679 : Forces 13 101 13 [1,7,0,0,11,5,0,2,12,4,6,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step180831 : Forces 13 101 12 [1,7,0,0,11,5,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step268675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268676⟩, step268677⟩, True.intro⟩, True.intro⟩, step268678⟩, True.intro⟩, step268679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180832 : Forces 13 101 12 [1,7,0,0,0,5,11,2,0,4,6,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step180833 : Forces 13 101 12 [1,7,0,0,0,5,0,2,11,4,6,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step113242 : Forces 13 101 11 [1,7,0,0,0,5,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step180828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180829⟩, step180830⟩, step180831⟩, True.intro⟩, step180832⟩, True.intro⟩, step180833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60706 : Forces 13 101 10 [1,7,0,0,0,5,0,2,0,4,6,3] [] Required := by
  refine advance 9 11 ?_ step113242
  decide +kernel

theorem step28329 : Forces 13 101 9 [1,7,0,0,0,5,0,2,0,4,6,3] [] Required := by
  refine advance 10 12 ?_ step60706
  decide +kernel

theorem step12988 : Forces 13 101 8 [1,7,0,0,0,5,0,2,0,4,6,3] [] Required := by
  refine advance 0 2 ?_ step28329
  decide +kernel

theorem step12989 : Forces 13 101 8 [1,0,7,0,0,5,0,2,0,4,6,3] [] Required := by
  refine priced 10 [(1,p 0x1931282241cc44d1883122082),(1,p 0x1325282241cc34910830e1882)] ?_
  decide +kernel

theorem step28330 : Forces 13 101 9 [1,0,0,7,0,5,0,2,0,4,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step28331 : Forces 13 101 9 [1,8,0,7,0,5,0,2,0,4,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step28332 : Forces 13 101 9 [1,0,8,7,0,5,0,2,0,4,6,3] [] Required := by
  refine priced 10001 [(109,p 0xc98941930e622414820a31a3082),(383,p 0xc98941524e622314818a3122082),(1011,p 0xa94941120e61a314814a3122082),(136,p 0x2241cc14a50e1882)] ?_
  decide +kernel

theorem step28333 : Forces 13 101 9 [1,0,0,7,8,5,0,2,0,4,6,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step28334 : Forces 13 101 9 [1,0,0,7,0,5,8,2,0,4,6,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step28335 : Forces 13 101 9 [1,0,0,7,0,5,0,2,8,4,6,3] [] Required := by
  refine collision 7 9 9 11 10 ?_
  decide +kernel

theorem step12990 : Forces 13 101 8 [1,0,0,7,0,5,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step28330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28331⟩, step28332⟩, True.intro⟩, step28333⟩, True.intro⟩, step28334⟩, True.intro⟩, step28335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12991 : Forces 13 101 8 [1,0,0,0,7,5,0,2,0,4,6,3] [] Required := by
  refine priced 10002 [(667,p 0x1931282a49cc20e5226962882),(222,p 0x1931282241cc20e51a58e1882),(222,p 0x1529282241cc20e51a48e1882),(1333,p 0x38a1082),(112,p 0xa1082)] ?_
  decide +kernel

theorem step12992 : Forces 13 101 8 [1,0,0,0,0,5,7,2,0,4,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12993 : Forces 13 101 8 [1,0,0,0,0,5,0,2,7,4,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step5974 : Forces 13 101 7 [1,0,0,0,0,5,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step12987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12988⟩, step12989⟩, step12990⟩, step12991⟩, True.intro⟩, step12992⟩, True.intro⟩, step12993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2278 : Forces 13 101 6 [1,0,0,0,0,5,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step5967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5968⟩, step5969⟩, step5970⟩, step5971⟩, True.intro⟩, step5972⟩, True.intro⟩, step5973⟩, True.intro⟩, step5974⟩, True.intro⟩
  decide +kernel

theorem step2279 : Forces 13 101 6 [1,0,0,0,0,0,5,2,0,4,0,3] [] Required := by
  refine priced 10004 [(234,p 0x19316a32625031272a8a27962882),(196,p 0x19316a32625031272a89e5962882),(664,p 0x19316a2a52502927228965922082),(1015,p 0x192d6a1a59238a1082)] ?_
  decide +kernel

theorem step2280 : Forces 13 101 6 [1,0,0,0,0,0,0,2,5,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a689e5962882),(1,p 0xc98b50c5a49a279a4922082),(1,p 0x64c5a889e69638e1882)] ?_
  decide +kernel

theorem step2281 : Forces 13 101 6 [1,0,0,0,0,0,0,2,0,4,5,3] [] Required := by
  refine priced 10000 [(119,p 0x64c4a0aa28a26962882),(952,p 0x64c4a09a289a5922082),(239,p 0x94a48a269648e1882),(1190,p 0x79a59238a1082)] ?_
  decide +kernel

theorem step2282 : Forces 13 101 6 [1,0,0,0,0,0,0,2,0,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x1964c4a09a689e5962882),(1,p 0x196494a09a279a4922082),(1,p 0x194c94a089e69638e1882)] ?_
  decide +kernel

theorem step28336 : Forces 13 101 9 [1,5,0,0,0,0,0,2,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step60707 : Forces 13 101 10 [1,5,8,0,0,0,0,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a278a41852082902),(1,p 0x65925282689e68841842082102),(1,p 0x65325282279a2908)] ?_
  decide +kernel

theorem step60708 : Forces 13 101 10 [1,5,8,9,0,0,0,2,0,0,4,3] [] Required := by
  refine priced 10002 [(426,p 0x32c9894134d118a40c51852882942),(212,p 0xcae5a504d13462902946),(1277,p 0x65325282279a2948),(851,p 0x154c94a089a294a)] ?_
  decide +kernel

theorem step113243 : Forces 13 101 11 [1,5,8,0,9,0,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step113244 : Forces 13 101 11 [1,5,8,10,9,0,0,2,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x194c94a089a318a),(1,p 0x553252822318c)] ?_
  decide +kernel

theorem step180834 : Forces 13 101 12 [1,5,8,0,9,10,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180835 : Forces 13 101 12 [1,5,8,11,9,10,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step180836 : Forces 13 101 12 [1,5,8,0,9,10,11,2,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step180837 : Forces 13 101 12 [1,5,8,0,9,10,0,2,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step180838 : Forces 13 101 12 [1,5,8,0,9,10,0,2,0,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x264a5020e7162106),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step113245 : Forces 13 101 11 [1,5,8,0,9,10,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180835⟩, True.intro⟩, True.intro⟩, step180836⟩, True.intro⟩, step180837⟩, step180838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113246 : Forces 13 101 11 [1,5,8,0,9,0,10,2,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x2a99294063182108),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step113247 : Forces 13 101 11 [1,5,8,0,9,0,0,2,10,0,4,3] [] Required := by
  refine priced 9997 [(1034,p 0x19314918a4134c831468a41852082902),(345,p 0x5a944463182108),(345,p 0x4463182108),(345,p 0x1e318c)] ?_
  decide +kernel

theorem step113248 : Forces 13 101 11 [1,5,8,0,9,0,0,2,0,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step60709 : Forces 13 101 10 [1,5,8,0,9,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113244⟩, True.intro⟩, step113245⟩, step113246⟩, True.intro⟩, step113247⟩, step113248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113249 : Forces 13 101 11 [1,5,8,0,0,9,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step180839 : Forces 13 101 12 [1,5,8,10,0,9,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step268680 : Forces 13 101 13 [1,5,8,10,11,9,0,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step268681 : Forces 13 101 13 [1,5,8,10,11,9,12,2,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step268682 : Forces 13 101 13 [1,5,8,10,11,9,0,2,12,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step268683 : Forces 13 101 13 [1,5,8,10,11,9,0,2,0,12,4,3] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc)] ?_
  decide +kernel

theorem step180840 : Forces 13 101 12 [1,5,8,10,11,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268681⟩, True.intro⟩, step268682⟩, step268683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180841 : Forces 13 101 12 [1,5,8,10,0,9,11,2,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step180842 : Forces 13 101 12 [1,5,8,10,0,9,0,2,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step180843 : Forces 13 101 12 [1,5,8,10,0,9,0,2,0,11,4,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step113250 : Forces 13 101 11 [1,5,8,10,0,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180840⟩, True.intro⟩, step180841⟩, True.intro⟩, step180842⟩, step180843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180844 : Forces 13 101 12 [1,5,8,0,10,9,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180845 : Forces 13 101 12 [1,5,8,11,10,9,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step180846 : Forces 13 101 12 [1,5,8,0,10,9,11,2,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step180847 : Forces 13 101 12 [1,5,8,0,10,9,0,2,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step180848 : Forces 13 101 12 [1,5,8,0,10,9,0,2,0,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x264a5020e7162106),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step113251 : Forces 13 101 11 [1,5,8,0,10,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180845⟩, True.intro⟩, True.intro⟩, step180846⟩, True.intro⟩, step180847⟩, step180848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113252 : Forces 13 101 11 [1,5,8,0,0,9,10,2,0,0,4,3] [] Required := by
  refine priced 10001 [(769,p 0xca64a5025271a58841842082102),(513,p 0x32992940949c6962106),(1539,p 0x65325281a2908),(512,p 0x6532528162108),(1026,p 0x132528162108)] ?_
  decide +kernel

theorem step113253 : Forces 13 101 11 [1,5,8,0,0,9,0,2,10,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x529420e7162108),(1,p 0x294a162108)] ?_
  decide +kernel

theorem step113254 : Forces 13 101 11 [1,5,8,0,0,9,0,2,0,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step60710 : Forces 13 101 10 [1,5,8,0,0,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113250⟩, step113251⟩, True.intro⟩, step113252⟩, True.intro⟩, step113253⟩, step113254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60711 : Forces 13 101 10 [1,5,8,0,0,0,9,2,0,0,4,3] [] Required := by
  refine priced 10000 [(1143,p 0x32992940949c89a58841842082102),(571,p 0x6532528226922106),(857,p 0x194c94a06962108),(1429,p 0x154c94a06962108),(857,p 0x5494a46962108)] ?_
  decide +kernel

theorem step60712 : Forces 13 101 10 [1,5,8,0,0,0,0,2,9,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x32629231482a9a268a41852082902),(1,p 0x226962108),(1,p 0x6962108)] ?_
  decide +kernel

theorem step60713 : Forces 13 101 10 [1,5,8,0,0,0,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step28337 : Forces 13 101 9 [1,5,8,0,0,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step60707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60708⟩, step60709⟩, step60710⟩, step60711⟩, True.intro⟩, step60712⟩, step60713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60714 : Forces 13 101 10 [1,5,0,8,0,0,0,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

end Pure13L101
