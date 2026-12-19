import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17782 : Forces 13 101 8 [1,0,6,0,0,4,0,3,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step82323 : Forces 13 101 10 [1,7,6,0,0,4,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step82324 : Forces 13 101 10 [1,7,6,9,0,4,0,3,0,5,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82325 : Forces 13 101 10 [1,7,6,0,9,4,0,3,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step82326 : Forces 13 101 10 [1,7,6,0,0,4,9,3,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step82327 : Forces 13 101 10 [1,7,6,0,0,4,0,3,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step82328 : Forces 13 101 10 [1,7,6,0,0,4,0,3,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step39485 : Forces 13 101 9 [1,7,6,0,0,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step82323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82324⟩, step82325⟩, True.intro⟩, step82326⟩, True.intro⟩, step82327⟩, True.intro⟩, step82328⟩, True.intro⟩
  decide +kernel

theorem step17783 : Forces 13 101 8 [1,7,6,0,0,4,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step39485
  decide +kernel

theorem step17784 : Forces 13 101 8 [1,0,6,7,0,4,0,3,0,5,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step39486 : Forces 13 101 9 [1,0,6,0,7,4,0,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step143142 : Forces 13 101 11 [1,8,6,0,7,4,0,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143143 : Forces 13 101 11 [1,8,6,10,7,4,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143144 : Forces 13 101 11 [1,8,6,0,7,4,10,3,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step143145 : Forces 13 101 11 [1,8,6,0,7,4,0,3,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step143146 : Forces 13 101 11 [1,8,6,0,7,4,0,3,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step82329 : Forces 13 101 10 [1,8,6,0,7,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step143142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143143⟩, True.intro⟩, True.intro⟩, step143144⟩, True.intro⟩, step143145⟩, True.intro⟩, step143146⟩, True.intro⟩
  decide +kernel

theorem step39487 : Forces 13 101 9 [1,8,6,0,7,4,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step82329
  decide +kernel

theorem step39488 : Forces 13 101 9 [1,0,6,8,7,4,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39489 : Forces 13 101 9 [1,0,6,0,7,4,8,3,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step39490 : Forces 13 101 9 [1,0,6,0,7,4,0,3,8,5,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step82330 : Forces 13 101 10 [1,0,6,0,7,4,0,3,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step82331 : Forces 13 101 10 [1,9,6,0,7,4,0,3,0,5,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step82332 : Forces 13 101 10 [1,0,6,9,7,4,0,3,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step82333 : Forces 13 101 10 [1,0,6,0,7,4,9,3,0,5,8,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step82334 : Forces 13 101 10 [1,0,6,0,7,4,0,3,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step39491 : Forces 13 101 9 [1,0,6,0,7,4,0,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step82330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82331⟩, True.intro⟩, step82332⟩, True.intro⟩, True.intro⟩, step82333⟩, True.intro⟩, step82334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17785 : Forces 13 101 8 [1,0,6,0,7,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39487⟩, True.intro⟩, step39488⟩, True.intro⟩, True.intro⟩, step39489⟩, True.intro⟩, step39490⟩, True.intro⟩, step39491⟩, True.intro⟩
  decide +kernel

theorem step17786 : Forces 13 101 8 [1,0,6,0,0,4,7,3,0,5,0,2] [] Required := by
  refine priced 10000 [(372,p 0x64c5a8c98940c49c624c4d120831a3082),(27,p 0x64c5a8c98940a49c524c44d1483122082),(399,p 0x64c5a8a94940a49c4a4c44b1083122082),(279,p 0x19316a264a5034b10830e1882),(372,p 0x3262d42c910830e1882),(280,p 0xc98b50b10840e1882)] ?_
  decide +kernel

theorem step17787 : Forces 13 101 8 [1,0,6,0,0,4,0,3,7,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step39492 : Forces 13 101 9 [1,0,6,0,0,4,0,3,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step39493 : Forces 13 101 9 [1,8,6,0,0,4,0,3,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39494 : Forces 13 101 9 [1,0,6,8,0,4,0,3,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step39495 : Forces 13 101 9 [1,0,6,0,8,4,0,3,0,5,7,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step39496 : Forces 13 101 9 [1,0,6,0,0,4,8,3,0,5,7,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step39497 : Forces 13 101 9 [1,0,6,0,0,4,0,3,8,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step17788 : Forces 13 101 8 [1,0,6,0,0,4,0,3,0,5,7,2] [] Required := by
  refine splitGap ?_ step39492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39493⟩, True.intro⟩, step39494⟩, step39495⟩, True.intro⟩, step39496⟩, True.intro⟩, step39497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8238 : Forces 13 101 7 [1,0,6,0,0,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step17782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17783⟩, True.intro⟩, step17784⟩, step17785⟩, True.intro⟩, step17786⟩, True.intro⟩, step17787⟩, True.intro⟩, step17788⟩, True.intro⟩
  decide +kernel

theorem step17789 : Forces 13 101 8 [1,0,0,6,0,4,0,3,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step82335 : Forces 13 101 10 [1,7,0,6,0,4,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82336 : Forces 13 101 10 [1,7,9,6,0,4,0,3,0,5,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82337 : Forces 13 101 10 [1,7,0,6,9,4,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82338 : Forces 13 101 10 [1,7,0,6,0,4,9,3,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0xc98b51529281a314824418820c2)] ?_
  decide +kernel

theorem step82339 : Forces 13 101 10 [1,7,0,6,0,4,0,3,9,5,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step143147 : Forces 13 101 11 [1,7,0,6,0,4,0,3,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step143148 : Forces 13 101 11 [1,7,10,6,0,4,0,3,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step143149 : Forces 13 101 11 [1,7,0,6,10,4,0,3,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step143150 : Forces 13 101 11 [1,7,0,6,0,4,10,3,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step143151 : Forces 13 101 11 [1,7,0,6,0,4,0,3,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82340 : Forces 13 101 10 [1,7,0,6,0,4,0,3,0,5,9,2] [] Required := by
  refine splitGap ?_ step143147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143148⟩, True.intro⟩, step143149⟩, True.intro⟩, step143150⟩, True.intro⟩, step143151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39498 : Forces 13 101 9 [1,7,0,6,0,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step82335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82336⟩, True.intro⟩, step82337⟩, True.intro⟩, step82338⟩, True.intro⟩, step82339⟩, True.intro⟩, step82340⟩, True.intro⟩
  decide +kernel

theorem step17790 : Forces 13 101 8 [1,7,0,6,0,4,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step39498
  decide +kernel

theorem step17791 : Forces 13 101 8 [1,0,7,6,0,4,0,3,0,5,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step17792 : Forces 13 101 8 [1,0,0,6,7,4,0,3,0,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17793 : Forces 13 101 8 [1,0,0,6,0,4,7,3,0,5,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17794 : Forces 13 101 8 [1,0,0,6,0,4,0,3,7,5,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step39499 : Forces 13 101 9 [1,0,0,6,0,4,0,3,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step39500 : Forces 13 101 9 [1,8,0,6,0,4,0,3,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39501 : Forces 13 101 9 [1,0,8,6,0,4,0,3,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step39502 : Forces 13 101 9 [1,0,0,6,8,4,0,3,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step39503 : Forces 13 101 9 [1,0,0,6,0,4,8,3,0,5,7,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step39504 : Forces 13 101 9 [1,0,0,6,0,4,0,3,8,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step17795 : Forces 13 101 8 [1,0,0,6,0,4,0,3,0,5,7,2] [] Required := by
  refine splitGap ?_ step39499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39500⟩, step39501⟩, True.intro⟩, step39502⟩, True.intro⟩, step39503⟩, True.intro⟩, step39504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8239 : Forces 13 101 7 [1,0,0,6,0,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step17789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17790⟩, step17791⟩, True.intro⟩, step17792⟩, True.intro⟩, step17793⟩, True.intro⟩, step17794⟩, True.intro⟩, step17795⟩, True.intro⟩
  decide +kernel

theorem step17796 : Forces 13 101 8 [1,0,0,0,6,4,0,3,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step82341 : Forces 13 101 10 [1,7,0,0,6,4,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step82342 : Forces 13 101 10 [1,7,9,0,6,4,0,3,0,5,0,2] [] Required := by
  refine priced 9998 [(595,p 0x3262d464c4a0a94730939488c41862083102),(119,p 0x3262d464c4a0a92730839468c41852082902),(238,p 0x3262d454a4a089073073942908),(3334,p 0x5ad6)] ?_
  decide +kernel

theorem step82343 : Forces 13 101 10 [1,7,0,9,6,4,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82344 : Forces 13 101 10 [1,7,0,0,6,4,9,3,0,5,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step82345 : Forces 13 101 10 [1,7,0,0,6,4,0,3,9,5,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step314375 : Forces 13 101 13 [1,7,0,0,6,4,0,3,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step384821 : Forces 13 101 14 [1,7,12,0,6,4,0,3,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384822 : Forces 13 101 14 [1,7,12,13,6,4,0,3,0,5,9,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step384823 : Forces 13 101 14 [1,7,12,0,6,4,13,3,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step384824 : Forces 13 101 14 [1,7,12,0,6,4,0,3,13,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314376 : Forces 13 101 13 [1,7,12,0,6,4,0,3,0,5,9,2] [] Required := by
  refine splitGap ?_ step384821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384822⟩, True.intro⟩, True.intro⟩, step384823⟩, True.intro⟩, step384824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314377 : Forces 13 101 13 [1,7,0,12,6,4,0,3,0,5,9,2] [] Required := by
  refine priced 34 [(1,p 0x64c4a0a92730939441c834618830c2),(1,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step314378 : Forces 13 101 13 [1,7,0,0,6,4,12,3,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step314379 : Forces 13 101 13 [1,7,0,0,6,4,0,3,12,5,9,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d2c418820c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step221104 : Forces 13 101 12 [1,7,0,0,6,4,0,3,0,5,9,2] [] Required := by
  refine splitGap ?_ step314375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314376⟩, step314377⟩, True.intro⟩, True.intro⟩, step314378⟩, True.intro⟩, step314379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143152 : Forces 13 101 11 [1,7,0,0,6,4,0,3,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step221104
  decide +kernel

theorem step82346 : Forces 13 101 10 [1,7,0,0,6,4,0,3,0,5,9,2] [] Required := by
  refine advance 4 6 ?_ step143152
  decide +kernel

theorem step39505 : Forces 13 101 9 [1,7,0,0,6,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step82341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82342⟩, step82343⟩, True.intro⟩, True.intro⟩, step82344⟩, True.intro⟩, step82345⟩, True.intro⟩, step82346⟩, True.intro⟩
  decide +kernel

theorem step17797 : Forces 13 101 8 [1,7,0,0,6,4,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step39505
  decide +kernel

theorem step39506 : Forces 13 101 9 [1,0,7,0,6,4,0,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step39507 : Forces 13 101 9 [1,8,7,0,6,4,0,3,0,5,0,2] [] Required := by
  refine priced 9998 [(595,p 0x3262d464c4a0a94730939488c41862083102),(119,p 0x3262d464c4a0a92730839468c41852082902),(238,p 0x3262d454a4a089073073942908),(3334,p 0x5ad6)] ?_
  decide +kernel

theorem step39508 : Forces 13 101 9 [1,0,7,8,6,4,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39509 : Forces 13 101 9 [1,0,7,0,6,4,8,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39510 : Forces 13 101 9 [1,0,7,0,6,4,0,3,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step39511 : Forces 13 101 9 [1,0,7,0,6,4,0,3,0,5,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step17798 : Forces 13 101 8 [1,0,7,0,6,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39507⟩, True.intro⟩, step39508⟩, True.intro⟩, True.intro⟩, step39509⟩, True.intro⟩, step39510⟩, True.intro⟩, step39511⟩, True.intro⟩
  decide +kernel

theorem step17799 : Forces 13 101 8 [1,0,0,7,6,4,0,3,0,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17800 : Forces 13 101 8 [1,0,0,0,6,4,7,3,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 10 ?_
  decide +kernel

theorem step17801 : Forces 13 101 8 [1,0,0,0,6,4,0,3,7,5,0,2] [] Required := by
  refine collision 4 6 7 9 10 ?_
  decide +kernel

theorem step39512 : Forces 13 101 9 [1,0,0,0,6,4,0,3,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step39513 : Forces 13 101 9 [1,8,0,0,6,4,0,3,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39514 : Forces 13 101 9 [1,0,8,0,6,4,0,3,0,5,7,2] [] Required := by
  refine priced 9998 [(769,p 0xc98941320e610728d1883122082),(769,p 0xa94941120e610728d14830e1882),(1154,p 0xa1082)] ?_
  decide +kernel

theorem step39515 : Forces 13 101 9 [1,0,0,8,6,4,0,3,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step39516 : Forces 13 101 9 [1,0,0,0,6,4,8,3,0,5,7,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step39517 : Forces 13 101 9 [1,0,0,0,6,4,0,3,8,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc20e51e5962882),(1,p 0x2641cc1ce51a4922082),(1,p 0x111ce61638e1882)] ?_
  decide +kernel

theorem step17802 : Forces 13 101 8 [1,0,0,0,6,4,0,3,0,5,7,2] [] Required := by
  refine splitGap ?_ step39512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39513⟩, step39514⟩, step39515⟩, True.intro⟩, True.intro⟩, step39516⟩, True.intro⟩, step39517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8240 : Forces 13 101 7 [1,0,0,0,6,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step17796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17797⟩, step17798⟩, step17799⟩, True.intro⟩, True.intro⟩, step17800⟩, True.intro⟩, step17801⟩, True.intro⟩, step17802⟩, True.intro⟩
  decide +kernel

theorem step8241 : Forces 13 101 7 [1,0,0,0,0,4,6,3,0,5,0,2] [] Required := by
  refine priced 9998 [(105,p 0xc98b519312818938c498aa68a24082),(579,p 0xc98b519292814938a49889e6922082),(158,p 0xc98b515292814938a49889a4922082),(474,p 0x3262d44c94a069638e1882),(684,p 0x19316a1238a1082),(421,p 0x38a1082)] ?_
  decide +kernel

theorem step8242 : Forces 13 101 7 [1,0,0,0,0,4,0,3,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c939889e5962882),(1,p 0x64c5a862d24c839879a4922082),(1,p 0x3262d444739869638e1882)] ?_
  decide +kernel

theorem step17803 : Forces 13 101 8 [1,0,0,0,0,4,0,3,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step17804 : Forces 13 101 8 [1,7,0,0,0,4,0,3,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step82347 : Forces 13 101 10 [1,0,7,0,0,4,0,3,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step314380 : Forces 13 101 13 [1,9,7,0,0,4,0,3,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step422473 : Forces 13 101 15 [1,9,7,12,0,4,0,3,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step440360 : Forces 13 101 16 [1,9,7,12,14,4,0,3,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440361 : Forces 13 101 16 [1,9,7,12,14,4,15,3,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step440362 : Forces 13 101 16 [1,9,7,12,14,4,0,3,15,5,6,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step422474 : Forces 13 101 15 [1,9,7,12,14,4,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step440360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440361⟩, True.intro⟩, step440362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422475 : Forces 13 101 15 [1,9,7,12,0,4,14,3,0,5,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step422476 : Forces 13 101 15 [1,9,7,12,0,4,0,3,14,5,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step384825 : Forces 13 101 14 [1,9,7,12,0,4,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step422473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422474⟩, True.intro⟩, step422475⟩, True.intro⟩, step422476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314381 : Forces 13 101 13 [1,9,7,12,0,4,0,3,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step384825
  decide +kernel

theorem step314382 : Forces 13 101 13 [1,9,7,0,12,4,0,3,0,5,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step314383 : Forces 13 101 13 [1,9,7,0,0,4,12,3,0,5,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step314384 : Forces 13 101 13 [1,9,7,0,0,4,0,3,12,5,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step221105 : Forces 13 101 12 [1,9,7,0,0,4,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step314380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314381⟩, step314382⟩, True.intro⟩, step314383⟩, True.intro⟩, step314384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143153 : Forces 13 101 11 [1,9,7,0,0,4,0,3,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step221105
  decide +kernel

theorem step82348 : Forces 13 101 10 [1,9,7,0,0,4,0,3,0,5,6,2] [] Required := by
  refine advance 0 2 ?_ step143153
  decide +kernel

theorem step143154 : Forces 13 101 11 [1,0,7,9,0,4,0,3,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step143155 : Forces 13 101 11 [1,10,7,9,0,4,0,3,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143156 : Forces 13 101 11 [1,0,7,9,10,4,0,3,0,5,6,2] [] Required := by
  refine priced 9997 [(45,p 0x64c4a0b96730939441c81ce31a3082),(128,p 0x3262505cb39841ca20e41a3082),(45,p 0x32625054a39841ca1ce41a3082),(21,p 0x32625044839841ca1ce4122082),(12,p 0x1931282241cc20e5122082),(145,p 0x1931282241cc1ce5122082),(160,p 0x1929282241cc1ce5122082),(602,p 0x1729282241cc1ce5122082),(178,p 0x1729282241cc1ce50e1882),(20,p 0x1725282241cc1ce50e1882),(140,p 0x2d292241cc1ce50e1882),(66,p 0x12949120e60e1882),(140,p 0x12948f1ce60e1882)] ?_
  decide +kernel

theorem step143157 : Forces 13 101 11 [1,0,7,9,0,4,10,3,0,5,6,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143158 : Forces 13 101 11 [1,0,7,9,0,4,0,3,10,5,6,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82349 : Forces 13 101 10 [1,0,7,9,0,4,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step143154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143155⟩, True.intro⟩, True.intro⟩, step143156⟩, True.intro⟩, step143157⟩, True.intro⟩, step143158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82350 : Forces 13 101 10 [1,0,7,0,9,4,0,3,0,5,6,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step82351 : Forces 13 101 10 [1,0,7,0,0,4,9,3,0,5,6,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step82352 : Forces 13 101 10 [1,0,7,0,0,4,0,3,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step39518 : Forces 13 101 9 [1,0,7,0,0,4,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step82347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82348⟩, True.intro⟩, step82349⟩, step82350⟩, True.intro⟩, step82351⟩, True.intro⟩, step82352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17805 : Forces 13 101 8 [1,0,7,0,0,4,0,3,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step39518
  decide +kernel

theorem step82353 : Forces 13 101 10 [1,0,0,7,0,4,0,3,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step314385 : Forces 13 101 13 [1,9,0,7,0,4,0,3,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step422477 : Forces 13 101 15 [1,9,12,7,0,4,0,3,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step422478 : Forces 13 101 15 [1,9,12,7,14,4,0,3,0,5,6,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step422479 : Forces 13 101 15 [1,9,12,7,0,4,14,3,0,5,6,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step422480 : Forces 13 101 15 [1,9,12,7,0,4,0,3,14,5,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step384826 : Forces 13 101 14 [1,9,12,7,0,4,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step422477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422478⟩, True.intro⟩, step422479⟩, True.intro⟩, step422480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314386 : Forces 13 101 13 [1,9,12,7,0,4,0,3,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step384826
  decide +kernel

theorem step422481 : Forces 13 101 15 [1,9,0,7,12,4,0,3,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422482 : Forces 13 101 15 [1,9,14,7,12,4,0,3,0,5,6,2] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step440363 : Forces 13 101 16 [1,9,0,7,12,4,14,3,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step451002 : Forces 13 101 21 [1,9,15,7,12,4,14,3,0,5,6,2] [20] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step451003 : Forces 13 101 21 [1,9,15,7,12,4,14,3,20,5,6,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step450952 : Forces 13 101 20 [1,9,15,7,12,4,14,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step451002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step451003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450741 : Forces 13 101 19 [1,9,15,7,12,4,14,3,0,5,6,2] [] Required := by
  refine advance 3 5 ?_ step450952
  decide +kernel

theorem step450107 : Forces 13 101 18 [1,9,15,7,12,4,14,3,0,5,6,2] [] Required := by
  refine advance 5 7 ?_ step450741
  decide +kernel

theorem step447757 : Forces 13 101 17 [1,9,15,7,12,4,14,3,0,5,6,2] [] Required := by
  refine advance 6 8 ?_ step450107
  decide +kernel

theorem step440364 : Forces 13 101 16 [1,9,15,7,12,4,14,3,0,5,6,2] [] Required := by
  refine advance 4 6 ?_ step447757
  decide +kernel

theorem step440365 : Forces 13 101 16 [1,9,0,7,12,4,14,3,15,5,6,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step422483 : Forces 13 101 15 [1,9,0,7,12,4,14,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step440363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422484 : Forces 13 101 15 [1,9,0,7,12,4,0,3,14,5,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step384827 : Forces 13 101 14 [1,9,0,7,12,4,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step422481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422483⟩, True.intro⟩, step422484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314387 : Forces 13 101 13 [1,9,0,7,12,4,0,3,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step384827
  decide +kernel

theorem step422485 : Forces 13 101 15 [1,9,0,7,0,4,12,3,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step450108 : Forces 13 101 18 [1,9,14,7,0,4,12,3,0,5,6,2] [17] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step450109 : Forces 13 101 18 [1,9,14,7,17,4,12,3,0,5,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step450110 : Forces 13 101 18 [1,9,14,7,0,4,12,3,17,5,6,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step447758 : Forces 13 101 17 [1,9,14,7,0,4,12,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step450108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440366 : Forces 13 101 16 [1,9,14,7,0,4,12,3,0,5,6,2] [] Required := by
  refine advance 5 7 ?_ step447758
  decide +kernel

theorem step422486 : Forces 13 101 15 [1,9,14,7,0,4,12,3,0,5,6,2] [] Required := by
  refine advance 6 8 ?_ step440366
  decide +kernel

theorem step422487 : Forces 13 101 15 [1,9,0,7,14,4,12,3,0,5,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c2c418820c2),(4,p 0x18c6)] ?_
  decide +kernel

theorem step422488 : Forces 13 101 15 [1,9,0,7,0,4,12,3,14,5,6,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step384828 : Forces 13 101 14 [1,9,0,7,0,4,12,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step422485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422486⟩, True.intro⟩, step422487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314388 : Forces 13 101 13 [1,9,0,7,0,4,12,3,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step384828
  decide +kernel

theorem step314389 : Forces 13 101 13 [1,9,0,7,0,4,0,3,12,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221106 : Forces 13 101 12 [1,9,0,7,0,4,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step314385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314386⟩, True.intro⟩, step314387⟩, True.intro⟩, step314388⟩, True.intro⟩, step314389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143159 : Forces 13 101 11 [1,9,0,7,0,4,0,3,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step221106
  decide +kernel

theorem step82354 : Forces 13 101 10 [1,9,0,7,0,4,0,3,0,5,6,2] [] Required := by
  refine advance 0 2 ?_ step143159
  decide +kernel

theorem step143160 : Forces 13 101 11 [1,0,9,7,0,4,0,3,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step143161 : Forces 13 101 11 [1,10,9,7,0,4,0,3,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143162 : Forces 13 101 11 [1,0,9,7,10,4,0,3,0,5,6,2] [] Required := by
  refine priced 9997 [(45,p 0x64c4a0b96730939441c81ce31a3082),(128,p 0x3262505cb39841ca20e41a3082),(45,p 0x32625054a39841ca1ce41a3082),(21,p 0x32625044839841ca1ce4122082),(12,p 0x1931282241cc20e5122082),(145,p 0x1931282241cc1ce5122082),(160,p 0x1929282241cc1ce5122082),(602,p 0x1729282241cc1ce5122082),(178,p 0x1729282241cc1ce50e1882),(20,p 0x1725282241cc1ce50e1882),(140,p 0x2d292241cc1ce50e1882),(66,p 0x12949120e60e1882),(140,p 0x12948f1ce60e1882)] ?_
  decide +kernel

theorem step143163 : Forces 13 101 11 [1,0,9,7,0,4,10,3,0,5,6,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143164 : Forces 13 101 11 [1,0,9,7,0,4,0,3,10,5,6,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82355 : Forces 13 101 10 [1,0,9,7,0,4,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step143160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143161⟩, True.intro⟩, True.intro⟩, step143162⟩, True.intro⟩, step143163⟩, True.intro⟩, step143164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82356 : Forces 13 101 10 [1,0,0,7,9,4,0,3,0,5,6,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step82357 : Forces 13 101 10 [1,0,0,7,0,4,9,3,0,5,6,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step82358 : Forces 13 101 10 [1,0,0,7,0,4,0,3,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step39519 : Forces 13 101 9 [1,0,0,7,0,4,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step82353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82354⟩, step82355⟩, True.intro⟩, step82356⟩, True.intro⟩, step82357⟩, True.intro⟩, step82358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17806 : Forces 13 101 8 [1,0,0,7,0,4,0,3,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step39519
  decide +kernel

theorem step17807 : Forces 13 101 8 [1,0,0,0,7,4,0,3,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step17808 : Forces 13 101 8 [1,0,0,0,0,4,7,3,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step17809 : Forces 13 101 8 [1,0,0,0,0,4,0,3,7,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step8243 : Forces 13 101 7 [1,0,0,0,0,4,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step17803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17804⟩, step17805⟩, step17806⟩, step17807⟩, True.intro⟩, step17808⟩, True.intro⟩, step17809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8244 : Forces 13 101 7 [1,0,0,0,0,4,0,3,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step8245 : Forces 13 101 7 [1,6,0,0,0,4,0,3,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

end Pure13L101
