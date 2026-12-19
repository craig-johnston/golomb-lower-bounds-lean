import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5364 : Forces 13 101 7 [1,0,0,0,0,2,0,5,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939889e5962882),(1,p 0x19316a324a504c839879a4922082),(1,p 0x19316a264a5044739869638e1882)] ?_
  decide +kernel

theorem step26804 : Forces 13 101 9 [1,6,0,0,0,2,0,5,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58330 : Forces 13 101 10 [1,6,8,0,0,2,0,5,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step58331 : Forces 13 101 10 [1,6,8,9,0,2,0,5,0,4,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step110629 : Forces 13 101 11 [1,6,8,0,9,2,0,5,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step110630 : Forces 13 101 11 [1,6,8,10,9,2,0,5,0,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step110631 : Forces 13 101 11 [1,6,8,0,9,2,10,5,0,4,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step110632 : Forces 13 101 11 [1,6,8,0,9,2,0,5,10,4,0,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step110633 : Forces 13 101 11 [1,6,8,0,9,2,0,5,0,4,10,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step58332 : Forces 13 101 10 [1,6,8,0,9,2,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step110629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110630⟩, True.intro⟩, True.intro⟩, step110631⟩, True.intro⟩, step110632⟩, True.intro⟩, step110633⟩, True.intro⟩
  decide +kernel

theorem step58333 : Forces 13 101 10 [1,6,8,0,0,2,9,5,0,4,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step58334 : Forces 13 101 10 [1,6,8,0,0,2,0,5,9,4,0,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step110634 : Forces 13 101 11 [1,6,8,0,0,2,0,5,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step110635 : Forces 13 101 11 [1,6,8,10,0,2,0,5,0,4,9,3] [] Required := by
  refine priced 10000 [(714,p 0x1931282241cc4462903146),(1429,p 0xa92941120e61a2948)] ?_
  decide +kernel

theorem step110636 : Forces 13 101 11 [1,6,8,0,10,2,0,5,0,4,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110637 : Forces 13 101 11 [1,6,8,0,0,2,10,5,0,4,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110638 : Forces 13 101 11 [1,6,8,0,0,2,0,5,10,4,9,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step58335 : Forces 13 101 10 [1,6,8,0,0,2,0,5,0,4,9,3] [] Required := by
  refine splitGap ?_ step110634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110635⟩, step110636⟩, True.intro⟩, step110637⟩, True.intro⟩, step110638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26805 : Forces 13 101 9 [1,6,8,0,0,2,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step58330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58331⟩, step58332⟩, True.intro⟩, step58333⟩, True.intro⟩, step58334⟩, True.intro⟩, step58335⟩, True.intro⟩
  decide +kernel

theorem step58336 : Forces 13 101 10 [1,6,0,8,0,2,0,5,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58337 : Forces 13 101 10 [1,6,9,8,0,2,0,5,0,4,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step58338 : Forces 13 101 10 [1,6,0,8,9,2,0,5,0,4,0,3] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730839441c83c618830c2)] ?_
  decide +kernel

theorem step58339 : Forces 13 101 10 [1,6,0,8,0,2,9,5,0,4,0,3] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0524e292622414834418820c2),(2,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step58340 : Forces 13 101 10 [1,6,0,8,0,2,0,5,9,4,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110639 : Forces 13 101 11 [1,6,0,8,0,2,0,5,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110640 : Forces 13 101 11 [1,6,10,8,0,2,0,5,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step110641 : Forces 13 101 11 [1,6,0,8,10,2,0,5,0,4,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110642 : Forces 13 101 11 [1,6,0,8,0,2,10,5,0,4,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110643 : Forces 13 101 11 [1,6,0,8,0,2,0,5,10,4,9,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58341 : Forces 13 101 10 [1,6,0,8,0,2,0,5,0,4,9,3] [] Required := by
  refine splitGap ?_ step110639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110640⟩, True.intro⟩, step110641⟩, True.intro⟩, step110642⟩, True.intro⟩, step110643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26806 : Forces 13 101 9 [1,6,0,8,0,2,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step58336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58337⟩, True.intro⟩, step58338⟩, True.intro⟩, step58339⟩, True.intro⟩, step58340⟩, True.intro⟩, step58341⟩, True.intro⟩
  decide +kernel

theorem step58342 : Forces 13 101 10 [1,6,0,0,8,2,0,5,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step58343 : Forces 13 101 10 [1,6,9,0,8,2,0,5,0,4,0,3] [] Required := by
  refine priced 9999 [(645,p 0x3262d464c4a0a94730839478c41862083102),(323,p 0xc98b51529282241cc1ce51a2106),(322,p 0x19316a2a4a504483982108)] ?_
  decide +kernel

theorem step58344 : Forces 13 101 10 [1,6,0,9,8,2,0,5,0,4,0,3] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730839441c83c618830c2)] ?_
  decide +kernel

theorem step58345 : Forces 13 101 10 [1,6,0,0,8,2,9,5,0,4,0,3] [] Required := by
  refine priced 10002 [(200,p 0x3262d464c4a0624e31261492913c718838c2),(333,p 0x19316a325250292712930f24418820c2),(234,p 0x64c5a8a92940d24418820c2),(900,p 0x64c5a8a92940924318818c2),(1066,p 0xb5ac2108)] ?_
  decide +kernel

theorem step58346 : Forces 13 101 10 [1,6,0,0,8,2,0,5,9,4,0,3] [] Required := by
  refine priced 10002 [(580,p 0x3262d4316918b41528e612728f34618830c2),(145,p 0x19316a18b49120e60e728d1c318818c2),(579,p 0xc98b50f1ce60e728d1c318818c2),(290,p 0x64c5a878e73091c318818c2)] ?_
  decide +kernel

theorem step177681 : Forces 13 101 12 [1,6,0,0,8,2,0,5,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step407028 : Forces 13 101 15 [1,6,11,0,8,2,0,5,0,4,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step407029 : Forces 13 101 15 [1,6,11,14,8,2,0,5,0,4,9,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c8)] ?_
  decide +kernel

theorem step407030 : Forces 13 101 15 [1,6,11,0,8,2,14,5,0,4,9,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407031 : Forces 13 101 15 [1,6,11,0,8,2,0,5,14,4,9,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step355326 : Forces 13 101 14 [1,6,11,0,8,2,0,5,0,4,9,3] [] Required := by
  refine splitGap ?_ step407028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407029⟩, True.intro⟩, True.intro⟩, step407030⟩, True.intro⟩, step407031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265570 : Forces 13 101 13 [1,6,11,0,8,2,0,5,0,4,9,3] [] Required := by
  refine advance 9 11 ?_ step355326
  decide +kernel

theorem step177682 : Forces 13 101 12 [1,6,11,0,8,2,0,5,0,4,9,3] [] Required := by
  refine advance 10 12 ?_ step265570
  decide +kernel

theorem step177683 : Forces 13 101 12 [1,6,0,11,8,2,0,5,0,4,9,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step177684 : Forces 13 101 12 [1,6,0,0,8,2,11,5,0,4,9,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step177685 : Forces 13 101 12 [1,6,0,0,8,2,0,5,11,4,9,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step110644 : Forces 13 101 11 [1,6,0,0,8,2,0,5,0,4,9,3] [] Required := by
  refine splitGap ?_ step177681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177682⟩, step177683⟩, True.intro⟩, True.intro⟩, step177684⟩, True.intro⟩, step177685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58347 : Forces 13 101 10 [1,6,0,0,8,2,0,5,0,4,9,3] [] Required := by
  refine advance 4 6 ?_ step110644
  decide +kernel

theorem step26807 : Forces 13 101 9 [1,6,0,0,8,2,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step58342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58343⟩, step58344⟩, True.intro⟩, True.intro⟩, step58345⟩, True.intro⟩, step58346⟩, True.intro⟩, step58347⟩, True.intro⟩
  decide +kernel

theorem step26808 : Forces 13 101 9 [1,6,0,0,0,2,8,5,0,4,0,3] [] Required := by
  refine priced 10000 [(640,p 0x64c5a8c94940a49c4a4c44f24418820c2),(493,p 0x19316a2a52503cd24418820c2),(394,p 0x19316a2a4a503cd24318818c2),(542,p 0x64c5a852523491c318818c2),(443,p 0xb5ac2108)] ?_
  decide +kernel

theorem step26809 : Forces 13 101 9 [1,6,0,0,0,2,0,5,8,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58348 : Forces 13 101 10 [1,6,0,0,0,2,0,5,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58349 : Forces 13 101 10 [1,6,9,0,0,2,0,5,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step110645 : Forces 13 101 11 [1,6,0,9,0,2,0,5,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110646 : Forces 13 101 11 [1,6,10,9,0,2,0,5,0,4,8,3] [] Required := by
  refine priced 10000 [(714,p 0x1931282241cc4462903146),(1429,p 0xa92941120e61a2948)] ?_
  decide +kernel

theorem step110647 : Forces 13 101 11 [1,6,0,9,10,2,0,5,0,4,8,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step110648 : Forces 13 101 11 [1,6,0,9,0,2,10,5,0,4,8,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step110649 : Forces 13 101 11 [1,6,0,9,0,2,0,5,10,4,8,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step58350 : Forces 13 101 10 [1,6,0,9,0,2,0,5,0,4,8,3] [] Required := by
  refine splitGap ?_ step110645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110646⟩, True.intro⟩, step110647⟩, True.intro⟩, step110648⟩, True.intro⟩, step110649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58351 : Forces 13 101 10 [1,6,0,0,9,2,0,5,0,4,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step58352 : Forces 13 101 10 [1,6,0,0,0,2,9,5,0,4,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58353 : Forces 13 101 10 [1,6,0,0,0,2,0,5,9,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26810 : Forces 13 101 9 [1,6,0,0,0,2,0,5,0,4,8,3] [] Required := by
  refine splitGap ?_ step58348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58349⟩, step58350⟩, step58351⟩, True.intro⟩, step58352⟩, True.intro⟩, step58353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12243 : Forces 13 101 8 [1,6,0,0,0,2,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step26804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26805⟩, step26806⟩, step26807⟩, True.intro⟩, step26808⟩, True.intro⟩, step26809⟩, True.intro⟩, step26810⟩, True.intro⟩
  decide +kernel

theorem step5365 : Forces 13 101 7 [1,6,0,0,0,2,0,5,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step12243
  decide +kernel

theorem step5366 : Forces 13 101 7 [1,0,6,0,0,2,0,5,0,4,0,3] [] Required := by
  refine priced 9999 [(189,p 0xc98b51931282a51cc44f18831a3082),(94,p 0xc98b51931282649cc44d18831a3082),(566,p 0xc98b5192d282241cc44d1883122082),(943,p 0xc98b51525282241cc34910830e1882)] ?_
  decide +kernel

theorem step12244 : Forces 13 101 8 [1,0,0,6,0,2,0,5,0,4,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step12245 : Forces 13 101 8 [1,7,0,6,0,2,0,5,0,4,0,3] [] Required := by
  refine priced 10001 [(292,p 0x64c5a8c98941528e62241483c618830c2),(293,p 0x64c5a8c98941528e622414834418820c2),(117,p 0x64c5a8b94941120e61e314824418820c2),(409,p 0x64c5a8b94941120e61a314824418820c2),(117,p 0x64c5a8a92941120e61a314824418820c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step12246 : Forces 13 101 8 [1,0,7,6,0,2,0,5,0,4,0,3] [] Required := by
  refine priced 9998 [(135,p 0x64c5a8c98941930e626414820a31a3082),(608,p 0x64c5a8c94941320e61e314818a3122082),(169,p 0x64c5a8b94941120e61a314818a3122082),(608,p 0x3262d45c94a0890730d18a4122082),(169,p 0x19316a12949120e60a1082)] ?_
  decide +kernel

theorem step12247 : Forces 13 101 8 [1,0,0,6,7,2,0,5,0,4,0,3] [] Required := by
  refine priced 9998 [(833,p 0x64c5a8c98941528e610728839069a3082),(834,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step12248 : Forces 13 101 8 [1,0,0,6,0,2,7,5,0,4,0,3] [] Required := by
  refine priced 10004 [(328,p 0x64c5a8c98940c49c624c44829089e3882),(410,p 0x64c5a8c96940a49c524c4482906922082),(246,p 0xc98b5094a44922082),(737,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step12249 : Forces 13 101 8 [1,0,0,6,0,2,0,5,7,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step26811 : Forces 13 101 9 [1,0,0,6,0,2,0,5,0,4,7,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step265571 : Forces 13 101 13 [1,8,0,6,0,2,0,5,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265572 : Forces 13 101 13 [1,8,12,6,0,2,0,5,0,4,7,3] [] Required := by
  refine priced 10000 [(476,p 0xc98941320e61a3148),(1905,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step265573 : Forces 13 101 13 [1,8,0,6,12,2,0,5,0,4,7,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step265574 : Forces 13 101 13 [1,8,0,6,0,2,12,5,0,4,7,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step265575 : Forces 13 101 13 [1,8,0,6,0,2,0,5,12,4,7,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177686 : Forces 13 101 12 [1,8,0,6,0,2,0,5,0,4,7,3] [] Required := by
  refine splitGap ?_ step265571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265572⟩, True.intro⟩, step265573⟩, True.intro⟩, step265574⟩, True.intro⟩, step265575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110650 : Forces 13 101 11 [1,8,0,6,0,2,0,5,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step177686
  decide +kernel

theorem step58354 : Forces 13 101 10 [1,8,0,6,0,2,0,5,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step110650
  decide +kernel

theorem step26812 : Forces 13 101 9 [1,8,0,6,0,2,0,5,0,4,7,3] [] Required := by
  refine advance 0 2 ?_ step58354
  decide +kernel

theorem step26813 : Forces 13 101 9 [1,0,8,6,0,2,0,5,0,4,7,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step26814 : Forces 13 101 9 [1,0,0,6,8,2,0,5,0,4,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step26815 : Forces 13 101 9 [1,0,0,6,0,2,8,5,0,4,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step26816 : Forces 13 101 9 [1,0,0,6,0,2,0,5,8,4,7,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step12250 : Forces 13 101 8 [1,0,0,6,0,2,0,5,0,4,7,3] [] Required := by
  refine splitGap ?_ step26811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26812⟩, step26813⟩, True.intro⟩, step26814⟩, True.intro⟩, step26815⟩, True.intro⟩, step26816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5367 : Forces 13 101 7 [1,0,0,6,0,2,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step12244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12245⟩, step12246⟩, True.intro⟩, step12247⟩, True.intro⟩, step12248⟩, True.intro⟩, step12249⟩, True.intro⟩, step12250⟩, True.intro⟩
  decide +kernel

theorem step5368 : Forces 13 101 7 [1,0,0,0,6,2,0,5,0,4,0,3] [] Required := by
  refine priced 50 [(3,p 0xc98b51931282a51cc24e52269a3082),(1,p 0xc98b5192d282241cc20e51a48e1882),(1,p 0xc98b51529282241cc1ce51a48e1882),(3,p 0x64b5a838a1082),(3,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step5369 : Forces 13 101 7 [1,0,0,0,0,2,6,5,0,4,0,3] [] Required := by
  refine priced 10006 [(179,p 0xc98b519312818938c498aa289e3882),(357,p 0xc98b519312814938a49889e6922082),(1071,p 0x3262d44c94a069638e1882),(357,p 0x62d625291238e1882)] ?_
  decide +kernel

theorem step5370 : Forces 13 101 7 [1,0,0,0,0,2,0,5,6,4,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c939889e5962882),(1,p 0x64c5a862d24c839879a4922082),(1,p 0x3262d444739869638e1882)] ?_
  decide +kernel

theorem step12251 : Forces 13 101 8 [1,0,0,0,0,2,0,5,0,4,6,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step177687 : Forces 13 101 12 [1,7,0,0,0,2,0,5,0,4,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step265576 : Forces 13 101 13 [1,7,11,0,0,2,0,5,0,4,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step407032 : Forces 13 101 15 [1,7,11,12,0,2,0,5,0,4,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step433442 : Forces 13 101 16 [1,7,11,12,14,2,0,5,0,4,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433443 : Forces 13 101 16 [1,7,11,12,14,2,15,5,0,4,6,3] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step433444 : Forces 13 101 16 [1,7,11,12,14,2,0,5,15,4,6,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step407033 : Forces 13 101 15 [1,7,11,12,14,2,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step433442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433443⟩, True.intro⟩, step433444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407034 : Forces 13 101 15 [1,7,11,12,0,2,14,5,0,4,6,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step407035 : Forces 13 101 15 [1,7,11,12,0,2,0,5,14,4,6,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step355327 : Forces 13 101 14 [1,7,11,12,0,2,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step407032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407033⟩, True.intro⟩, step407034⟩, True.intro⟩, step407035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265577 : Forces 13 101 13 [1,7,11,12,0,2,0,5,0,4,6,3] [] Required := by
  refine advance 9 12 ?_ step355327
  decide +kernel

theorem step265578 : Forces 13 101 13 [1,7,11,0,12,2,0,5,0,4,6,3] [] Required := by
  refine priced 8 [(1,p 0xb94941120e61a2106),(1,p 0x2a4a504483982108),(3,p 0x2108)] ?_
  decide +kernel

theorem step265579 : Forces 13 101 13 [1,7,11,0,0,2,12,5,0,4,6,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step265580 : Forces 13 101 13 [1,7,11,0,0,2,0,5,12,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step177688 : Forces 13 101 12 [1,7,11,0,0,2,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step265576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265577⟩, step265578⟩, True.intro⟩, step265579⟩, True.intro⟩, step265580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265581 : Forces 13 101 13 [1,7,0,11,0,2,0,5,0,4,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step407036 : Forces 13 101 15 [1,7,12,11,0,2,0,5,0,4,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step433445 : Forces 13 101 16 [1,7,12,11,14,2,0,5,0,4,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433446 : Forces 13 101 16 [1,7,12,11,14,2,15,5,0,4,6,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step433447 : Forces 13 101 16 [1,7,12,11,14,2,0,5,15,4,6,3] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step407037 : Forces 13 101 15 [1,7,12,11,14,2,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step433445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433446⟩, True.intro⟩, step433447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407038 : Forces 13 101 15 [1,7,12,11,0,2,14,5,0,4,6,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step407039 : Forces 13 101 15 [1,7,12,11,0,2,0,5,14,4,6,3] [] Required := by
  refine collision 2 4 7 10 23 ?_
  decide +kernel

theorem step355328 : Forces 13 101 14 [1,7,12,11,0,2,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step407036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407037⟩, True.intro⟩, step407038⟩, True.intro⟩, step407039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265582 : Forces 13 101 13 [1,7,12,11,0,2,0,5,0,4,6,3] [] Required := by
  refine advance 9 12 ?_ step355328
  decide +kernel

theorem step433448 : Forces 13 101 16 [1,7,0,11,12,2,0,5,0,4,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step433449 : Forces 13 101 16 [1,7,15,11,12,2,0,5,0,4,6,3] [] Required := by
  refine collision 0 3 3 5 23 ?_
  decide +kernel

theorem step433450 : Forces 13 101 16 [1,7,0,11,12,2,15,5,0,4,6,3] [] Required := by
  refine priced 5 [(1,p 0x2e525024318818c2)] ?_
  decide +kernel

theorem step433451 : Forces 13 101 16 [1,7,0,11,12,2,0,5,15,4,6,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step407040 : Forces 13 101 15 [1,7,0,11,12,2,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step433448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433450⟩, True.intro⟩, step433451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355329 : Forces 13 101 14 [1,7,0,11,12,2,0,5,0,4,6,3] [] Required := by
  refine advance 4 6 ?_ step407040
  decide +kernel

theorem step265583 : Forces 13 101 13 [1,7,0,11,12,2,0,5,0,4,6,3] [] Required := by
  refine advance 9 12 ?_ step355329
  decide +kernel

theorem step265584 : Forces 13 101 13 [1,7,0,11,0,2,12,5,0,4,6,3] [] Required := by
  refine priced 10000 [(333,p 0x64c4a04a4e252622314824418820c2),(1334,p 0x5494a0314a24318818c2),(2666,p 0x12948629418c6)] ?_
  decide +kernel

theorem step265585 : Forces 13 101 13 [1,7,0,11,0,2,0,5,12,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177689 : Forces 13 101 12 [1,7,0,11,0,2,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step265581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265582⟩, True.intro⟩, step265583⟩, True.intro⟩, step265584⟩, True.intro⟩, step265585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177690 : Forces 13 101 12 [1,7,0,0,11,2,0,5,0,4,6,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step177691 : Forces 13 101 12 [1,7,0,0,0,2,11,5,0,4,6,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step177692 : Forces 13 101 12 [1,7,0,0,0,2,0,5,11,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110651 : Forces 13 101 11 [1,7,0,0,0,2,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step177687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177688⟩, step177689⟩, step177690⟩, True.intro⟩, step177691⟩, True.intro⟩, step177692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58355 : Forces 13 101 10 [1,7,0,0,0,2,0,5,0,4,6,3] [] Required := by
  refine advance 9 11 ?_ step110651
  decide +kernel

theorem step26817 : Forces 13 101 9 [1,7,0,0,0,2,0,5,0,4,6,3] [] Required := by
  refine advance 10 12 ?_ step58355
  decide +kernel

theorem step12252 : Forces 13 101 8 [1,7,0,0,0,2,0,5,0,4,6,3] [] Required := by
  refine advance 0 2 ?_ step26817
  decide +kernel

theorem step12253 : Forces 13 101 8 [1,0,7,0,0,2,0,5,0,4,6,3] [] Required := by
  refine priced 10 [(1,p 0x192d282241cc44d1883122082),(1,p 0x1525282241cc34910830e1882)] ?_
  decide +kernel

theorem step26818 : Forces 13 101 9 [1,0,0,7,0,2,0,5,0,4,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step26819 : Forces 13 101 9 [1,8,0,7,0,2,0,5,0,4,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step26820 : Forces 13 101 9 [1,0,8,7,0,2,0,5,0,4,6,3] [] Required := by
  refine priced 10002 [(119,p 0xc98941930e622414818a31a3082),(238,p 0xc98941528e622414818a31a3082),(119,p 0xc98941528e622414818a3122082),(953,p 0x54a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step26821 : Forces 13 101 9 [1,0,0,7,8,2,0,5,0,4,6,3] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step26822 : Forces 13 101 9 [1,0,0,7,0,2,8,5,0,4,6,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step26823 : Forces 13 101 9 [1,0,0,7,0,2,0,5,8,4,6,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step12254 : Forces 13 101 8 [1,0,0,7,0,2,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step26818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26819⟩, step26820⟩, True.intro⟩, step26821⟩, True.intro⟩, step26822⟩, True.intro⟩, step26823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12255 : Forces 13 101 8 [1,0,0,0,7,2,0,5,0,4,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step12256 : Forces 13 101 8 [1,0,0,0,0,2,7,5,0,4,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12257 : Forces 13 101 8 [1,0,0,0,0,2,0,5,7,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step5371 : Forces 13 101 7 [1,0,0,0,0,2,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step12251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12252⟩, step12253⟩, step12254⟩, step12255⟩, True.intro⟩, step12256⟩, True.intro⟩, step12257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2003 : Forces 13 101 6 [1,0,0,0,0,2,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step5364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5365⟩, step5366⟩, step5367⟩, step5368⟩, True.intro⟩, step5369⟩, True.intro⟩, step5370⟩, True.intro⟩, step5371⟩, True.intro⟩
  decide +kernel

theorem step2004 : Forces 13 101 6 [1,0,0,0,0,2,0,0,5,4,0,3] [] Required := by
  refine priced 9999 [(241,p 0x19316a18b49954a39899e69a3082),(60,p 0x19316a18b49954939879a4922082),(301,p 0x19316a18b49554939879a4922082),(61,p 0x19316a18b4954c939879a4922082),(361,p 0x19316a18b4954c839879a4922082),(181,p 0x19316a18b4953c739879a48e1882),(361,p 0x19316a18b4933c739879a48e1882)] ?_
  decide +kernel

theorem step5372 : Forces 13 101 7 [1,0,0,0,0,2,0,0,0,4,5,3] [6] Required := by
  refine priced 18 [(1,p 0x6594c939889e5962882),(1,p 0x6534c839879a4922082),(1,p 0x4d344739869638e1882)] ?_
  decide +kernel

theorem step5373 : Forces 13 101 7 [1,6,0,0,0,2,0,0,0,4,5,3] [] Required := by
  refine priced 10001 [(1176,p 0x32aa241cc3cd24418820c2),(589,p 0x329a241cc3cd24318818c2),(588,p 0x113c739869218c6),(1176,p 0x4210)] ?_
  decide +kernel

theorem step5374 : Forces 13 101 7 [1,0,6,0,0,2,0,0,0,4,5,3] [] Required := by
  refine priced 10001 [(294,p 0x32ca649cc44d1883122082),(588,p 0x32aa241cc3cd1883122082),(393,p 0x2e9a241cc3cd10830e1882),(588,p 0x2a9a241cc34910830e1882),(196,p 0x9a278e730d10840e1882)] ?_
  decide +kernel

theorem step12258 : Forces 13 101 8 [1,0,0,6,0,2,0,0,0,4,5,3] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step12259 : Forces 13 101 8 [1,7,0,6,0,2,0,0,0,4,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12260 : Forces 13 101 8 [1,0,7,6,0,2,0,0,0,4,5,3] [] Required := by
  refine priced 10003 [(556,p 0x1955320e61e394818a3122082),(555,p 0xca6990730f18a4122082),(556,p 0xca6890730f18a4122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step12261 : Forces 13 101 8 [1,0,0,6,7,2,0,0,0,4,5,3] [] Required := by
  refine collision 4 6 9 11 9 ?_
  decide +kernel

theorem step12262 : Forces 13 101 8 [1,0,0,6,0,2,7,0,0,4,5,3] [] Required := by
  refine collision 5 7 9 11 9 ?_
  decide +kernel

theorem step110652 : Forces 13 101 11 [1,0,0,6,0,2,0,7,0,4,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step355330 : Forces 13 101 14 [1,10,0,6,0,2,0,7,0,4,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step355331 : Forces 13 101 14 [1,10,13,6,0,2,0,7,0,4,5,3] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc3c62902946)] ?_
  decide +kernel

theorem step355332 : Forces 13 101 14 [1,10,0,6,13,2,0,7,0,4,5,3] [] Required := by
  refine priced 8 [(1,p 0x64c4a0890730839439c834418820c2)] ?_
  decide +kernel

theorem step407041 : Forces 13 101 15 [1,10,0,6,0,2,13,7,0,4,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step407042 : Forces 13 101 15 [1,10,14,6,0,2,13,7,0,4,5,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step407043 : Forces 13 101 15 [1,10,0,6,14,2,13,7,0,4,5,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step407044 : Forces 13 101 15 [1,10,0,6,0,2,13,7,14,4,5,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step355333 : Forces 13 101 14 [1,10,0,6,0,2,13,7,0,4,5,3] [] Required := by
  refine splitGap ?_ step407041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407042⟩, True.intro⟩, step407043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355334 : Forces 13 101 14 [1,10,0,6,0,2,0,7,13,4,5,3] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step265586 : Forces 13 101 13 [1,10,0,6,0,2,0,7,0,4,5,3] [] Required := by
  refine splitGap ?_ step355330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355331⟩, True.intro⟩, step355332⟩, True.intro⟩, step355333⟩, True.intro⟩, step355334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177693 : Forces 13 101 12 [1,10,0,6,0,2,0,7,0,4,5,3] [] Required := by
  refine advance 9 12 ?_ step265586
  decide +kernel

theorem step110653 : Forces 13 101 11 [1,10,0,6,0,2,0,7,0,4,5,3] [] Required := by
  refine advance 0 2 ?_ step177693
  decide +kernel

theorem step110654 : Forces 13 101 11 [1,0,10,6,0,2,0,7,0,4,5,3] [] Required := by
  refine priced 9998 [(256,p 0xc98941528e622394818a3122082),(1026,p 0xc94941120e61e314818a3122082),(128,p 0x64a4a0890730d18a4122082),(769,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step110655 : Forces 13 101 11 [1,0,0,6,10,2,0,7,0,4,5,3] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step110656 : Forces 13 101 11 [1,0,0,6,0,2,10,7,0,4,5,3] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step110657 : Forces 13 101 11 [1,0,0,6,0,2,0,7,10,4,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step58356 : Forces 13 101 10 [1,0,0,6,0,2,0,7,0,4,5,3] [] Required := by
  refine splitGap ?_ step110652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step110653⟩, step110654⟩, True.intro⟩, step110655⟩, True.intro⟩, step110656⟩, True.intro⟩, step110657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26824 : Forces 13 101 9 [1,0,0,6,0,2,0,7,0,4,5,3] [] Required := by
  refine advance 9 11 ?_ step58356
  decide +kernel

theorem step12263 : Forces 13 101 8 [1,0,0,6,0,2,0,7,0,4,5,3] [] Required := by
  refine advance 10 12 ?_ step26824
  decide +kernel

theorem step12264 : Forces 13 101 8 [1,0,0,6,0,2,0,0,7,4,5,3] [] Required := by
  refine priced 10001 [(172,p 0xcaa49cc4482906922082),(518,p 0xca641cc3c72906922082),(689,p 0x9a641cc3c62904922082),(173,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step5375 : Forces 13 101 7 [1,0,0,6,0,2,0,0,0,4,5,3] [] Required := by
  refine splitGap ?_ step12258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12259⟩, step12260⟩, True.intro⟩, step12261⟩, True.intro⟩, step12262⟩, step12263⟩, step12264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5376 : Forces 13 101 7 [1,0,0,0,6,2,0,0,0,4,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step5377 : Forces 13 101 7 [1,0,0,0,0,2,6,0,0,4,5,3] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step12265 : Forces 13 101 8 [1,0,0,0,0,2,0,6,0,4,5,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step12266 : Forces 13 101 8 [1,7,0,0,0,2,0,6,0,4,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12267 : Forces 13 101 8 [1,0,7,0,0,2,0,6,0,4,5,3] [] Required := by
  refine priced 10 [(1,p 0x192d282241cc44d1883122082),(1,p 0x1525282241cc34910830e1882)] ?_
  decide +kernel

theorem step110658 : Forces 13 101 11 [1,0,0,7,0,2,0,6,0,4,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step355335 : Forces 13 101 14 [1,10,0,7,0,2,0,6,0,4,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step407045 : Forces 13 101 15 [1,10,13,7,0,2,0,6,0,4,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step407046 : Forces 13 101 15 [1,10,13,7,14,2,0,6,0,4,5,3] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step407047 : Forces 13 101 15 [1,10,13,7,0,2,14,6,0,4,5,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step407048 : Forces 13 101 15 [1,10,13,7,0,2,0,6,14,4,5,3] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step355336 : Forces 13 101 14 [1,10,13,7,0,2,0,6,0,4,5,3] [] Required := by
  refine splitGap ?_ step407045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407046⟩, True.intro⟩, step407047⟩, True.intro⟩, step407048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355337 : Forces 13 101 14 [1,10,0,7,13,2,0,6,0,4,5,3] [] Required := by
  refine priced 8 [(1,p 0x64c4a0890730839439c834418820c2)] ?_
  decide +kernel

theorem step407049 : Forces 13 101 15 [1,10,0,7,0,2,13,6,0,4,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step407050 : Forces 13 101 15 [1,10,14,7,0,2,13,6,0,4,5,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step407051 : Forces 13 101 15 [1,10,0,7,14,2,13,6,0,4,5,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407052 : Forces 13 101 15 [1,10,0,7,0,2,13,6,14,4,5,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step355338 : Forces 13 101 14 [1,10,0,7,0,2,13,6,0,4,5,3] [] Required := by
  refine splitGap ?_ step407049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407050⟩, True.intro⟩, step407051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355339 : Forces 13 101 14 [1,10,0,7,0,2,0,6,13,4,5,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265587 : Forces 13 101 13 [1,10,0,7,0,2,0,6,0,4,5,3] [] Required := by
  refine splitGap ?_ step355335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355336⟩, True.intro⟩, step355337⟩, True.intro⟩, step355338⟩, True.intro⟩, step355339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177694 : Forces 13 101 12 [1,10,0,7,0,2,0,6,0,4,5,3] [] Required := by
  refine advance 9 12 ?_ step265587
  decide +kernel

theorem step110659 : Forces 13 101 11 [1,10,0,7,0,2,0,6,0,4,5,3] [] Required := by
  refine advance 0 2 ?_ step177694
  decide +kernel

theorem step110660 : Forces 13 101 11 [1,0,10,7,0,2,0,6,0,4,5,3] [] Required := by
  refine priced 10000 [(294,p 0xc98941324e622394818a3122082),(882,p 0xc96941120e61e314818a3122082),(295,p 0x5494a0890730d18a40e1882),(882,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step110661 : Forces 13 101 11 [1,0,0,7,10,2,0,6,0,4,5,3] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step110662 : Forces 13 101 11 [1,0,0,7,0,2,10,6,0,4,5,3] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step110663 : Forces 13 101 11 [1,0,0,7,0,2,0,6,10,4,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step58357 : Forces 13 101 10 [1,0,0,7,0,2,0,6,0,4,5,3] [] Required := by
  refine splitGap ?_ step110658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step110659⟩, step110660⟩, True.intro⟩, step110661⟩, True.intro⟩, step110662⟩, True.intro⟩, step110663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26825 : Forces 13 101 9 [1,0,0,7,0,2,0,6,0,4,5,3] [] Required := by
  refine advance 9 11 ?_ step58357
  decide +kernel

theorem step12268 : Forces 13 101 8 [1,0,0,7,0,2,0,6,0,4,5,3] [] Required := by
  refine advance 10 12 ?_ step26825
  decide +kernel

theorem step12269 : Forces 13 101 8 [1,0,0,0,7,2,0,6,0,4,5,3] [] Required := by
  refine collision 4 6 9 11 9 ?_
  decide +kernel

theorem step12270 : Forces 13 101 8 [1,0,0,0,0,2,7,6,0,4,5,3] [] Required := by
  refine collision 5 7 9 11 9 ?_
  decide +kernel

theorem step12271 : Forces 13 101 8 [1,0,0,0,0,2,0,6,7,4,5,3] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step5378 : Forces 13 101 7 [1,0,0,0,0,2,0,6,0,4,5,3] [] Required := by
  refine splitGap ?_ step12265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12266⟩, step12267⟩, step12268⟩, step12269⟩, True.intro⟩, step12270⟩, True.intro⟩, step12271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5379 : Forces 13 101 7 [1,0,0,0,0,2,0,0,6,4,5,3] [] Required := by
  refine priced 9997 [(45,p 0x195cb3989a279a3082),(128,p 0x195cb3988a269a3082),(45,p 0x1954a39889e69a3082),(21,p 0x1944839889e6922082),(12,p 0x1944839889a4922082),(145,p 0x1944839879a4922082),(762,p 0x1544839879a4922082),(21,p 0x1544839879a48e1882),(157,p 0x1544839879a38e1882),(20,p 0x1344839879a38e1882),(140,p 0x1144839879a38e1882),(66,p 0x1144839869238e1882),(140,p 0x113c739869238e1882)] ?_
  decide +kernel

theorem step2005 : Forces 13 101 6 [1,0,0,0,0,2,0,0,0,4,5,3] [] Required := by
  refine splitGap ?_ step5372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5373⟩, step5374⟩, step5375⟩, step5376⟩, True.intro⟩, step5377⟩, step5378⟩, step5379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2006 : Forces 13 101 6 [1,0,0,0,0,2,0,0,0,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x196594c939889e5962882),(1,p 0x196534c839879a4922082),(1,p 0x194d344739869638e1882)] ?_
  decide +kernel

theorem step26826 : Forces 13 101 9 [1,5,0,0,0,2,0,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
