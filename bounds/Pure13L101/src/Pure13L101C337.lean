import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5314 : Forces 13 101 7 [1,0,0,0,0,2,0,4,0,5,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939889e5962882),(1,p 0x19316a324a504c839879a4922082),(1,p 0x19316a264a5044739869638e1882)] ?_
  decide +kernel

theorem step26726 : Forces 13 101 9 [1,6,0,0,0,2,0,4,0,5,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58209 : Forces 13 101 10 [1,6,8,0,0,2,0,4,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step58210 : Forces 13 101 10 [1,6,8,9,0,2,0,4,0,5,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step58211 : Forces 13 101 10 [1,6,8,0,9,2,0,4,0,5,0,3] [] Required := by
  refine priced 9999 [(645,p 0x3262d464c4a0a94730839478c41862083102),(323,p 0xc98b51529282241cc1ce51a2106),(322,p 0x19316a2a4a504483982108)] ?_
  decide +kernel

theorem step58212 : Forces 13 101 10 [1,6,8,0,0,2,9,4,0,5,0,3] [] Required := by
  refine collision 0 3 5 8 15 ?_
  decide +kernel

theorem step58213 : Forces 13 101 10 [1,6,8,0,0,2,0,4,9,5,0,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step58214 : Forces 13 101 10 [1,6,8,0,0,2,0,4,0,5,9,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step26727 : Forces 13 101 9 [1,6,8,0,0,2,0,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step58209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58210⟩, step58211⟩, True.intro⟩, step58212⟩, True.intro⟩, step58213⟩, True.intro⟩, step58214⟩, True.intro⟩
  decide +kernel

theorem step58215 : Forces 13 101 10 [1,6,0,8,0,2,0,4,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58216 : Forces 13 101 10 [1,6,9,8,0,2,0,4,0,5,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step58217 : Forces 13 101 10 [1,6,0,8,9,2,0,4,0,5,0,3] [] Required := by
  refine priced 5001 [(345,p 0x3262d464c4a0a94730939439c834618830c2),(172,p 0x19316a2a4a5044839839ca1c318818c2),(345,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step58218 : Forces 13 101 10 [1,6,0,8,0,2,9,4,0,5,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(417,p 0x19316a2a525025271e314824418820c2),(417,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step58219 : Forces 13 101 10 [1,6,0,8,0,2,0,4,9,5,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110503 : Forces 13 101 11 [1,6,0,8,0,2,0,4,0,5,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110504 : Forces 13 101 11 [1,6,10,8,0,2,0,4,0,5,9,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step110505 : Forces 13 101 11 [1,6,0,8,10,2,0,4,0,5,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110506 : Forces 13 101 11 [1,6,0,8,0,2,10,4,0,5,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110507 : Forces 13 101 11 [1,6,0,8,0,2,0,4,10,5,9,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step58220 : Forces 13 101 10 [1,6,0,8,0,2,0,4,0,5,9,3] [] Required := by
  refine splitGap ?_ step110503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110504⟩, True.intro⟩, step110505⟩, True.intro⟩, step110506⟩, True.intro⟩, step110507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26728 : Forces 13 101 9 [1,6,0,8,0,2,0,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step58215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58216⟩, True.intro⟩, step58217⟩, True.intro⟩, step58218⟩, True.intro⟩, step58219⟩, True.intro⟩, step58220⟩, True.intro⟩
  decide +kernel

theorem step58221 : Forces 13 101 10 [1,6,0,0,8,2,0,4,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step58222 : Forces 13 101 10 [1,6,9,0,8,2,0,4,0,5,0,3] [] Required := by
  refine priced 9999 [(645,p 0x3262d464c4a0a94730839478c41862083102),(323,p 0xc98b51529282241cc1ce51a2106),(322,p 0x19316a2a4a504483982108)] ?_
  decide +kernel

theorem step58223 : Forces 13 101 10 [1,6,0,9,8,2,0,4,0,5,0,3] [] Required := by
  refine priced 5001 [(345,p 0x3262d464c4a0a94730939439c834618830c2),(172,p 0x19316a2a4a5044839839ca1c318818c2),(345,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step58224 : Forces 13 101 10 [1,6,0,0,8,2,9,4,0,5,0,3] [] Required := by
  refine priced 10002 [(200,p 0x3262d464c4a0624e31261492913c718838c2),(333,p 0x19316a325250292712930f24418820c2),(234,p 0x64c5a8a92940d24418820c2),(900,p 0x64c5a8a92940924318818c2),(1066,p 0xb5ac2108)] ?_
  decide +kernel

theorem step58225 : Forces 13 101 10 [1,6,0,0,8,2,0,4,9,5,0,3] [] Required := by
  refine priced 10002 [(580,p 0x3262d4316918b41528e612728f34618830c2),(145,p 0x19316a18b49120e60e728d1c318818c2),(579,p 0xc98b50f1ce60e728d1c318818c2),(290,p 0x64c5a878e73091c318818c2)] ?_
  decide +kernel

theorem step177535 : Forces 13 101 12 [1,6,0,0,8,2,0,4,0,5,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177536 : Forces 13 101 12 [1,6,11,0,8,2,0,4,0,5,9,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step177537 : Forces 13 101 12 [1,6,0,11,8,2,0,4,0,5,9,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step177538 : Forces 13 101 12 [1,6,0,0,8,2,11,4,0,5,9,3] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step177539 : Forces 13 101 12 [1,6,0,0,8,2,0,4,11,5,9,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step110508 : Forces 13 101 11 [1,6,0,0,8,2,0,4,0,5,9,3] [] Required := by
  refine splitGap ?_ step177535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177536⟩, step177537⟩, True.intro⟩, True.intro⟩, step177538⟩, True.intro⟩, step177539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58226 : Forces 13 101 10 [1,6,0,0,8,2,0,4,0,5,9,3] [] Required := by
  refine advance 4 6 ?_ step110508
  decide +kernel

theorem step26729 : Forces 13 101 9 [1,6,0,0,8,2,0,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step58221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58222⟩, step58223⟩, True.intro⟩, True.intro⟩, step58224⟩, True.intro⟩, step58225⟩, True.intro⟩, step58226⟩, True.intro⟩
  decide +kernel

theorem step26730 : Forces 13 101 9 [1,6,0,0,0,2,8,4,0,5,0,3] [] Required := by
  refine priced 10002 [(41,p 0x64c5a8c98940a49c524c44f24418820c2),(1143,p 0x64c5a8b94940949c4a4c44f24418820c2),(326,p 0x19316a2a4a5034924318818c2),(531,p 0x64c5a84a523491c318818c2),(530,p 0xb5ac2108)] ?_
  decide +kernel

theorem step26731 : Forces 13 101 9 [1,6,0,0,0,2,0,4,8,5,0,3] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(694,p 0x64c5a862d231682641cc3cd24418820c2),(104,p 0x19316a2241cc34b1c318818c2),(35,p 0x19316a2239cc34b1c318818c2),(104,p 0x19316a2239cc3491c318818c2),(35,p 0x3262d43491c318818c2)] ?_
  decide +kernel

theorem step58227 : Forces 13 101 10 [1,6,0,0,0,2,0,4,0,5,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58228 : Forces 13 101 10 [1,6,9,0,0,2,0,4,0,5,8,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step110509 : Forces 13 101 11 [1,6,0,9,0,2,0,4,0,5,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110510 : Forces 13 101 11 [1,6,10,9,0,2,0,4,0,5,8,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step110511 : Forces 13 101 11 [1,6,0,9,10,2,0,4,0,5,8,3] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0a94730939441c834618830c2),(277,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step110512 : Forces 13 101 11 [1,6,0,9,0,2,10,4,0,5,8,3] [] Required := by
  refine collision 5 8 9 12 16 ?_
  decide +kernel

theorem step110513 : Forces 13 101 11 [1,6,0,9,0,2,0,4,10,5,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58229 : Forces 13 101 10 [1,6,0,9,0,2,0,4,0,5,8,3] [] Required := by
  refine splitGap ?_ step110509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110510⟩, True.intro⟩, step110511⟩, True.intro⟩, step110512⟩, True.intro⟩, step110513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58230 : Forces 13 101 10 [1,6,0,0,9,2,0,4,0,5,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step58231 : Forces 13 101 10 [1,6,0,0,0,2,9,4,0,5,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58232 : Forces 13 101 10 [1,6,0,0,0,2,0,4,9,5,8,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step26732 : Forces 13 101 9 [1,6,0,0,0,2,0,4,0,5,8,3] [] Required := by
  refine splitGap ?_ step58227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58228⟩, step58229⟩, step58230⟩, True.intro⟩, step58231⟩, True.intro⟩, step58232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12161 : Forces 13 101 8 [1,6,0,0,0,2,0,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step26726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26727⟩, step26728⟩, step26729⟩, True.intro⟩, step26730⟩, True.intro⟩, step26731⟩, True.intro⟩, step26732⟩, True.intro⟩
  decide +kernel

theorem step5315 : Forces 13 101 7 [1,6,0,0,0,2,0,4,0,5,0,3] [] Required := by
  refine advance 0 2 ?_ step12161
  decide +kernel

theorem step5316 : Forces 13 101 7 [1,0,6,0,0,2,0,4,0,5,0,3] [] Required := by
  refine priced 9999 [(189,p 0xc98b51931282a51cc44f18831a3082),(94,p 0xc98b51931282649cc44d18831a3082),(566,p 0xc98b5192d282241cc44d1883122082),(943,p 0xc98b51525282241cc34910830e1882)] ?_
  decide +kernel

theorem step12162 : Forces 13 101 8 [1,0,0,6,0,2,0,4,0,5,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step12163 : Forces 13 101 8 [1,7,0,6,0,2,0,4,0,5,0,3] [] Required := by
  refine priced 10001 [(292,p 0x64c5a8c98941528e62241483c618830c2),(293,p 0x64c5a8c98941528e622414834418820c2),(117,p 0x64c5a8b94941120e61e314824418820c2),(409,p 0x64c5a8b94941120e61a314824418820c2),(117,p 0x64c5a8a92941120e61a314824418820c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step12164 : Forces 13 101 8 [1,0,7,6,0,2,0,4,0,5,0,3] [] Required := by
  refine priced 9998 [(135,p 0x64c5a8c98941930e626414820a31a3082),(608,p 0x64c5a8c94941320e61e314818a3122082),(169,p 0x64c5a8b94941120e61a314818a3122082),(608,p 0x3262d45c94a0890730d18a4122082),(169,p 0x19316a12949120e60a1082)] ?_
  decide +kernel

theorem step12165 : Forces 13 101 8 [1,0,0,6,7,2,0,4,0,5,0,3] [] Required := by
  refine priced 9998 [(833,p 0x64c5a8c98941528e610728839069a3082),(834,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step12166 : Forces 13 101 8 [1,0,0,6,0,2,7,4,0,5,0,3] [] Required := by
  refine priced 10004 [(328,p 0x64c5a8c98940c49c624c44829089e3882),(410,p 0x64c5a8c96940a49c524c4482906922082),(246,p 0xc98b5094a44922082),(737,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step12167 : Forces 13 101 8 [1,0,0,6,0,2,0,4,7,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step26733 : Forces 13 101 9 [1,0,0,6,0,2,0,4,0,5,7,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step177540 : Forces 13 101 12 [1,8,0,6,0,2,0,4,0,5,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177541 : Forces 13 101 12 [1,8,11,6,0,2,0,4,0,5,7,3] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step177542 : Forces 13 101 12 [1,8,0,6,11,2,0,4,0,5,7,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step177543 : Forces 13 101 12 [1,8,0,6,0,2,11,4,0,5,7,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step177544 : Forces 13 101 12 [1,8,0,6,0,2,0,4,11,5,7,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step110514 : Forces 13 101 11 [1,8,0,6,0,2,0,4,0,5,7,3] [] Required := by
  refine splitGap ?_ step177540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177541⟩, True.intro⟩, step177542⟩, True.intro⟩, step177543⟩, True.intro⟩, step177544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58233 : Forces 13 101 10 [1,8,0,6,0,2,0,4,0,5,7,3] [] Required := by
  refine advance 10 12 ?_ step110514
  decide +kernel

theorem step26734 : Forces 13 101 9 [1,8,0,6,0,2,0,4,0,5,7,3] [] Required := by
  refine advance 0 2 ?_ step58233
  decide +kernel

theorem step26735 : Forces 13 101 9 [1,0,8,6,0,2,0,4,0,5,7,3] [] Required := by
  refine priced 10002 [(119,p 0xc98941930e622414818a31a3082),(238,p 0xc98941528e622414818a31a3082),(119,p 0xc98941528e622414818a3122082),(953,p 0x54a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step26736 : Forces 13 101 9 [1,0,0,6,8,2,0,4,0,5,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step26737 : Forces 13 101 9 [1,0,0,6,0,2,8,4,0,5,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step26738 : Forces 13 101 9 [1,0,0,6,0,2,0,4,8,5,7,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step12168 : Forces 13 101 8 [1,0,0,6,0,2,0,4,0,5,7,3] [] Required := by
  refine splitGap ?_ step26733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26734⟩, step26735⟩, True.intro⟩, step26736⟩, True.intro⟩, step26737⟩, True.intro⟩, step26738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5317 : Forces 13 101 7 [1,0,0,6,0,2,0,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step12162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12163⟩, step12164⟩, True.intro⟩, step12165⟩, True.intro⟩, step12166⟩, True.intro⟩, step12167⟩, True.intro⟩, step12168⟩, True.intro⟩
  decide +kernel

theorem step5318 : Forces 13 101 7 [1,0,0,0,6,2,0,4,0,5,0,3] [] Required := by
  refine priced 50 [(3,p 0xc98b51931282a51cc24e52269a3082),(1,p 0xc98b5192d282241cc20e51a48e1882),(1,p 0xc98b51529282241cc1ce51a48e1882),(3,p 0x64b5a838a1082),(3,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step5319 : Forces 13 101 7 [1,0,0,0,0,2,6,4,0,5,0,3] [] Required := by
  refine priced 10006 [(179,p 0xc98b519312818938c498aa289e3882),(357,p 0xc98b519312814938a49889e6922082),(1071,p 0x3262d44c94a069638e1882),(357,p 0x62d625291238e1882)] ?_
  decide +kernel

theorem step5320 : Forces 13 101 7 [1,0,0,0,0,2,0,4,6,5,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c939889e5962882),(1,p 0x64c5a862d24c839879a4922082),(1,p 0x3262d444739869638e1882)] ?_
  decide +kernel

theorem step12169 : Forces 13 101 8 [1,0,0,0,0,2,0,4,0,5,6,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step110515 : Forces 13 101 11 [1,7,0,0,0,2,0,4,0,5,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step265437 : Forces 13 101 13 [1,7,10,0,0,2,0,4,0,5,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step355271 : Forces 13 101 14 [1,7,10,12,0,2,0,4,0,5,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step444949 : Forces 13 101 17 [1,7,10,12,13,2,0,4,0,5,6,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step444950 : Forces 13 101 17 [1,7,10,12,13,2,16,4,0,5,6,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step444951 : Forces 13 101 17 [1,7,10,12,13,2,0,4,16,5,6,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step433425 : Forces 13 101 16 [1,7,10,12,13,2,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step444949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444950⟩, True.intro⟩, step444951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406986 : Forces 13 101 15 [1,7,10,12,13,2,0,4,0,5,6,3] [] Required := by
  refine advance 4 6 ?_ step433425
  decide +kernel

theorem step355272 : Forces 13 101 14 [1,7,10,12,13,2,0,4,0,5,6,3] [] Required := by
  refine advance 9 12 ?_ step406986
  decide +kernel

theorem step355273 : Forces 13 101 14 [1,7,10,12,0,2,13,4,0,5,6,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step355274 : Forces 13 101 14 [1,7,10,12,0,2,0,4,13,5,6,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step265438 : Forces 13 101 13 [1,7,10,12,0,2,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step355271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355272⟩, True.intro⟩, step355273⟩, True.intro⟩, step355274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265439 : Forces 13 101 13 [1,7,10,0,12,2,0,4,0,5,6,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step265440 : Forces 13 101 13 [1,7,10,0,0,2,12,4,0,5,6,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step265441 : Forces 13 101 13 [1,7,10,0,0,2,0,4,12,5,6,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step177545 : Forces 13 101 12 [1,7,10,0,0,2,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step265437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265438⟩, step265439⟩, True.intro⟩, step265440⟩, True.intro⟩, step265441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110516 : Forces 13 101 11 [1,7,10,0,0,2,0,4,0,5,6,3] [] Required := by
  refine advance 9 11 ?_ step177545
  decide +kernel

theorem step265442 : Forces 13 101 13 [1,7,0,10,0,2,0,4,0,5,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step355275 : Forces 13 101 14 [1,7,12,10,0,2,0,4,0,5,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step444952 : Forces 13 101 17 [1,7,12,10,13,2,0,4,0,5,6,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step444953 : Forces 13 101 17 [1,7,12,10,13,2,16,4,0,5,6,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step444954 : Forces 13 101 17 [1,7,12,10,13,2,0,4,16,5,6,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step433426 : Forces 13 101 16 [1,7,12,10,13,2,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step444952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444953⟩, True.intro⟩, step444954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406987 : Forces 13 101 15 [1,7,12,10,13,2,0,4,0,5,6,3] [] Required := by
  refine advance 4 6 ?_ step433426
  decide +kernel

theorem step355276 : Forces 13 101 14 [1,7,12,10,13,2,0,4,0,5,6,3] [] Required := by
  refine advance 9 12 ?_ step406987
  decide +kernel

theorem step355277 : Forces 13 101 14 [1,7,12,10,0,2,13,4,0,5,6,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step355278 : Forces 13 101 14 [1,7,12,10,0,2,0,4,13,5,6,3] [] Required := by
  refine collision 2 4 7 10 22 ?_
  decide +kernel

theorem step265443 : Forces 13 101 13 [1,7,12,10,0,2,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step355275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355276⟩, True.intro⟩, step355277⟩, True.intro⟩, step355278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265444 : Forces 13 101 13 [1,7,0,10,12,2,0,4,0,5,6,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step265445 : Forces 13 101 13 [1,7,0,10,0,2,12,4,0,5,6,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step265446 : Forces 13 101 13 [1,7,0,10,0,2,0,4,12,5,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177546 : Forces 13 101 12 [1,7,0,10,0,2,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step265442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265443⟩, True.intro⟩, step265444⟩, True.intro⟩, step265445⟩, True.intro⟩, step265446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110517 : Forces 13 101 11 [1,7,0,10,0,2,0,4,0,5,6,3] [] Required := by
  refine advance 9 11 ?_ step177546
  decide +kernel

theorem step110518 : Forces 13 101 11 [1,7,0,0,10,2,0,4,0,5,6,3] [] Required := by
  refine priced 5 [(1,p 0xb94941120e60e728d24318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step110519 : Forces 13 101 11 [1,7,0,0,0,2,10,4,0,5,6,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step110520 : Forces 13 101 11 [1,7,0,0,0,2,0,4,10,5,6,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step58234 : Forces 13 101 10 [1,7,0,0,0,2,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step110515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110516⟩, step110517⟩, step110518⟩, True.intro⟩, step110519⟩, True.intro⟩, step110520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26739 : Forces 13 101 9 [1,7,0,0,0,2,0,4,0,5,6,3] [] Required := by
  refine advance 10 12 ?_ step58234
  decide +kernel

theorem step12170 : Forces 13 101 8 [1,7,0,0,0,2,0,4,0,5,6,3] [] Required := by
  refine advance 0 2 ?_ step26739
  decide +kernel

theorem step12171 : Forces 13 101 8 [1,0,7,0,0,2,0,4,0,5,6,3] [] Required := by
  refine priced 10 [(1,p 0x192d282241cc44d1883122082),(1,p 0x1525282241cc34910830e1882)] ?_
  decide +kernel

theorem step26740 : Forces 13 101 9 [1,0,0,7,0,2,0,4,0,5,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step26741 : Forces 13 101 9 [1,8,0,7,0,2,0,4,0,5,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step26742 : Forces 13 101 9 [1,0,8,7,0,2,0,4,0,5,6,3] [] Required := by
  refine priced 10002 [(119,p 0xc98941930e622414818a31a3082),(238,p 0xc98941528e622414818a31a3082),(119,p 0xc98941528e622414818a3122082),(953,p 0x54a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step26743 : Forces 13 101 9 [1,0,0,7,8,2,0,4,0,5,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98941324e61072883906922082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step26744 : Forces 13 101 9 [1,0,0,7,0,2,8,4,0,5,6,3] [] Required := by
  refine collision 5 8 9 12 14 ?_
  decide +kernel

theorem step26745 : Forces 13 101 9 [1,0,0,7,0,2,0,4,8,5,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step12172 : Forces 13 101 8 [1,0,0,7,0,2,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step26740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26741⟩, step26742⟩, True.intro⟩, step26743⟩, True.intro⟩, step26744⟩, True.intro⟩, step26745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12173 : Forces 13 101 8 [1,0,0,0,7,2,0,4,0,5,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step12174 : Forces 13 101 8 [1,0,0,0,0,2,7,4,0,5,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12175 : Forces 13 101 8 [1,0,0,0,0,2,0,4,7,5,6,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step5321 : Forces 13 101 7 [1,0,0,0,0,2,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step12169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12170⟩, step12171⟩, step12172⟩, step12173⟩, True.intro⟩, step12174⟩, True.intro⟩, step12175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1986 : Forces 13 101 6 [1,0,0,0,0,2,0,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step5314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5315⟩, step5316⟩, step5317⟩, step5318⟩, True.intro⟩, step5319⟩, True.intro⟩, step5320⟩, True.intro⟩, step5321⟩, True.intro⟩
  decide +kernel

end Pure13L101
