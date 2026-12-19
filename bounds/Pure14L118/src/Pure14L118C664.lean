import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35726 : Forces 14 118 11 [1,4,0,0,9,0,0,3,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step67887 : Forces 14 118 12 [1,4,10,0,9,0,0,3,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step67888 : Forces 14 118 12 [1,4,10,11,9,0,0,3,0,7,0,6,2] [] Required := by
  refine priced 10001 [(36,p 0x366ad46cd4a0daa518a20c40e61863083182),(572,p 0xd9ab51b2d282a99062873103186),(15,p 0x6cd5a8d9494154483143188),(483,p 0x6cd5a8a9494134473143188),(16,p 0x366ad454a4a09a2398a),(102,p 0x366ad45494a089e398a),(44,p 0x94a489a318a),(23,p 0x94a479a318a),(22,p 0x25291a318a)] ?_
  decide +kernel

theorem step114371 : Forces 14 118 13 [1,4,10,0,9,11,0,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114372 : Forces 14 118 13 [1,4,10,12,9,11,0,3,0,7,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step114373 : Forces 14 118 13 [1,4,10,0,9,11,12,3,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114374 : Forces 14 118 13 [1,4,10,0,9,11,0,3,12,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step114375 : Forces 14 118 13 [1,4,10,0,9,11,0,3,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step67889 : Forces 14 118 12 [1,4,10,0,9,11,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114372⟩, True.intro⟩, True.intro⟩, step114373⟩, True.intro⟩, step114374⟩, True.intro⟩, step114375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67890 : Forces 14 118 12 [1,4,10,0,9,0,11,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step67891 : Forces 14 118 12 [1,4,10,0,9,0,0,3,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step67892 : Forces 14 118 12 [1,4,10,0,9,0,0,3,0,7,11,6,2] [] Required := by
  refine priced 10001 [(1667,p 0xa94941144631458841842082102),(1666,p 0x99294113463142108)] ?_
  decide +kernel

theorem step35727 : Forces 14 118 11 [1,4,10,0,9,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step67887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67888⟩, True.intro⟩, step67889⟩, step67890⟩, True.intro⟩, step67891⟩, True.intro⟩, step67892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67893 : Forces 14 118 12 [1,4,0,10,9,0,0,3,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67894 : Forces 14 118 12 [1,4,11,10,9,0,0,3,0,7,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step114376 : Forces 14 118 13 [1,4,0,10,9,11,0,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114377 : Forces 14 118 13 [1,4,12,10,9,11,0,3,0,7,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step114378 : Forces 14 118 13 [1,4,0,10,9,11,12,3,0,7,0,6,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352816938a4984a4a34618830c2),(222,p 0x6cd5a8b96940a49c4a4c2c518828c2),(889,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step114379 : Forces 14 118 13 [1,4,0,10,9,11,0,3,12,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step114380 : Forces 14 118 13 [1,4,0,10,9,11,0,3,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step67895 : Forces 14 118 12 [1,4,0,10,9,11,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114378⟩, True.intro⟩, step114379⟩, True.intro⟩, step114380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114381 : Forces 14 118 13 [1,4,0,10,9,0,11,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114382 : Forces 14 118 13 [1,4,12,10,9,0,11,3,0,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step114383 : Forces 14 118 13 [1,4,0,10,9,12,11,3,0,7,0,6,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352816938a4984a4a34618830c2),(222,p 0x6cd5a8b96940a49c4a4c2c518828c2),(889,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step114384 : Forces 14 118 13 [1,4,0,10,9,0,11,3,12,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step114385 : Forces 14 118 13 [1,4,0,10,9,0,11,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step67896 : Forces 14 118 12 [1,4,0,10,9,0,11,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114382⟩, True.intro⟩, True.intro⟩, step114383⟩, True.intro⟩, True.intro⟩, step114384⟩, True.intro⟩, step114385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67897 : Forces 14 118 12 [1,4,0,10,9,0,0,3,11,7,0,6,2] [] Required := by
  refine priced 10000 [(159,p 0x366ad435691ab415548314398834518828c2),(555,p 0x366ad4356916b4154c8314398834518828c2),(159,p 0x366ad4356916b4154c831431882c518828c2),(79,p 0x6cb5a8aa2318a24418820c2),(159,p 0x6cb5a89a2318a24418820c2)] ?_
  decide +kernel

theorem step67898 : Forces 14 118 12 [1,4,0,10,9,0,0,3,0,7,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step35728 : Forces 14 118 11 [1,4,0,10,9,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step67893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67894⟩, True.intro⟩, True.intro⟩, step67895⟩, step67896⟩, True.intro⟩, step67897⟩, True.intro⟩, step67898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67899 : Forces 14 118 12 [1,4,0,0,9,10,0,3,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step114386 : Forces 14 118 13 [1,4,11,0,9,10,0,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114387 : Forces 14 118 13 [1,4,11,12,9,10,0,3,0,7,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step114388 : Forces 14 118 13 [1,4,11,0,9,10,12,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step114389 : Forces 14 118 13 [1,4,11,0,9,10,0,3,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step114390 : Forces 14 118 13 [1,4,11,0,9,10,0,3,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step67900 : Forces 14 118 12 [1,4,11,0,9,10,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114387⟩, True.intro⟩, True.intro⟩, step114388⟩, True.intro⟩, step114389⟩, True.intro⟩, step114390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114391 : Forces 14 118 13 [1,4,0,11,9,10,0,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114392 : Forces 14 118 13 [1,4,12,11,9,10,0,3,0,7,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step114393 : Forces 14 118 13 [1,4,0,11,9,10,12,3,0,7,0,6,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352816938a4984a4a34618830c2),(222,p 0x6cd5a8b96940a49c4a4c2c518828c2),(889,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step114394 : Forces 14 118 13 [1,4,0,11,9,10,0,3,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step114395 : Forces 14 118 13 [1,4,0,11,9,10,0,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step67901 : Forces 14 118 12 [1,4,0,11,9,10,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114393⟩, True.intro⟩, step114394⟩, True.intro⟩, step114395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114396 : Forces 14 118 13 [1,4,0,0,9,10,11,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step151039 : Forces 14 118 14 [1,4,12,0,9,10,11,3,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151040 : Forces 14 118 14 [1,4,12,13,9,10,11,3,0,7,0,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step151041 : Forces 14 118 14 [1,4,12,0,9,10,11,3,13,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step151042 : Forces 14 118 14 [1,4,12,0,9,10,11,3,0,7,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step114397 : Forces 14 118 13 [1,4,12,0,9,10,11,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step151039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151041⟩, True.intro⟩, step151042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114398 : Forces 14 118 13 [1,4,0,12,9,10,11,3,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step114399 : Forces 14 118 13 [1,4,0,0,9,10,11,3,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step114400 : Forces 14 118 13 [1,4,0,0,9,10,11,3,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step67902 : Forces 14 118 12 [1,4,0,0,9,10,11,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114397⟩, step114398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114399⟩, True.intro⟩, step114400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67903 : Forces 14 118 12 [1,4,0,0,9,10,0,3,11,7,0,6,2] [] Required := by
  refine priced 10000 [(462,p 0x366ad435691ab41728e614729134618830c2),(307,p 0x366ad435691ab41724e610728d2c518828c2)] ?_
  decide +kernel

theorem step67904 : Forces 14 118 12 [1,4,0,0,9,10,0,3,0,7,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step35729 : Forces 14 118 11 [1,4,0,0,9,10,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step67899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67900⟩, step67901⟩, True.intro⟩, True.intro⟩, step67902⟩, True.intro⟩, step67903⟩, True.intro⟩, step67904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67905 : Forces 14 118 12 [1,4,0,0,9,0,10,3,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step67906 : Forces 14 118 12 [1,4,11,0,9,0,10,3,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step114401 : Forces 14 118 13 [1,4,0,11,9,0,10,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114402 : Forces 14 118 13 [1,4,12,11,9,0,10,3,0,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step114403 : Forces 14 118 13 [1,4,0,11,9,12,10,3,0,7,0,6,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352816938a4984a4a34618830c2),(222,p 0x6cd5a8b96940a49c4a4c2c518828c2),(889,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step114404 : Forces 14 118 13 [1,4,0,11,9,0,10,3,12,7,0,6,2] [] Required := by
  refine priced 10001 [(152,p 0x1b356a1ab48b5a05ace4c931439882c518828c2),(151,p 0xd9ab50d5a45ad04c931439882c518828c2),(152,p 0xd9ab50d5a45ad04c831439882c518828c2),(303,p 0x6cd5a85ad24c831431882c518828c2),(454,p 0x366ad42d6926418a2c418820c2)] ?_
  decide +kernel

theorem step114405 : Forces 14 118 13 [1,4,0,11,9,0,10,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step67907 : Forces 14 118 12 [1,4,0,11,9,0,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114402⟩, True.intro⟩, True.intro⟩, step114403⟩, True.intro⟩, True.intro⟩, step114404⟩, True.intro⟩, step114405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67908 : Forces 14 118 12 [1,4,0,0,9,11,10,3,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab515292814938d24418820c2)] ?_
  decide +kernel

theorem step67909 : Forces 14 118 12 [1,4,0,0,9,0,10,3,11,7,0,6,2] [] Required := by
  refine priced 9997 [(462,p 0x366ad435691ab40b59ca94629134618830c2),(307,p 0x366ad435691ab40b59c990628d2c518828c2)] ?_
  decide +kernel

theorem step114406 : Forces 14 118 13 [1,4,0,0,9,0,10,3,0,7,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step114407 : Forces 14 118 13 [1,4,12,0,9,0,10,3,0,7,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step168583 : Forces 14 118 15 [1,4,0,12,9,0,10,3,0,7,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168584 : Forces 14 118 15 [1,4,14,12,9,0,10,3,0,7,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168585 : Forces 14 118 15 [1,4,0,12,9,14,10,3,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step168586 : Forces 14 118 15 [1,4,0,12,9,0,10,3,14,7,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step151043 : Forces 14 118 14 [1,4,0,12,9,0,10,3,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step168583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168584⟩, True.intro⟩, True.intro⟩, step168585⟩, True.intro⟩, True.intro⟩, step168586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114408 : Forces 14 118 13 [1,4,0,12,9,0,10,3,0,7,11,6,2] [] Required := by
  refine advance 6 8 ?_ step151043
  decide +kernel

theorem step114409 : Forces 14 118 13 [1,4,0,0,9,12,10,3,0,7,11,6,2] [] Required := by
  refine priced 9996 [(123,p 0x6cd4a05a4e29261292912c518828c2),(1358,p 0x15292812938d24418820c2),(247,p 0x15292812938b1c318818c2)] ?_
  decide +kernel

theorem step114410 : Forces 14 118 13 [1,4,0,0,9,0,10,3,12,7,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step67910 : Forces 14 118 12 [1,4,0,0,9,0,10,3,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step114406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114407⟩, step114408⟩, True.intro⟩, step114409⟩, True.intro⟩, True.intro⟩, step114410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35730 : Forces 14 118 11 [1,4,0,0,9,0,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step67905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67906⟩, step67907⟩, True.intro⟩, step67908⟩, True.intro⟩, True.intro⟩, step67909⟩, True.intro⟩, step67910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35731 : Forces 14 118 11 [1,4,0,0,9,0,0,3,10,7,0,6,2] [] Required := by
  refine priced 115 [(3,p 0x6cd5a86ad235682ea94629134618830c2),(2,p 0x6cd5a86ad235682e990628f34518828c2),(3,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step35732 : Forces 14 118 11 [1,4,0,0,9,0,0,3,0,7,10,6,2] [] Required := by
  refine priced 9998 [(206,p 0x1b35282a990629134518828c2),(103,p 0x1b31282a890628f2c518828c2),(619,p 0x17292826890628d2c418820c2),(103,p 0x1529282288c628d24418820c2),(515,p 0x1529282288c628b24318818c2)] ?_
  decide +kernel

theorem step18929 : Forces 14 118 10 [1,4,0,0,9,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step35726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35727⟩, step35728⟩, True.intro⟩, step35729⟩, step35730⟩, True.intro⟩, step35731⟩, True.intro⟩, step35732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35733 : Forces 14 118 11 [1,4,0,0,0,9,0,3,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step67911 : Forces 14 118 12 [1,4,10,0,0,9,0,3,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step67912 : Forces 14 118 12 [1,4,10,11,0,9,0,3,0,7,0,6,2] [] Required := by
  refine priced 9999 [(244,p 0x366ad454a4a0a92731118a40c51852882942),(1341,p 0xd9ab51529282641cc3462902946),(122,p 0x6cb5a8a94941320e61a2948),(488,p 0x992940739c294a)] ?_
  decide +kernel

theorem step114411 : Forces 14 118 13 [1,4,10,0,11,9,0,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114412 : Forces 14 118 13 [1,4,10,12,11,9,0,3,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step114413 : Forces 14 118 13 [1,4,10,0,11,9,12,3,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114414 : Forces 14 118 13 [1,4,10,0,11,9,0,3,12,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step114415 : Forces 14 118 13 [1,4,10,0,11,9,0,3,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step67913 : Forces 14 118 12 [1,4,10,0,11,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114412⟩, True.intro⟩, True.intro⟩, step114413⟩, True.intro⟩, step114414⟩, True.intro⟩, step114415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67914 : Forces 14 118 12 [1,4,10,0,0,9,11,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step67915 : Forces 14 118 12 [1,4,10,0,0,9,0,3,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step67916 : Forces 14 118 12 [1,4,10,0,0,9,0,3,0,7,11,6,2] [] Required := by
  refine priced 10000 [(556,p 0xb96941320e61e68841842082102),(555,p 0xa94941320e61e68841842082102),(556,p 0xa94941120e61a58841842082102),(277,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step35734 : Forces 14 118 11 [1,4,10,0,0,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step67911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67912⟩, step67913⟩, True.intro⟩, step67914⟩, True.intro⟩, step67915⟩, True.intro⟩, step67916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35735 : Forces 14 118 11 [1,4,0,10,0,9,0,3,0,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step67917 : Forces 14 118 12 [1,4,0,0,10,9,0,3,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step114416 : Forces 14 118 13 [1,4,11,0,10,9,0,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114417 : Forces 14 118 13 [1,4,11,12,10,9,0,3,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step114418 : Forces 14 118 13 [1,4,11,0,10,9,12,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step114419 : Forces 14 118 13 [1,4,11,0,10,9,0,3,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step114420 : Forces 14 118 13 [1,4,11,0,10,9,0,3,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step67918 : Forces 14 118 12 [1,4,11,0,10,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114417⟩, True.intro⟩, True.intro⟩, step114418⟩, True.intro⟩, step114419⟩, True.intro⟩, step114420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67919 : Forces 14 118 12 [1,4,0,11,10,9,0,3,0,7,0,6,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad46cd4a0a94730839441c834618830c2),(333,p 0x1b356a2a52504c839841ca24418820c2),(334,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step67920 : Forces 14 118 12 [1,4,0,0,10,9,11,3,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab515292814938d24418820c2)] ?_
  decide +kernel

theorem step67921 : Forces 14 118 12 [1,4,0,0,10,9,0,3,11,7,0,6,2] [] Required := by
  refine priced 10000 [(462,p 0x366ad435691ab41728e614729134618830c2),(307,p 0x366ad435691ab41724e610728d2c518828c2)] ?_
  decide +kernel

theorem step67922 : Forces 14 118 12 [1,4,0,0,10,9,0,3,0,7,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step35736 : Forces 14 118 11 [1,4,0,0,10,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step67917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67918⟩, step67919⟩, True.intro⟩, True.intro⟩, step67920⟩, True.intro⟩, step67921⟩, True.intro⟩, step67922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35737 : Forces 14 118 11 [1,4,0,0,0,9,10,3,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x6cd5a8b94940a49c4a4c44d2c418820c2),(527,p 0x366ad454a4a0524e44d24418820c2),(526,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step35738 : Forces 14 118 11 [1,4,0,0,0,9,0,3,10,7,0,6,2] [] Required := by
  refine priced 10004 [(444,p 0x6cd5a86ad235682a51cc4cf34618830c2),(190,p 0x6cd5a86ad235682a49cc44d34518828c2),(152,p 0x366ad42d692a49cc44d24418820c2),(266,p 0x1b2d6a2641cc34b24418820c2),(89,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step35739 : Forces 14 118 11 [1,4,0,0,0,9,0,3,0,7,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18930 : Forces 14 118 10 [1,4,0,0,0,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step35733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35734⟩, step35735⟩, step35736⟩, True.intro⟩, step35737⟩, True.intro⟩, step35738⟩, True.intro⟩, step35739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18931 : Forces 14 118 10 [1,4,0,0,0,0,9,3,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step18932 : Forces 14 118 10 [1,4,0,0,0,0,0,3,9,7,0,6,2] [] Required := by
  refine priced 9999 [(131,p 0xd9ab50d5a46ad05d54cf34518828c2),(196,p 0xd9ab50d5a462d055544f34518828c2),(392,p 0xd9ab50d5a45ad055344f34518828c2),(196,p 0xd9ab50d5a45ad055344d2c518828c2),(65,p 0x365ad455334b24418820c2)] ?_
  decide +kernel

theorem step18933 : Forces 14 118 10 [1,4,0,0,0,0,0,3,0,7,9,6,2] [] Required := by
  refine priced 7 [(1,p 0x2e5a504d144d2c418820c2)] ?_
  decide +kernel

end Pure14L118
