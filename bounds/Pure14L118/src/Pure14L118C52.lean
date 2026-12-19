import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12712 : Forces 14 118 10 [1,5,0,0,0,0,0,2,0,8,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step23854 : Forces 14 118 11 [1,5,9,0,0,0,0,2,0,8,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step23855 : Forces 14 118 11 [1,5,9,10,0,0,0,2,0,8,0,4,3] [] Required := by
  refine priced 10002 [(476,p 0x6cd5a8a94941544f18a40a51852882942),(476,p 0x6cd5a8a94941544d18a40a51852882942),(477,p 0xd9ab51529282689a3148),(238,p 0xd96b5152928226962948),(476,p 0x5ad64c94a089a294a)] ?_
  decide +kernel

theorem step44588 : Forces 14 118 12 [1,5,9,0,10,0,0,2,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step44589 : Forces 14 118 12 [1,5,9,11,10,0,0,2,0,8,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8b9694134c83143188)] ?_
  decide +kernel

theorem step83344 : Forces 14 118 13 [1,5,9,0,10,11,0,2,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83345 : Forces 14 118 13 [1,5,9,12,10,11,0,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step83346 : Forces 14 118 13 [1,5,9,0,10,11,12,2,0,8,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step83347 : Forces 14 118 13 [1,5,9,0,10,11,0,2,12,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step83348 : Forces 14 118 13 [1,5,9,0,10,11,0,2,0,8,12,4,3] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(1666,p 0x992940839c2108)] ?_
  decide +kernel

theorem step44590 : Forces 14 118 12 [1,5,9,0,10,11,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83345⟩, True.intro⟩, True.intro⟩, step83346⟩, True.intro⟩, step83347⟩, True.intro⟩, step83348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44591 : Forces 14 118 12 [1,5,9,0,10,0,11,2,0,8,0,4,3] [] Required := by
  refine priced 9997 [(172,p 0x366ad46cd4a05a4e4c831488a41852082902),(173,p 0x366ad464b4a0524e4c831468a41852082902),(689,p 0x366ad454a4a0524e44831468a41842082102),(345,p 0x366ad454a4a04a4e44831458841842082102)] ?_
  decide +kernel

theorem step44592 : Forces 14 118 12 [1,5,9,0,10,0,0,2,11,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step44593 : Forces 14 118 12 [1,5,9,0,10,0,0,2,0,8,11,4,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step23856 : Forces 14 118 11 [1,5,9,0,10,0,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44589⟩, True.intro⟩, step44590⟩, step44591⟩, True.intro⟩, step44592⟩, True.intro⟩, step44593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44594 : Forces 14 118 12 [1,5,9,0,0,10,0,2,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step44595 : Forces 14 118 12 [1,5,9,11,0,10,0,2,0,8,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step83349 : Forces 14 118 13 [1,5,9,0,11,10,0,2,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83350 : Forces 14 118 13 [1,5,9,12,11,10,0,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step83351 : Forces 14 118 13 [1,5,9,0,11,10,12,2,0,8,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step83352 : Forces 14 118 13 [1,5,9,0,11,10,0,2,12,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step83353 : Forces 14 118 13 [1,5,9,0,11,10,0,2,0,8,12,4,3] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(1666,p 0x992940839c2108)] ?_
  decide +kernel

theorem step44596 : Forces 14 118 12 [1,5,9,0,11,10,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83350⟩, True.intro⟩, True.intro⟩, step83351⟩, True.intro⟩, step83352⟩, True.intro⟩, step83353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44597 : Forces 14 118 12 [1,5,9,0,0,10,11,2,0,8,0,4,3] [] Required := by
  refine priced 10002 [(270,p 0x366ad45ca4a0524e25262268a41842082102),(271,p 0x366ad454a4a0524e25262268a41842082102),(270,p 0x366ad454a4a0524e25262268841842082102),(540,p 0x1b356a2a525025271e68841842082102),(271,p 0x1b356a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step44598 : Forces 14 118 12 [1,5,9,0,0,10,0,2,11,8,0,4,3] [] Required := by
  refine priced 102 [(5,p 0x366ad435691ab41528e62678c41862083102),(3,p 0x1b356a16b49324e61e68841842082102),(3,p 0xd9ab51320e61e68841842082102),(1,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step44599 : Forces 14 118 12 [1,5,9,0,0,10,0,2,0,8,11,4,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step23857 : Forces 14 118 11 [1,5,9,0,0,10,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44595⟩, step44596⟩, True.intro⟩, step44597⟩, True.intro⟩, step44598⟩, True.intro⟩, step44599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23858 : Forces 14 118 11 [1,5,9,0,0,0,10,2,0,8,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c89e58a41842082102)] ?_
  decide +kernel

theorem step23859 : Forces 14 118 11 [1,5,9,0,0,0,0,2,10,8,0,4,3] [] Required := by
  refine priced 49 [(1,p 0x6cd5a86ad235682eaa688c41862083102),(3,p 0x6cd5a86ad235682aaa668c41852082902),(1,p 0x226962108)] ?_
  decide +kernel

theorem step23860 : Forces 14 118 11 [1,5,9,0,0,0,0,2,0,8,10,4,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step12713 : Forces 14 118 10 [1,5,9,0,0,0,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step23854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23855⟩, step23856⟩, step23857⟩, step23858⟩, True.intro⟩, step23859⟩, True.intro⟩, step23860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12714 : Forces 14 118 10 [1,5,0,9,0,0,0,2,0,8,0,4,3] [] Required := by
  refine priced 9999 [(152,p 0xd9ab51b35282aaa6414834618830c2),(272,p 0xd9ab51b35282a9a2414834518828c2),(91,p 0xd9ab51529282a8a231482c518828c2),(273,p 0xd9ab51529282689e31482c418820c2),(182,p 0xd9ab51529282689e314824418820c2),(272,p 0xd9ab51529282689a314824418820c2)] ?_
  decide +kernel

theorem step23861 : Forces 14 118 11 [1,5,0,0,9,0,0,2,0,8,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step44600 : Forces 14 118 12 [1,5,10,0,9,0,0,2,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step44601 : Forces 14 118 12 [1,5,10,11,9,0,0,2,0,8,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8b9694134c83143188)] ?_
  decide +kernel

theorem step83354 : Forces 14 118 13 [1,5,10,0,9,11,0,2,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83355 : Forces 14 118 13 [1,5,10,12,9,11,0,2,0,8,0,4,3] [] Required := by
  refine priced 10000 [(769,p 0x366ad46cb4a0a92730839439c8),(385,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step83356 : Forces 14 118 13 [1,5,10,0,9,11,12,2,0,8,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x1b356a366a502d2714930949488c41862083102),(465,p 0x6cd5a8a94940a49c68a41842082102),(697,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step83357 : Forces 14 118 13 [1,5,10,0,9,11,0,2,12,8,0,4,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step83358 : Forces 14 118 13 [1,5,10,0,9,11,0,2,0,8,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44602 : Forces 14 118 12 [1,5,10,0,9,11,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83355⟩, True.intro⟩, True.intro⟩, step83356⟩, True.intro⟩, step83357⟩, True.intro⟩, step83358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44603 : Forces 14 118 12 [1,5,10,0,9,0,11,2,0,8,0,4,3] [] Required := by
  refine priced 9997 [(172,p 0x366ad46cd4a05a4e4c831488a41852082902),(173,p 0x366ad464b4a0524e4c831468a41852082902),(689,p 0x366ad454a4a0524e44831468a41842082102),(345,p 0x366ad454a4a04a4e44831458841842082102)] ?_
  decide +kernel

theorem step44604 : Forces 14 118 12 [1,5,10,0,9,0,0,2,11,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step44605 : Forces 14 118 12 [1,5,10,0,9,0,0,2,0,8,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23862 : Forces 14 118 11 [1,5,10,0,9,0,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44601⟩, True.intro⟩, step44602⟩, step44603⟩, True.intro⟩, step44604⟩, True.intro⟩, step44605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23863 : Forces 14 118 11 [1,5,0,10,9,0,0,2,0,8,0,4,3] [] Required := by
  refine priced 49 [(1,p 0x6cd5a8d9a9417549314418834618830c2),(1,p 0x6cd5a8d9a94154c831441882c518828c2),(4,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step44606 : Forces 14 118 12 [1,5,0,0,9,10,0,2,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83359 : Forces 14 118 13 [1,5,11,0,9,10,0,2,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83360 : Forces 14 118 13 [1,5,11,12,9,10,0,2,0,8,0,4,3] [] Required := by
  refine priced 10000 [(769,p 0x366ad46cb4a0a92730839439c8),(385,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step83361 : Forces 14 118 13 [1,5,11,0,9,10,12,2,0,8,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x1b356a366a502d2714930949488c41862083102),(465,p 0x6cd5a8a94940a49c68a41842082102),(697,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step83362 : Forces 14 118 13 [1,5,11,0,9,10,0,2,12,8,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83363 : Forces 14 118 13 [1,5,11,0,9,10,0,2,0,8,12,4,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step44607 : Forces 14 118 12 [1,5,11,0,9,10,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83360⟩, True.intro⟩, True.intro⟩, step83361⟩, True.intro⟩, step83362⟩, True.intro⟩, step83363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44608 : Forces 14 118 12 [1,5,0,11,9,10,0,2,0,8,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44609 : Forces 14 118 12 [1,5,0,0,9,10,11,2,0,8,0,4,3] [] Required := by
  refine priced 9998 [(172,p 0x1b356a366a502d271293112c518828c2),(173,p 0x1b356a325a50292712930d2c518828c2),(689,p 0xd9ab515292814938d2c418820c2),(345,p 0xd9ab515292812938b24418820c2)] ?_
  decide +kernel

theorem step44610 : Forces 14 118 12 [1,5,0,0,9,10,0,2,11,8,0,4,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step44611 : Forces 14 118 12 [1,5,0,0,9,10,0,2,0,8,11,4,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step23864 : Forces 14 118 11 [1,5,0,0,9,10,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44607⟩, step44608⟩, True.intro⟩, True.intro⟩, step44609⟩, True.intro⟩, step44610⟩, True.intro⟩, step44611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23865 : Forces 14 118 11 [1,5,0,0,9,0,10,2,0,8,0,4,3] [] Required := by
  refine priced 10001 [(118,p 0x6cd5a8d9a940b49ca92629134518828c2),(176,p 0x6cd5a8d9a940a49c99062912c518828c2),(471,p 0x6cd5a8a94940a49c890628d2c418820c2),(59,p 0x6cd5a8a94940a49c890628b2c418820c2),(470,p 0x6cd5a8a94940949c890628b2c418820c2),(59,p 0x6cd5a8a94940949c88c628b24318818c2)] ?_
  decide +kernel

theorem step23866 : Forces 14 118 11 [1,5,0,0,9,0,0,2,10,8,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step23867 : Forces 14 118 11 [1,5,0,0,9,0,0,2,0,8,10,4,3] [] Required := by
  refine priced 10004 [(286,p 0x1b35282a990628f34518828c2),(857,p 0x17292826890628d2c418820c2),(286,p 0x1529282288c628b24318818c2)] ?_
  decide +kernel

theorem step12715 : Forces 14 118 10 [1,5,0,0,9,0,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step23861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23862⟩, step23863⟩, True.intro⟩, step23864⟩, step23865⟩, True.intro⟩, step23866⟩, True.intro⟩, step23867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23868 : Forces 14 118 11 [1,5,0,0,0,9,0,2,0,8,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step44612 : Forces 14 118 12 [1,5,10,0,0,9,0,2,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step44613 : Forces 14 118 12 [1,5,10,11,0,9,0,2,0,8,0,4,3] [] Required := by
  refine priced 10002 [(139,p 0x366ad46cd4a0a94731120a40c51862883142),(139,p 0x366ad454a4a0a92731118a40c51852882942),(1250,p 0xd9ab51529282641cc3462902946),(416,p 0x992940839c294a)] ?_
  decide +kernel

theorem step83364 : Forces 14 118 13 [1,5,10,0,11,9,0,2,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83365 : Forces 14 118 13 [1,5,10,12,11,9,0,2,0,8,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c8),(555,p 0x1b356a2a52504c839841ca)] ?_
  decide +kernel

theorem step83366 : Forces 14 118 13 [1,5,10,0,11,9,12,2,0,8,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x1b356a366a502d2714930949488c41862083102),(465,p 0x6cd5a8a94940a49c68a41842082102),(697,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step83367 : Forces 14 118 13 [1,5,10,0,11,9,0,2,12,8,0,4,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step83368 : Forces 14 118 13 [1,5,10,0,11,9,0,2,0,8,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44614 : Forces 14 118 12 [1,5,10,0,11,9,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83365⟩, True.intro⟩, True.intro⟩, step83366⟩, True.intro⟩, step83367⟩, True.intro⟩, step83368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44615 : Forces 14 118 12 [1,5,10,0,0,9,11,2,0,8,0,4,3] [] Required := by
  refine priced 10002 [(270,p 0x366ad45ca4a0524e25262268a41842082102),(271,p 0x366ad454a4a0524e25262268a41842082102),(270,p 0x366ad454a4a0524e25262268841842082102),(540,p 0x1b356a2a525025271e68841842082102),(271,p 0x1b356a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step44616 : Forces 14 118 12 [1,5,10,0,0,9,0,2,11,8,0,4,3] [] Required := by
  refine priced 102 [(5,p 0x366ad435691ab41528e62678c41862083102),(3,p 0x1b356a16b49324e61e68841842082102),(3,p 0xd9ab51320e61e68841842082102),(1,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step44617 : Forces 14 118 12 [1,5,10,0,0,9,0,2,0,8,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23869 : Forces 14 118 11 [1,5,10,0,0,9,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44613⟩, step44614⟩, True.intro⟩, step44615⟩, True.intro⟩, step44616⟩, True.intro⟩, step44617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23870 : Forces 14 118 11 [1,5,0,10,0,9,0,2,0,8,0,4,3] [] Required := by
  refine priced 9996 [(74,p 0x6cd5a8d9a941928e626494834618830c2),(333,p 0x6cd5a8d9a941524e622414834618830c2),(37,p 0x6cd5a8a94941524e622314824418820c2),(741,p 0x6cd5a8a94941320e61e314824418820c2),(74,p 0x6cb5a8a94941320e61a294824418820c2)] ?_
  decide +kernel

theorem step44618 : Forces 14 118 12 [1,5,0,0,10,9,0,2,0,8,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83369 : Forces 14 118 13 [1,5,11,0,10,9,0,2,0,8,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83370 : Forces 14 118 13 [1,5,11,12,10,9,0,2,0,8,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c8),(555,p 0x1b356a2a52504c839841ca)] ?_
  decide +kernel

theorem step83371 : Forces 14 118 13 [1,5,11,0,10,9,12,2,0,8,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x1b356a366a502d2714930949488c41862083102),(465,p 0x6cd5a8a94940a49c68a41842082102),(697,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step83372 : Forces 14 118 13 [1,5,11,0,10,9,0,2,12,8,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83373 : Forces 14 118 13 [1,5,11,0,10,9,0,2,0,8,12,4,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step44619 : Forces 14 118 12 [1,5,11,0,10,9,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step83369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83370⟩, True.intro⟩, True.intro⟩, step83371⟩, True.intro⟩, step83372⟩, True.intro⟩, step83373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44620 : Forces 14 118 12 [1,5,0,11,10,9,0,2,0,8,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44621 : Forces 14 118 12 [1,5,0,0,10,9,11,2,0,8,0,4,3] [] Required := by
  refine priced 9998 [(172,p 0x1b356a366a502d271293112c518828c2),(173,p 0x1b356a325a50292712930d2c518828c2),(689,p 0xd9ab515292814938d2c418820c2),(345,p 0xd9ab515292812938b24418820c2)] ?_
  decide +kernel

theorem step44622 : Forces 14 118 12 [1,5,0,0,10,9,0,2,11,8,0,4,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step44623 : Forces 14 118 12 [1,5,0,0,10,9,0,2,0,8,11,4,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step23871 : Forces 14 118 11 [1,5,0,0,10,9,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step44618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44619⟩, step44620⟩, True.intro⟩, True.intro⟩, step44621⟩, True.intro⟩, step44622⟩, True.intro⟩, step44623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23872 : Forces 14 118 11 [1,5,0,0,0,9,10,2,0,8,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c44d2c418820c2),(1,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step23873 : Forces 14 118 11 [1,5,0,0,0,9,0,2,10,8,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad22d682649cc3cd24418820c2),(1,p 0x1b356a2649cc3cd24418820c2)] ?_
  decide +kernel

theorem step23874 : Forces 14 118 11 [1,5,0,0,0,9,0,2,0,8,10,4,3] [] Required := by
  refine priced 10001 [(21,p 0x1b35283251cc4d134518828c2),(271,p 0x1b35282a49cc44d34518828c2),(21,p 0x1b35282a49cc44d2c518828c2),(42,p 0x1529282641cc44d24418820c2),(1086,p 0x1529282641cc3cd24418820c2),(41,p 0x1529282641cc3cb1c318818c2)] ?_
  decide +kernel

theorem step12716 : Forces 14 118 10 [1,5,0,0,0,9,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step23868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23869⟩, step23870⟩, step23871⟩, True.intro⟩, step23872⟩, True.intro⟩, step23873⟩, True.intro⟩, step23874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12717 : Forces 14 118 10 [1,5,0,0,0,0,9,2,0,8,0,4,3] [] Required := by
  refine priced 10003 [(175,p 0xd9ab51b35281693954d134518828c2),(176,p 0xd9ab5172d2814939344d2c518828c2),(351,p 0xd9ab515292814939144d2c418820c2),(351,p 0xd9ab51529281293913cd24418820c2),(351,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step12718 : Forces 14 118 10 [1,5,0,0,0,0,0,2,9,8,0,4,3] [] Required := by
  refine priced 10000 [(405,p 0xd9ab50d5a46ad05d54d134518828c2),(57,p 0xd9ab50d5a46ad055344f34518828c2),(347,p 0xd9ab50d5a45ad055344f34518828c2),(58,p 0xd9ab50d5a45ad04d134d2c418820c2)] ?_
  decide +kernel

theorem step12719 : Forces 14 118 10 [1,5,0,0,0,0,0,2,0,8,9,4,3] [] Required := by
  refine priced 9999 [(127,p 0x366a5055344f34518828c2),(63,p 0x366a5055344f2c518828c2),(126,p 0x366a504d144d2c518828c2),(1076,p 0x2a52504d13cd24418820c2),(190,p 0x2a525045134b1c318818c2),(64,p 0x1a294a)] ?_
  decide +kernel

theorem step6018 : Forces 14 118 9 [1,5,0,0,0,0,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step12712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12713⟩, step12714⟩, step12715⟩, step12716⟩, step12717⟩, True.intro⟩, step12718⟩, True.intro⟩, step12719⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
