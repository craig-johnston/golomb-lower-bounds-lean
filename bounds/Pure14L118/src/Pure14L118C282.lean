import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29150 : Forces 14 118 11 [1,3,0,0,6,0,0,5,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step53846 : Forces 14 118 12 [1,3,10,0,6,0,0,5,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step53847 : Forces 14 118 12 [1,3,10,11,6,0,0,5,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step93469 : Forces 14 118 13 [1,3,10,0,6,11,0,5,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step93470 : Forces 14 118 13 [1,3,10,12,6,11,0,5,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step93471 : Forces 14 118 13 [1,3,10,0,6,11,12,5,0,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step93472 : Forces 14 118 13 [1,3,10,0,6,11,0,5,12,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step174517 : Forces 14 118 16 [1,3,10,0,6,11,0,5,0,8,12,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step174518 : Forces 14 118 16 [1,3,10,15,6,11,0,5,0,8,12,7,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step174519 : Forces 14 118 16 [1,3,10,0,6,11,15,5,0,8,12,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step174520 : Forces 14 118 16 [1,3,10,0,6,11,0,5,15,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step162755 : Forces 14 118 15 [1,3,10,0,6,11,0,5,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step174517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174518⟩, True.intro⟩, True.intro⟩, step174519⟩, True.intro⟩, step174520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136306 : Forces 14 118 14 [1,3,10,0,6,11,0,5,0,8,12,7,2] [] Required := by
  refine advance 0 3 ?_ step162755
  decide +kernel

theorem step93473 : Forces 14 118 13 [1,3,10,0,6,11,0,5,0,8,12,7,2] [] Required := by
  refine advance 1 3 ?_ step136306
  decide +kernel

theorem step53848 : Forces 14 118 12 [1,3,10,0,6,11,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step93469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93470⟩, True.intro⟩, True.intro⟩, step93471⟩, True.intro⟩, step93472⟩, True.intro⟩, step93473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93474 : Forces 14 118 13 [1,3,10,0,6,0,11,5,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step93475 : Forces 14 118 13 [1,3,10,12,6,0,11,5,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step174521 : Forces 14 118 16 [1,3,10,0,6,12,11,5,0,8,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174522 : Forces 14 118 16 [1,3,10,15,6,12,11,5,0,8,0,7,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step174523 : Forces 14 118 16 [1,3,10,0,6,12,11,5,15,8,0,7,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step174524 : Forces 14 118 16 [1,3,10,0,6,12,11,5,0,8,15,7,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step162756 : Forces 14 118 15 [1,3,10,0,6,12,11,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step174521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174523⟩, True.intro⟩, step174524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136307 : Forces 14 118 14 [1,3,10,0,6,12,11,5,0,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step162756
  decide +kernel

theorem step93476 : Forces 14 118 13 [1,3,10,0,6,12,11,5,0,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step136307
  decide +kernel

theorem step93477 : Forces 14 118 13 [1,3,10,0,6,0,11,5,12,8,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0xd9ab50d5a45ad04c831468a41852082902),(741,p 0x6cd5a85ad24c831468a41852082902),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step93478 : Forces 14 118 13 [1,3,10,0,6,0,11,5,0,8,12,7,2] [] Required := by
  refine priced 10 [(1,p 0x5cb4a0524e44831468a41852082902),(1,p 0x264a503463142108),(1,p 0x318c)] ?_
  decide +kernel

theorem step53849 : Forces 14 118 12 [1,3,10,0,6,0,11,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step93474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93475⟩, True.intro⟩, step93476⟩, True.intro⟩, True.intro⟩, step93477⟩, True.intro⟩, step93478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53850 : Forces 14 118 12 [1,3,10,0,6,0,0,5,11,8,0,7,2] [] Required := by
  refine priced 10001 [(291,p 0x366ad435691ab41554931478c41862083102),(97,p 0x366ad4356918b4154c931468c41852082902),(292,p 0x366ad4356916b4154c931468a41852082902),(97,p 0x366ad4356916b4154c831468a41852082902),(194,p 0x366ad42d6916b4154c831468a41852082902)] ?_
  decide +kernel

theorem step53851 : Forces 14 118 12 [1,3,10,0,6,0,0,5,0,8,11,7,2] [] Required := by
  refine priced 10000 [(909,p 0xb94941344831468a41852082902),(1364,p 0xa9294113463142108),(454,p 0x1294913463142108)] ?_
  decide +kernel

theorem step29151 : Forces 14 118 11 [1,3,10,0,6,0,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step53846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53847⟩, True.intro⟩, step53848⟩, step53849⟩, True.intro⟩, step53850⟩, True.intro⟩, step53851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29152 : Forces 14 118 11 [1,3,0,10,6,0,0,5,0,8,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9894154c8314418834518828c2),(527,p 0x6cd5a8b96941344831439882c518828c2)] ?_
  decide +kernel

theorem step53852 : Forces 14 118 12 [1,3,0,0,6,10,0,5,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93479 : Forces 14 118 13 [1,3,11,0,6,10,0,5,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step93480 : Forces 14 118 13 [1,3,11,12,6,10,0,5,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step136308 : Forces 14 118 14 [1,3,11,0,6,10,12,5,0,8,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step136309 : Forces 14 118 14 [1,3,11,13,6,10,12,5,0,8,0,7,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step136310 : Forces 14 118 14 [1,3,11,0,6,10,12,5,13,8,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48c5a078c41862083102),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step136311 : Forces 14 118 14 [1,3,11,0,6,10,12,5,0,8,13,7,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step93481 : Forces 14 118 13 [1,3,11,0,6,10,12,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step136308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136310⟩, True.intro⟩, step136311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93482 : Forces 14 118 13 [1,3,11,0,6,10,0,5,12,8,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step136312 : Forces 14 118 14 [1,3,11,0,6,10,0,5,0,8,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step136313 : Forces 14 118 14 [1,3,11,13,6,10,0,5,0,8,12,7,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step136314 : Forces 14 118 14 [1,3,11,0,6,10,13,5,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step136315 : Forces 14 118 14 [1,3,11,0,6,10,0,5,13,8,12,7,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step93483 : Forces 14 118 13 [1,3,11,0,6,10,0,5,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step136312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136313⟩, True.intro⟩, True.intro⟩, step136314⟩, True.intro⟩, step136315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53853 : Forces 14 118 12 [1,3,11,0,6,10,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step93479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93480⟩, True.intro⟩, True.intro⟩, step93481⟩, True.intro⟩, step93482⟩, True.intro⟩, step93483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53854 : Forces 14 118 12 [1,3,0,11,6,10,0,5,0,8,0,7,2] [] Required := by
  refine priced 9996 [(208,p 0x366ad46cd4a0a94730939441c834618830c2),(625,p 0x366ad46cb4a0a92730839441c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step53855 : Forces 14 118 12 [1,3,0,0,6,10,11,5,0,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step53856 : Forces 14 118 12 [1,3,0,0,6,10,0,5,11,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step93484 : Forces 14 118 13 [1,3,0,0,6,10,0,5,0,8,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93485 : Forces 14 118 13 [1,3,12,0,6,10,0,5,0,8,11,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step93486 : Forces 14 118 13 [1,3,0,12,6,10,0,5,0,8,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step93487 : Forces 14 118 13 [1,3,0,0,6,10,12,5,0,8,11,7,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step93488 : Forces 14 118 13 [1,3,0,0,6,10,0,5,12,8,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53857 : Forces 14 118 12 [1,3,0,0,6,10,0,5,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step93484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93485⟩, step93486⟩, True.intro⟩, True.intro⟩, step93487⟩, True.intro⟩, step93488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29153 : Forces 14 118 11 [1,3,0,0,6,10,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step53852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53853⟩, step53854⟩, True.intro⟩, True.intro⟩, step53855⟩, True.intro⟩, step53856⟩, True.intro⟩, step53857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53858 : Forces 14 118 12 [1,3,0,0,6,0,10,5,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53859 : Forces 14 118 12 [1,3,11,0,6,0,10,5,0,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step53860 : Forces 14 118 12 [1,3,0,11,6,0,10,5,0,8,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad46cb4a0524e4c831441882c518828c2),(278,p 0x366ad464a4a0524e4c831441882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step93489 : Forces 14 118 13 [1,3,0,0,6,11,10,5,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step93490 : Forces 14 118 13 [1,3,12,0,6,11,10,5,0,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step93491 : Forces 14 118 13 [1,3,0,12,6,11,10,5,0,8,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(445,p 0x6cd5a8b94940a49c4a4c2c518828c2),(222,p 0x366ad45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step93492 : Forces 14 118 13 [1,3,0,0,6,11,10,5,12,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step93493 : Forces 14 118 13 [1,3,0,0,6,11,10,5,0,8,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step53861 : Forces 14 118 12 [1,3,0,0,6,11,10,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step93489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93490⟩, step93491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93492⟩, True.intro⟩, step93493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53862 : Forces 14 118 12 [1,3,0,0,6,0,10,5,11,8,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356918b40b59ca92628f2c518828c2),(527,p 0xd9ab50b5a4990628d2c518828c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step93494 : Forces 14 118 13 [1,3,0,0,6,0,10,5,0,8,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step93495 : Forces 14 118 13 [1,3,12,0,6,0,10,5,0,8,11,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step93496 : Forces 14 118 13 [1,3,0,12,6,0,10,5,0,8,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step93497 : Forces 14 118 13 [1,3,0,0,6,12,10,5,0,8,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step93498 : Forces 14 118 13 [1,3,0,0,6,0,10,5,12,8,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53863 : Forces 14 118 12 [1,3,0,0,6,0,10,5,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step93494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93495⟩, step93496⟩, True.intro⟩, step93497⟩, True.intro⟩, True.intro⟩, step93498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29154 : Forces 14 118 11 [1,3,0,0,6,0,10,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step53858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53859⟩, step53860⟩, True.intro⟩, step53861⟩, True.intro⟩, True.intro⟩, step53862⟩, True.intro⟩, step53863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29155 : Forces 14 118 11 [1,3,0,0,6,0,0,5,10,8,0,7,2] [] Required := by
  refine priced 10002 [(455,p 0x6cd5a86ad235682aa92628f34618830c2),(454,p 0x6cd5a86ad22d682a990628d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step53864 : Forces 14 118 12 [1,3,0,0,6,0,0,5,0,8,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step53865 : Forces 14 118 12 [1,3,11,0,6,0,0,5,0,8,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step53866 : Forces 14 118 12 [1,3,0,11,6,0,0,5,0,8,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step53867 : Forces 14 118 12 [1,3,0,0,6,11,0,5,0,8,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step93499 : Forces 14 118 13 [1,3,0,0,6,0,11,5,0,8,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step93500 : Forces 14 118 13 [1,3,12,0,6,0,11,5,0,8,10,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step93501 : Forces 14 118 13 [1,3,0,12,6,0,11,5,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step93502 : Forces 14 118 13 [1,3,0,0,6,12,11,5,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step93503 : Forces 14 118 13 [1,3,0,0,6,0,11,5,12,8,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step53868 : Forces 14 118 12 [1,3,0,0,6,0,11,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step93499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93500⟩, step93501⟩, True.intro⟩, step93502⟩, True.intro⟩, True.intro⟩, step93503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53869 : Forces 14 118 12 [1,3,0,0,6,0,0,5,11,8,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step29156 : Forces 14 118 11 [1,3,0,0,6,0,0,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step53864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53865⟩, step53866⟩, True.intro⟩, step53867⟩, step53868⟩, True.intro⟩, step53869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15544 : Forces 14 118 10 [1,3,0,0,6,0,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step29150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29151⟩, step29152⟩, True.intro⟩, step29153⟩, step29154⟩, True.intro⟩, step29155⟩, True.intro⟩, step29156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7528 : Forces 14 118 9 [1,3,0,0,6,0,0,5,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15544
  decide +kernel

theorem step29157 : Forces 14 118 11 [1,3,0,0,6,0,0,5,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step29158 : Forces 14 118 11 [1,3,10,0,6,0,0,5,0,0,8,7,2] [] Required := by
  refine priced 11 [(1,p 0x36b94941344831468a41852082902),(1,p 0x2e99294113463142908),(1,p 0x55325281e318c),(1,p 0x1525291e318c)] ?_
  decide +kernel

theorem step53870 : Forces 14 118 12 [1,3,0,10,6,0,0,5,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step53871 : Forces 14 118 12 [1,3,11,10,6,0,0,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step53872 : Forces 14 118 12 [1,3,0,10,6,11,0,5,0,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step53873 : Forces 14 118 12 [1,3,0,10,6,0,11,5,0,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step53874 : Forces 14 118 12 [1,3,0,10,6,0,0,5,11,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step93504 : Forces 14 118 13 [1,3,0,10,6,0,0,5,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step93505 : Forces 14 118 13 [1,3,12,10,6,0,0,5,0,11,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step93506 : Forces 14 118 13 [1,3,0,10,6,12,0,5,0,11,8,7,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step93507 : Forces 14 118 13 [1,3,0,10,6,0,12,5,0,11,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93508 : Forces 14 118 13 [1,3,0,10,6,0,0,5,12,11,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step53875 : Forces 14 118 12 [1,3,0,10,6,0,0,5,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step93504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93505⟩, True.intro⟩, True.intro⟩, step93506⟩, step93507⟩, True.intro⟩, step93508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29159 : Forces 14 118 11 [1,3,0,10,6,0,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step53870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53871⟩, True.intro⟩, True.intro⟩, step53872⟩, step53873⟩, True.intro⟩, step53874⟩, step53875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53876 : Forces 14 118 12 [1,3,0,0,6,10,0,5,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step53877 : Forces 14 118 12 [1,3,11,0,6,10,0,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step53878 : Forces 14 118 12 [1,3,0,11,6,10,0,5,0,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step53879 : Forces 14 118 12 [1,3,0,0,6,10,11,5,0,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step53880 : Forces 14 118 12 [1,3,0,0,6,10,0,5,11,0,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step93509 : Forces 14 118 13 [1,3,0,0,6,10,0,5,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93510 : Forces 14 118 13 [1,3,12,0,6,10,0,5,0,11,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step93511 : Forces 14 118 13 [1,3,0,12,6,10,0,5,0,11,8,7,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step93512 : Forces 14 118 13 [1,3,0,0,6,10,12,5,0,11,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93513 : Forces 14 118 13 [1,3,0,0,6,10,0,5,12,11,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step53881 : Forces 14 118 12 [1,3,0,0,6,10,0,5,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step93509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93510⟩, step93511⟩, True.intro⟩, True.intro⟩, step93512⟩, True.intro⟩, step93513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29160 : Forces 14 118 11 [1,3,0,0,6,10,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step53876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53877⟩, step53878⟩, True.intro⟩, True.intro⟩, step53879⟩, True.intro⟩, step53880⟩, step53881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29161 : Forces 14 118 11 [1,3,0,0,6,0,10,5,0,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step29162 : Forces 14 118 11 [1,3,0,0,6,0,0,5,10,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step53882 : Forces 14 118 12 [1,3,0,0,6,0,0,5,0,10,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step53883 : Forces 14 118 12 [1,3,11,0,6,0,0,5,0,10,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step53884 : Forces 14 118 12 [1,3,0,11,6,0,0,5,0,10,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step53885 : Forces 14 118 12 [1,3,0,0,6,11,0,5,0,10,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step93514 : Forces 14 118 13 [1,3,0,0,6,0,11,5,0,10,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step93515 : Forces 14 118 13 [1,3,12,0,6,0,11,5,0,10,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step93516 : Forces 14 118 13 [1,3,0,12,6,0,11,5,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step93517 : Forces 14 118 13 [1,3,0,0,6,12,11,5,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step93518 : Forces 14 118 13 [1,3,0,0,6,0,11,5,12,10,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step53886 : Forces 14 118 12 [1,3,0,0,6,0,11,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step93514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93515⟩, step93516⟩, True.intro⟩, step93517⟩, True.intro⟩, True.intro⟩, step93518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53887 : Forces 14 118 12 [1,3,0,0,6,0,0,5,11,10,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step29163 : Forces 14 118 11 [1,3,0,0,6,0,0,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step53882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53883⟩, step53884⟩, True.intro⟩, step53885⟩, step53886⟩, True.intro⟩, step53887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15545 : Forces 14 118 10 [1,3,0,0,6,0,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step29157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29158⟩, step29159⟩, True.intro⟩, step29160⟩, step29161⟩, True.intro⟩, step29162⟩, step29163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7529 : Forces 14 118 9 [1,3,0,0,6,0,0,5,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step15545
  decide +kernel

theorem step3237 : Forces 14 118 8 [1,3,0,0,0,6,0,5,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db2d282a49cc44f34518828c2),(2,p 0x6db6d529282641cc3cd24418820c2),(2,p 0x6db55325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7530 : Forces 14 118 9 [1,3,7,0,0,6,0,5,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e62278c41852082902),(2,p 0x36db6a94941320e61e68841842082102),(2,p 0x36daa99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7531 : Forces 14 118 9 [1,3,7,8,0,6,0,5,0,0,0,0,2] [] Required := by
  refine priced 10004 [(165,p 0x1b6db6cb4a0a9273111ca40c51862883142),(165,p 0x1b6db5ca4a0890730f18a40c51862883142),(165,p 0x1b6db5ca4a0890730f18a40c51852882942),(1208,p 0x36daea9494111ce61a2948),(275,p 0xdb6aaa4a50447398314a),(110,p 0x36baaa92940739c294a),(275,p 0x36baa992940739c294a)] ?_
  decide +kernel

theorem step7532 : Forces 14 118 9 [1,3,7,0,8,6,0,5,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1b6db5cb4a0992730839468c41852082902),(2,p 0x6d75494a439ce)] ?_
  decide +kernel

theorem step7533 : Forces 14 118 9 [1,3,7,0,0,6,8,5,0,0,0,0,2] [] Required := by
  refine priced 10000 [(129,p 0x1b6db6cd4a05a4e2d262a99041882084102),(1078,p 0xdb6daa525025271e68841842082102),(302,p 0x6db55525281a2108),(215,p 0x6d755525281a2108),(302,p 0x6d755325281a2108)] ?_
  decide +kernel

theorem step7534 : Forces 14 118 9 [1,3,7,0,0,6,0,5,8,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0x1b6db35491aa41528e62678c41862083102),(113,p 0x1b6db2d4916a41324e61e68c41862083102),(341,p 0x1b6d7294914a41320e61a48841842082102),(341,p 0x36d94a5111ce61a2108),(1023,p 0xdae52941ce7162108)] ?_
  decide +kernel

theorem step15546 : Forces 14 118 10 [1,3,7,0,0,6,0,5,0,8,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e62278c41852082902),(2,p 0x1b6cd5a8a94941320e61e68841842082102),(2,p 0x6cd5ac99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15547 : Forces 14 118 10 [1,3,7,9,0,6,0,5,0,8,0,0,2] [] Required := by
  refine priced 58 [(4,p 0xdb66ad46cb4a0a9273111ca40c51852882942),(2,p 0x1b6cd5a8a94941320e61e3148),(2,p 0x1b356b264a50447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15548 : Forces 14 118 10 [1,3,7,0,9,6,0,5,0,8,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xdb66ad45cb4a0992730839468c41852082902),(2,p 0xd96b5894a439ce)] ?_
  decide +kernel

theorem step15549 : Forces 14 118 10 [1,3,7,0,0,6,9,5,0,8,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0x6db356a2a525025272268841842082102),(555,p 0x6db356a2a525025271e68841842082102),(556,p 0x6db2d6a2a525025271e58841842082102),(555,p 0x36b96b51525281e2108)] ?_
  decide +kernel

theorem step15550 : Forces 14 118 10 [1,3,7,0,0,6,0,5,9,8,0,0,2] [] Required := by
  refine priced 9998 [(508,p 0xdb66ad435691ab41728e62268c41862083102),(339,p 0xdb66ad42d6916b41528e62268c41852082902),(85,p 0x36d96b51324e61a48841842082102),(85,p 0xd9ab5911ce61a2108),(85,p 0xd96b5911ce61a2108),(1017,p 0x6b18)] ?_
  decide +kernel

theorem step15551 : Forces 14 118 10 [1,3,7,0,0,6,0,5,0,8,9,0,2] [] Required := by
  refine priced 9999 [(41,p 0xd9ac58d628d9a941728e62268c41862083102),(779,p 0xd9ac58d628b96941324e62268a41842082102),(532,p 0xd9ac58d628b94941120e61e68a41842082102),(164,p 0x1b358b2a4a504483986922106),(533,p 0xd630294a)] ?_
  decide +kernel

theorem step15552 : Forces 14 118 10 [1,3,7,0,0,6,0,5,0,8,0,9,2] [] Required := by
  refine collision 0 3 11 13 11 ?_
  decide +kernel

theorem step7535 : Forces 14 118 9 [1,3,7,0,0,6,0,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step15546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15547⟩, step15548⟩, True.intro⟩, step15549⟩, True.intro⟩, step15550⟩, True.intro⟩, step15551⟩, step15552⟩, True.intro⟩
  decide +kernel

theorem step7536 : Forces 14 118 9 [1,3,7,0,0,6,0,5,0,0,8,0,2] [] Required := by
  refine priced 10003 [(106,p 0x1b358b36d9a941728e62678c41862083102),(320,p 0x1b358b36d96941324e62268c41862083102),(319,p 0x1b358b36b96941324e62268a41842082102),(106,p 0x1b358b36b94941320e61e68841842082102),(958,p 0x6cd62cba64a504473986922106)] ?_
  decide +kernel

theorem step7537 : Forces 14 118 9 [1,3,7,0,0,6,0,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 11 13 10 ?_
  decide +kernel

theorem step3238 : Forces 14 118 8 [1,3,7,0,0,6,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7531⟩, step7532⟩, True.intro⟩, step7533⟩, True.intro⟩, step7534⟩, step7535⟩, step7536⟩, step7537⟩, True.intro⟩
  decide +kernel

theorem step7538 : Forces 14 118 9 [1,3,0,7,0,6,0,5,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e622394834518828c2),(2,p 0x36db6a94941320e61e314824418820c2),(2,p 0xdb6aa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7539 : Forces 14 118 9 [1,3,8,7,0,6,0,5,0,0,0,0,2] [] Required := by
  refine priced 10004 [(165,p 0x1b6db6cb4a0a9273111ca40c51862883142),(165,p 0x1b6db5ca4a0890730f18a40c51862883142),(165,p 0x1b6db5ca4a0890730f18a40c51852882942),(1208,p 0x36daea9494111ce61a2948),(275,p 0xdb6aaa4a50447398314a),(110,p 0x36baaa92940739c294a),(275,p 0x36baa992940739c294a)] ?_
  decide +kernel

theorem step7540 : Forces 14 118 9 [1,3,0,7,8,6,0,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(83,p 0x1b6db6cd4a0b94730939449c844818840c2),(124,p 0x1b6db6cb4a0a92730839441c834618830c2),(578,p 0x1b6db6cb4a0a92730839439c834518828c2),(124,p 0x1b6db5ca4a0992730839439c834518828c2),(1033,p 0x325ad6)] ?_
  decide +kernel

theorem step7541 : Forces 14 118 9 [1,3,0,7,0,6,8,5,0,0,0,0,2] [] Required := by
  refine priced 9996 [(173,p 0x1b6db6cd4a06a4e35262a494844818840c2),(40,p 0x1b6db6cd4a05a4e292626494844818840c2),(200,p 0x1b6db54a4a04a4e25261e314824418820c2),(627,p 0xdb6daa525025271e314824418820c2),(200,p 0xdb6baa525025271e314824418820c2)] ?_
  decide +kernel

theorem step7542 : Forces 14 118 9 [1,3,0,7,0,6,0,5,8,0,0,0,2] [] Required := by
  refine priced 10002 [(333,p 0x1b6db35491aa41728e626414834618830c2),(167,p 0x1b6db35491aa41528e622414834618830c2),(667,p 0x1b6d7294914a41320e61a314824418820c2),(1000,p 0x325ad6)] ?_
  decide +kernel

theorem step7543 : Forces 14 118 9 [1,3,0,7,0,6,0,5,0,8,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x1b6cd5a8d9a941528e622414834618830c2),(833,p 0x1b6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step15553 : Forces 14 118 10 [1,3,0,7,0,6,0,5,0,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15554 : Forces 14 118 10 [1,3,9,7,0,6,0,5,0,0,8,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b6cb4a0a9273111ca40c51852882942),(62,p 0xd9ac59b5ca4a099073111ca40a51852882942),(27,p 0xd9ac59b5ca4a0990730f18a40a51852882942),(418,p 0x1b358b36b94941320e61e3148),(27,p 0x1b358b36b9294131ce61e3148),(10,p 0x1b358b3299294111ce61a3148),(99,p 0x1b358b2e99294111ce61a2948),(275,p 0x6cd62caa64a50447398314a),(89,p 0x1b358b2a992940839c314a),(10,p 0x6cd62ca92948839c294a),(179,p 0x1b358b12948739c294a)] ?_
  decide +kernel

theorem step15555 : Forces 14 118 10 [1,3,0,7,9,6,0,5,0,0,8,0,2] [] Required := by
  refine priced 23 [(1,p 0xd9ac59b6cb4a0a92730939441c83c618830c2),(1,p 0xd9ac59b6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step15556 : Forces 14 118 10 [1,3,0,7,0,6,9,5,0,0,8,0,2] [] Required := by
  refine priced 10000 [(886,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(380,p 0xd9ac59b5ca4a04a4e25261e314824418820c2),(126,p 0x6cd62cdaa525025271e314824418820c2),(127,p 0x6cd62cbaa4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step15557 : Forces 14 118 10 [1,3,0,7,0,6,0,5,9,0,8,0,2] [] Required := by
  refine priced 10003 [(321,p 0xd9ac59b35491aa41728e626414834618830c2),(149,p 0xd9ac59b354916a41524e626414834618830c2),(43,p 0xd9ac5972d4914a41324e61e314824418820c2),(641,p 0xd9ac5972d4914a41320e61a314824418820c2),(43,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step15558 : Forces 14 118 10 [1,3,0,7,0,6,0,5,0,9,8,0,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ac58d628d9a941728e626414834618830c2),(322,p 0xd9ac58d628b94941320e61e31482c418820c2),(323,p 0xd9ac58d628a94941320e61e314824418820c2),(322,p 0xd9ac58d628a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step29164 : Forces 14 118 11 [1,3,0,7,0,6,0,5,0,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step29165 : Forces 14 118 11 [1,3,10,7,0,6,0,5,0,0,8,9,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step29166 : Forces 14 118 11 [1,3,0,7,10,6,0,5,0,0,8,9,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step29167 : Forces 14 118 11 [1,3,0,7,0,6,10,5,0,0,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e25261e394824418820c2)] ?_
  decide +kernel

theorem step29168 : Forces 14 118 11 [1,3,0,7,0,6,0,5,10,0,8,9,2] [] Required := by
  refine priced 10001 [(414,p 0x1b35491aa41728e626414834618830c2),(69,p 0x1b35491aa41524e622414834618830c2),(69,p 0x192d4914a41320e61a31482c418820c2),(620,p 0x17294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step29169 : Forces 14 118 11 [1,3,0,7,0,6,0,5,0,10,8,9,2] [] Required := by
  refine priced 9997 [(61,p 0xd9a941728e622414834618830c2),(307,p 0xd9a941524e622414834618830c2),(61,p 0xd9a941524e62241482c418820c2),(859,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step15559 : Forces 14 118 10 [1,3,0,7,0,6,0,5,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step29164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29165⟩, True.intro⟩, step29166⟩, True.intro⟩, step29167⟩, True.intro⟩, step29168⟩, step29169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7544 : Forces 14 118 9 [1,3,0,7,0,6,0,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step15553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15554⟩, True.intro⟩, step15555⟩, True.intro⟩, step15556⟩, True.intro⟩, step15557⟩, step15558⟩, True.intro⟩, step15559⟩, True.intro⟩
  decide +kernel

theorem step15560 : Forces 14 118 10 [1,3,0,7,0,6,0,5,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step15561 : Forces 14 118 10 [1,3,9,7,0,6,0,5,0,0,0,8,2] [] Required := by
  refine priced 10001 [(1429,p 0xdaea92941120e61a3148),(1428,p 0xcaaa92940f1ce61a2948),(1429,p 0x175494a439ce)] ?_
  decide +kernel

theorem step15562 : Forces 14 118 10 [1,3,0,7,9,6,0,5,0,0,0,8,2] [] Required := by
  refine priced 9997 [(139,p 0x6db6cd4a0a94730939441c834618830c2),(694,p 0x6db6cb4a0a92730839441c834618830c2),(278,p 0x6d525291e39cc)] ?_
  decide +kernel

theorem step15563 : Forces 14 118 10 [1,3,0,7,0,6,9,5,0,0,0,8,2] [] Required := by
  refine priced 10002 [(521,p 0x6db5ca4a0524e252622394824418820c2),(312,p 0x6db54a4a04a4e252622394824418820c2),(105,p 0x6db54a4a04a4e25261e314824418820c2),(312,p 0x36daa525025271e314824418820c2),(104,p 0x36caa525025271e314824418820c2),(313,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step15564 : Forces 14 118 10 [1,3,0,7,0,6,0,5,9,0,0,8,2] [] Required := by
  refine priced 9997 [(379,p 0x6db35491aa41728e626414834618830c2),(113,p 0x6db35491aa41524e622414834618830c2),(38,p 0x6db2d4914a41324e61a314824418820c2),(644,p 0x6d7294914a41320e61a314824418820c2),(871,p 0x5ad6)] ?_
  decide +kernel

theorem step15565 : Forces 14 118 10 [1,3,0,7,0,6,0,5,0,9,0,8,2] [] Required := by
  refine priced 10003 [(159,p 0x6cd5a8d9a941728e626414834618830c2),(238,p 0x6cd5a8d9a941524e622414834618830c2),(793,p 0x6cd5a8a94941320e61e314824418820c2),(80,p 0x6cb5a8a94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step53888 : Forces 14 118 12 [1,3,0,7,0,6,0,5,0,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step53889 : Forces 14 118 12 [1,3,11,7,0,6,0,5,0,0,9,8,2] [] Required := by
  refine priced 10000 [(741,p 0x6d529282641cc3c62902946),(370,p 0x36a94941320e61e3148),(741,p 0x32a9294111ce61a3148),(370,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step53890 : Forces 14 118 12 [1,3,0,7,11,6,0,5,0,0,9,8,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step53891 : Forces 14 118 12 [1,3,0,7,0,6,11,5,0,0,9,8,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step93519 : Forces 14 118 13 [1,3,0,7,0,6,0,5,11,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93520 : Forces 14 118 13 [1,3,12,7,0,6,0,5,11,0,9,8,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step93521 : Forces 14 118 13 [1,3,0,7,12,6,0,5,11,0,9,8,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step93522 : Forces 14 118 13 [1,3,0,7,0,6,12,5,11,0,9,8,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93523 : Forces 14 118 13 [1,3,0,7,0,6,0,5,11,12,9,8,2] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step53892 : Forces 14 118 12 [1,3,0,7,0,6,0,5,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step93519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93520⟩, True.intro⟩, step93521⟩, True.intro⟩, step93522⟩, True.intro⟩, True.intro⟩, step93523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53893 : Forces 14 118 12 [1,3,0,7,0,6,0,5,0,11,9,8,2] [] Required := by
  refine priced 10001 [(74,p 0xd9a941728e626414834618830c2),(257,p 0xd9a941524e622414834618830c2),(73,p 0xd9a941524e622414834518828c2),(37,p 0xb96941324e61e314824418820c2),(846,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step29170 : Forces 14 118 11 [1,3,0,7,0,6,0,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step53888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53889⟩, True.intro⟩, step53890⟩, True.intro⟩, step53891⟩, True.intro⟩, step53892⟩, step53893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15566 : Forces 14 118 10 [1,3,0,7,0,6,0,5,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step29170
  decide +kernel

theorem step7545 : Forces 14 118 9 [1,3,0,7,0,6,0,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step15560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15561⟩, True.intro⟩, step15562⟩, True.intro⟩, step15563⟩, True.intro⟩, step15564⟩, step15565⟩, step15566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3239 : Forces 14 118 8 [1,3,0,7,0,6,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7539⟩, True.intro⟩, step7540⟩, True.intro⟩, step7541⟩, True.intro⟩, step7542⟩, step7543⟩, step7544⟩, step7545⟩, True.intro⟩
  decide +kernel

end Pure14L118
