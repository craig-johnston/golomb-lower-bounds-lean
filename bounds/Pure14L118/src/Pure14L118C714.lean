import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36688 : Forces 14 118 11 [1,4,0,0,7,0,0,9,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step69577 : Forces 14 118 12 [1,4,10,0,7,0,0,9,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step69578 : Forces 14 118 12 [1,4,10,11,7,0,0,9,0,3,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a99062873103186),(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step115931 : Forces 14 118 13 [1,4,10,0,7,11,0,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115932 : Forces 14 118 13 [1,4,10,12,7,11,0,9,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151621 : Forces 14 118 14 [1,4,10,0,7,11,12,9,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151622 : Forces 14 118 14 [1,4,10,13,7,11,12,9,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step151623 : Forces 14 118 14 [1,4,10,0,7,11,12,9,13,3,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab48d5a078c41862083102),(454,p 0x1b356a1ab48b5a068a41852082902)] ?_
  decide +kernel

theorem step151624 : Forces 14 118 14 [1,4,10,0,7,11,12,9,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step115933 : Forces 14 118 13 [1,4,10,0,7,11,12,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151623⟩, True.intro⟩, step151624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115934 : Forces 14 118 13 [1,4,10,0,7,11,0,9,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115935 : Forces 14 118 13 [1,4,10,0,7,11,0,9,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step69579 : Forces 14 118 12 [1,4,10,0,7,11,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115932⟩, True.intro⟩, True.intro⟩, step115933⟩, True.intro⟩, step115934⟩, True.intro⟩, step115935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115936 : Forces 14 118 13 [1,4,10,0,7,0,11,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step115937 : Forces 14 118 13 [1,4,10,12,7,0,11,9,0,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step151625 : Forces 14 118 14 [1,4,10,0,7,12,11,9,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151626 : Forces 14 118 14 [1,4,10,13,7,12,11,9,0,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step151627 : Forces 14 118 14 [1,4,10,0,7,12,11,9,13,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a078c41852082902),(1,p 0x1b356a1ab48b5a068a41852082902)] ?_
  decide +kernel

theorem step151628 : Forces 14 118 14 [1,4,10,0,7,12,11,9,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step115938 : Forces 14 118 13 [1,4,10,0,7,12,11,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151627⟩, True.intro⟩, step151628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115939 : Forces 14 118 13 [1,4,10,0,7,0,11,9,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115940 : Forces 14 118 13 [1,4,10,0,7,0,11,9,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step69580 : Forces 14 118 12 [1,4,10,0,7,0,11,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115937⟩, True.intro⟩, step115938⟩, True.intro⟩, True.intro⟩, step115939⟩, True.intro⟩, step115940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69581 : Forces 14 118 12 [1,4,10,0,7,0,0,9,11,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69582 : Forces 14 118 12 [1,4,10,0,7,0,0,9,0,3,11,6,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36689 : Forces 14 118 11 [1,4,10,0,7,0,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69578⟩, True.intro⟩, step69579⟩, step69580⟩, True.intro⟩, step69581⟩, True.intro⟩, step69582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36690 : Forces 14 118 11 [1,4,0,10,7,0,0,9,0,3,0,6,2] [] Required := by
  refine priced 10002 [(426,p 0x6cd5a8d9694154c8314398834518828c2),(425,p 0x6cd5a8d96941544831439882c518828c2),(213,p 0x6cd5a8b94941144731431882c518828c2)] ?_
  decide +kernel

theorem step69583 : Forces 14 118 12 [1,4,0,0,7,10,0,9,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step115941 : Forces 14 118 13 [1,4,11,0,7,10,0,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115942 : Forces 14 118 13 [1,4,11,12,7,10,0,9,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151629 : Forces 14 118 14 [1,4,11,0,7,10,12,9,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151630 : Forces 14 118 14 [1,4,11,13,7,10,12,9,0,3,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step151631 : Forces 14 118 14 [1,4,11,0,7,10,12,9,13,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step151632 : Forces 14 118 14 [1,4,11,0,7,10,12,9,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step115943 : Forces 14 118 13 [1,4,11,0,7,10,12,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151631⟩, True.intro⟩, step151632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115944 : Forces 14 118 13 [1,4,11,0,7,10,0,9,12,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115945 : Forces 14 118 13 [1,4,11,0,7,10,0,9,0,3,12,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69584 : Forces 14 118 12 [1,4,11,0,7,10,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115942⟩, True.intro⟩, True.intro⟩, step115943⟩, True.intro⟩, step115944⟩, True.intro⟩, step115945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69585 : Forces 14 118 12 [1,4,0,11,7,10,0,9,0,3,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad46cb4a0a90730839439c834518828c2)] ?_
  decide +kernel

theorem step115946 : Forces 14 118 13 [1,4,0,0,7,10,11,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step115947 : Forces 14 118 13 [1,4,12,0,7,10,11,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step115948 : Forces 14 118 13 [1,4,0,12,7,10,11,9,0,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step115949 : Forces 14 118 13 [1,4,0,0,7,10,11,9,12,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step115950 : Forces 14 118 13 [1,4,0,0,7,10,11,9,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step69586 : Forces 14 118 12 [1,4,0,0,7,10,11,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115947⟩, step115948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115949⟩, True.intro⟩, step115950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69587 : Forces 14 118 12 [1,4,0,0,7,10,0,9,11,3,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x366ad435691ab41528e610728f34518828c2),(2,p 0x366ad4356916b41524e610728f34518828c2),(1,p 0x366ad4356916b41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step69588 : Forces 14 118 12 [1,4,0,0,7,10,0,9,0,3,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step36691 : Forces 14 118 11 [1,4,0,0,7,10,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69584⟩, step69585⟩, True.intro⟩, True.intro⟩, step69586⟩, True.intro⟩, step69587⟩, True.intro⟩, step69588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69589 : Forces 14 118 12 [1,4,0,0,7,0,10,9,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step115951 : Forces 14 118 13 [1,4,11,0,7,0,10,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step115952 : Forces 14 118 13 [1,4,11,12,7,0,10,9,0,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step115953 : Forces 14 118 13 [1,4,11,0,7,12,10,9,0,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step115954 : Forces 14 118 13 [1,4,11,0,7,0,10,9,12,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115955 : Forces 14 118 13 [1,4,11,0,7,0,10,9,0,3,12,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69590 : Forces 14 118 12 [1,4,11,0,7,0,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115952⟩, True.intro⟩, step115953⟩, True.intro⟩, True.intro⟩, step115954⟩, True.intro⟩, step115955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69591 : Forces 14 118 12 [1,4,0,11,7,0,10,9,0,3,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x366ad46cb4a0524e448314398834518828c2),(541,p 0x366ad46cb4a0524e44831439882c518828c2),(270,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step115956 : Forces 14 118 13 [1,4,0,0,7,11,10,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step151633 : Forces 14 118 14 [1,4,12,0,7,11,10,9,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151634 : Forces 14 118 14 [1,4,12,13,7,11,10,9,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step151635 : Forces 14 118 14 [1,4,12,0,7,11,10,9,13,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step151636 : Forces 14 118 14 [1,4,12,0,7,11,10,9,0,3,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step115957 : Forces 14 118 13 [1,4,12,0,7,11,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151635⟩, True.intro⟩, step151636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115958 : Forces 14 118 13 [1,4,0,12,7,11,10,9,0,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step115959 : Forces 14 118 13 [1,4,0,0,7,11,10,9,12,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step115960 : Forces 14 118 13 [1,4,0,0,7,11,10,9,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step69592 : Forces 14 118 12 [1,4,0,0,7,11,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115957⟩, step115958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115959⟩, True.intro⟩, step115960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69593 : Forces 14 118 12 [1,4,0,0,7,0,10,9,11,3,0,6,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab40b59ca94628f34518828c2),(465,p 0x1b356a1ab48b5a0990628f34518828c2),(232,p 0x1b356a1ab48b5a0990628f2c518828c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step69594 : Forces 14 118 12 [1,4,0,0,7,0,10,9,0,3,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step36692 : Forces 14 118 11 [1,4,0,0,7,0,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69590⟩, step69591⟩, True.intro⟩, step69592⟩, True.intro⟩, True.intro⟩, step69593⟩, True.intro⟩, step69594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36693 : Forces 14 118 11 [1,4,0,0,7,0,0,9,10,3,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x6cd5a86ad235682ea94628f34518828c2),(682,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step36694 : Forces 14 118 11 [1,4,0,0,7,0,0,9,0,3,10,6,2] [] Required := by
  refine priced 9998 [(206,p 0x1b35282a990629134518828c2),(103,p 0x1b31282a890628f2c518828c2),(619,p 0x17292826890628d2c418820c2),(103,p 0x1529282288c628d24418820c2),(515,p 0x1529282288c628b24318818c2)] ?_
  decide +kernel

theorem step19422 : Forces 14 118 10 [1,4,0,0,7,0,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36689⟩, step36690⟩, True.intro⟩, step36691⟩, step36692⟩, True.intro⟩, step36693⟩, True.intro⟩, step36694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19423 : Forces 14 118 10 [1,4,0,0,7,0,0,0,9,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a4baa990628f34518828c2),(1,p 0xd9ab50d5a4baa990628d2c518828c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step19424 : Forces 14 118 10 [1,4,0,0,7,0,0,0,0,3,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x36baa890628f2c518828c2),(834,p 0x2a8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19425 : Forces 14 118 10 [1,4,0,0,0,7,0,0,0,3,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step36695 : Forces 14 118 11 [1,4,9,0,0,7,0,0,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step36696 : Forces 14 118 11 [1,4,9,10,0,7,0,0,0,3,0,6,2] [] Required := by
  refine priced 9998 [(391,p 0x6cd5a8daea9473111ca40c51862883142),(107,p 0x1b356a36aa641cc3c62902946),(748,p 0xd9ab51555320e61e3148),(106,p 0xd9ab5155511ce61e3148),(143,p 0xaa239ce)] ?_
  decide +kernel

theorem step69595 : Forces 14 118 12 [1,4,9,0,10,7,0,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step69596 : Forces 14 118 12 [1,4,9,11,10,7,0,0,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step115961 : Forces 14 118 13 [1,4,9,0,10,7,11,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step115962 : Forces 14 118 13 [1,4,9,12,10,7,11,0,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step177979 : Forces 14 118 16 [1,4,9,0,10,7,11,12,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177980 : Forces 14 118 16 [1,4,9,15,10,7,11,12,0,3,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step177981 : Forces 14 118 16 [1,4,9,0,10,7,11,12,15,3,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step177982 : Forces 14 118 16 [1,4,9,0,10,7,11,12,0,3,15,6,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step169034 : Forces 14 118 15 [1,4,9,0,10,7,11,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step177979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177981⟩, True.intro⟩, step177982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151637 : Forces 14 118 14 [1,4,9,0,10,7,11,12,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169034
  decide +kernel

theorem step115963 : Forces 14 118 13 [1,4,9,0,10,7,11,12,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151637
  decide +kernel

theorem step115964 : Forces 14 118 13 [1,4,9,0,10,7,11,0,12,3,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step115965 : Forces 14 118 13 [1,4,9,0,10,7,11,0,0,3,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step69597 : Forces 14 118 12 [1,4,9,0,10,7,11,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115963⟩, step115964⟩, True.intro⟩, step115965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115966 : Forces 14 118 13 [1,4,9,0,10,7,0,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115967 : Forces 14 118 13 [1,4,9,12,10,7,0,11,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step177983 : Forces 14 118 16 [1,4,9,0,10,7,12,11,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177984 : Forces 14 118 16 [1,4,9,15,10,7,12,11,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step177985 : Forces 14 118 16 [1,4,9,0,10,7,12,11,15,3,0,6,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step177986 : Forces 14 118 16 [1,4,9,0,10,7,12,11,0,3,15,6,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step169035 : Forces 14 118 15 [1,4,9,0,10,7,12,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step177983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177985⟩, True.intro⟩, step177986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151638 : Forces 14 118 14 [1,4,9,0,10,7,12,11,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169035
  decide +kernel

theorem step115968 : Forces 14 118 13 [1,4,9,0,10,7,12,11,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151638
  decide +kernel

theorem step115969 : Forces 14 118 13 [1,4,9,0,10,7,0,11,12,3,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab48d5a0a94730939478c41862083102),(454,p 0x1b356a1ab48b5a0a90730839468a41852082902),(909,p 0x39ce)] ?_
  decide +kernel

theorem step115970 : Forces 14 118 13 [1,4,9,0,10,7,0,11,0,3,12,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(833,p 0xa94941120e6122106)] ?_
  decide +kernel

theorem step69598 : Forces 14 118 12 [1,4,9,0,10,7,0,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115967⟩, True.intro⟩, True.intro⟩, step115968⟩, True.intro⟩, step115969⟩, True.intro⟩, step115970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69599 : Forces 14 118 12 [1,4,9,0,10,7,0,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69600 : Forces 14 118 12 [1,4,9,0,10,7,0,0,0,3,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step36697 : Forces 14 118 11 [1,4,9,0,10,7,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69596⟩, True.intro⟩, True.intro⟩, step69597⟩, step69598⟩, step69599⟩, True.intro⟩, step69600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69601 : Forces 14 118 12 [1,4,9,0,0,7,10,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step69602 : Forces 14 118 12 [1,4,9,11,0,7,10,0,0,3,0,6,2] [] Required := by
  refine priced 9997 [(208,p 0x366ad46d729071483111ca40c51862883142),(417,p 0xd9ab51754941c420c3c62902946),(417,p 0x6cd5a8aaa4a0e21061e3148),(416,p 0x6cd5a8aaa420e21061e3148),(625,p 0x548420294a)] ?_
  decide +kernel

theorem step115971 : Forces 14 118 13 [1,4,9,0,11,7,10,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step115972 : Forces 14 118 13 [1,4,9,12,11,7,10,0,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step177987 : Forces 14 118 16 [1,4,9,0,11,7,10,12,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177988 : Forces 14 118 16 [1,4,9,15,11,7,10,12,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step177989 : Forces 14 118 16 [1,4,9,0,11,7,10,12,15,3,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step177990 : Forces 14 118 16 [1,4,9,0,11,7,10,12,0,3,15,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step169036 : Forces 14 118 15 [1,4,9,0,11,7,10,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step177987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177989⟩, True.intro⟩, step177990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151639 : Forces 14 118 14 [1,4,9,0,11,7,10,12,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169036
  decide +kernel

theorem step115973 : Forces 14 118 13 [1,4,9,0,11,7,10,12,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151639
  decide +kernel

theorem step115974 : Forces 14 118 13 [1,4,9,0,11,7,10,0,12,3,0,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xc96b5084202108),(6667,p 0x84202108)] ?_
  decide +kernel

theorem step115975 : Forces 14 118 13 [1,4,9,0,11,7,10,0,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step69603 : Forces 14 118 12 [1,4,9,0,11,7,10,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115973⟩, step115974⟩, True.intro⟩, step115975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115976 : Forces 14 118 13 [1,4,9,0,0,7,10,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step115977 : Forces 14 118 13 [1,4,9,12,0,7,10,11,0,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step177991 : Forces 14 118 16 [1,4,9,0,12,7,10,11,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177992 : Forces 14 118 16 [1,4,9,15,12,7,10,11,0,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step177993 : Forces 14 118 16 [1,4,9,0,12,7,10,11,15,3,0,6,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step177994 : Forces 14 118 16 [1,4,9,0,12,7,10,11,0,3,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step169037 : Forces 14 118 15 [1,4,9,0,12,7,10,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step177991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177993⟩, True.intro⟩, step177994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151640 : Forces 14 118 14 [1,4,9,0,12,7,10,11,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169037
  decide +kernel

theorem step115978 : Forces 14 118 13 [1,4,9,0,12,7,10,11,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151640
  decide +kernel

theorem step115979 : Forces 14 118 13 [1,4,9,0,0,7,10,11,12,3,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d682278c41852082902),(370,p 0x366ad42d691e58841842082102),(370,p 0x294a)] ?_
  decide +kernel

theorem step115980 : Forces 14 118 13 [1,4,9,0,0,7,10,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step69604 : Forces 14 118 12 [1,4,9,0,0,7,10,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115977⟩, step115978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115979⟩, True.intro⟩, step115980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69605 : Forces 14 118 12 [1,4,9,0,0,7,10,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69606 : Forces 14 118 12 [1,4,9,0,0,7,10,0,0,3,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step36698 : Forces 14 118 11 [1,4,9,0,0,7,10,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69602⟩, step69603⟩, True.intro⟩, True.intro⟩, step69604⟩, step69605⟩, True.intro⟩, step69606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69607 : Forces 14 118 12 [1,4,9,0,0,7,0,10,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69608 : Forces 14 118 12 [1,4,9,11,0,7,0,10,0,3,0,6,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0a9473111ca40c51862883142),(476,p 0x6cd5a8a94941320e61e3148),(477,p 0x6cc5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step115981 : Forces 14 118 13 [1,4,9,0,11,7,0,10,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115982 : Forces 14 118 13 [1,4,9,12,11,7,0,10,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step177995 : Forces 14 118 16 [1,4,9,0,11,7,12,10,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177996 : Forces 14 118 16 [1,4,9,15,11,7,12,10,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step177997 : Forces 14 118 16 [1,4,9,0,11,7,12,10,15,3,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step177998 : Forces 14 118 16 [1,4,9,0,11,7,12,10,0,3,15,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step169038 : Forces 14 118 15 [1,4,9,0,11,7,12,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step177995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177997⟩, True.intro⟩, step177998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151641 : Forces 14 118 14 [1,4,9,0,11,7,12,10,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169038
  decide +kernel

theorem step115983 : Forces 14 118 13 [1,4,9,0,11,7,12,10,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151641
  decide +kernel

theorem step115984 : Forces 14 118 13 [1,4,9,0,11,7,0,10,12,3,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab48d5a0a94730939478c41862083102),(454,p 0x1b356a1ab48b5a0a90730839468a41852082902),(909,p 0x39ce)] ?_
  decide +kernel

theorem step115985 : Forces 14 118 13 [1,4,9,0,11,7,0,10,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step69609 : Forces 14 118 12 [1,4,9,0,11,7,0,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115982⟩, True.intro⟩, True.intro⟩, step115983⟩, True.intro⟩, step115984⟩, True.intro⟩, step115985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115986 : Forces 14 118 13 [1,4,9,0,0,7,11,10,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step115987 : Forces 14 118 13 [1,4,9,12,0,7,11,10,0,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step177999 : Forces 14 118 16 [1,4,9,0,12,7,11,10,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178000 : Forces 14 118 16 [1,4,9,15,12,7,11,10,0,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step178001 : Forces 14 118 16 [1,4,9,0,12,7,11,10,15,3,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step178002 : Forces 14 118 16 [1,4,9,0,12,7,11,10,0,3,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step169039 : Forces 14 118 15 [1,4,9,0,12,7,11,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step177999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178001⟩, True.intro⟩, step178002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151642 : Forces 14 118 14 [1,4,9,0,12,7,11,10,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169039
  decide +kernel

theorem step115988 : Forces 14 118 13 [1,4,9,0,12,7,11,10,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151642
  decide +kernel

theorem step115989 : Forces 14 118 13 [1,4,9,0,0,7,11,10,12,3,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d682278c41852082902),(370,p 0x366ad42d691e58841842082102),(370,p 0x294a)] ?_
  decide +kernel

theorem step115990 : Forces 14 118 13 [1,4,9,0,0,7,11,10,0,3,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step69610 : Forces 14 118 12 [1,4,9,0,0,7,11,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115987⟩, step115988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115989⟩, True.intro⟩, step115990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69611 : Forces 14 118 12 [1,4,9,0,0,7,0,10,11,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69612 : Forces 14 118 12 [1,4,9,0,0,7,0,10,0,3,11,6,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step36699 : Forces 14 118 11 [1,4,9,0,0,7,0,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69608⟩, step69609⟩, True.intro⟩, step69610⟩, True.intro⟩, step69611⟩, True.intro⟩, step69612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36700 : Forces 14 118 11 [1,4,9,0,0,7,0,0,10,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step36701 : Forces 14 118 11 [1,4,9,0,0,7,0,0,0,3,10,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step19426 : Forces 14 118 10 [1,4,9,0,0,7,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36696⟩, step36697⟩, True.intro⟩, step36698⟩, step36699⟩, step36700⟩, True.intro⟩, step36701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19427 : Forces 14 118 10 [1,4,0,9,0,7,0,0,0,3,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d528e622394834518828c2),(1,p 0xd9ab51555120e61e314824418820c2)] ?_
  decide +kernel

theorem step36702 : Forces 14 118 11 [1,4,0,0,9,7,0,0,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step69613 : Forces 14 118 12 [1,4,10,0,9,7,0,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step69614 : Forces 14 118 12 [1,4,10,11,9,7,0,0,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step115991 : Forces 14 118 13 [1,4,10,0,9,7,11,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step115992 : Forces 14 118 13 [1,4,10,12,9,7,11,0,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step151643 : Forces 14 118 14 [1,4,10,0,9,7,11,12,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151644 : Forces 14 118 14 [1,4,10,13,9,7,11,12,0,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step151645 : Forces 14 118 14 [1,4,10,0,9,7,11,12,13,3,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step151646 : Forces 14 118 14 [1,4,10,0,9,7,11,12,0,3,13,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step115993 : Forces 14 118 13 [1,4,10,0,9,7,11,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151645⟩, True.intro⟩, step151646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115994 : Forces 14 118 13 [1,4,10,0,9,7,11,0,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115995 : Forces 14 118 13 [1,4,10,0,9,7,11,0,0,3,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step69615 : Forces 14 118 12 [1,4,10,0,9,7,11,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115993⟩, step115994⟩, True.intro⟩, step115995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115996 : Forces 14 118 13 [1,4,10,0,9,7,0,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115997 : Forces 14 118 13 [1,4,10,12,9,7,0,11,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151647 : Forces 14 118 14 [1,4,10,0,9,7,12,11,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151648 : Forces 14 118 14 [1,4,10,13,9,7,12,11,0,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step151649 : Forces 14 118 14 [1,4,10,0,9,7,12,11,13,3,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step151650 : Forces 14 118 14 [1,4,10,0,9,7,12,11,0,3,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step115998 : Forces 14 118 13 [1,4,10,0,9,7,12,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151649⟩, True.intro⟩, step151650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115999 : Forces 14 118 13 [1,4,10,0,9,7,0,11,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116000 : Forces 14 118 13 [1,4,10,0,9,7,0,11,0,3,12,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step69616 : Forces 14 118 12 [1,4,10,0,9,7,0,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115997⟩, True.intro⟩, True.intro⟩, step115998⟩, True.intro⟩, step115999⟩, True.intro⟩, step116000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69617 : Forces 14 118 12 [1,4,10,0,9,7,0,0,11,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69618 : Forces 14 118 12 [1,4,10,0,9,7,0,0,0,3,11,6,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36703 : Forces 14 118 11 [1,4,10,0,9,7,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69614⟩, True.intro⟩, True.intro⟩, step69615⟩, step69616⟩, step69617⟩, True.intro⟩, step69618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36704 : Forces 14 118 11 [1,4,0,10,9,7,0,0,0,3,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8daea92730839439c834518828c2),(370,p 0x6cd5a8baa890730839439c82c418820c2)] ?_
  decide +kernel

theorem step69619 : Forces 14 118 12 [1,4,0,0,9,7,10,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step69620 : Forces 14 118 12 [1,4,11,0,9,7,10,0,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step69621 : Forces 14 118 12 [1,4,0,11,9,7,10,0,0,3,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x1b356a36b948389418420a34518828c2),(370,p 0x1b356a2ea908388418420a2c418820c2)] ?_
  decide +kernel

theorem step116001 : Forces 14 118 13 [1,4,0,0,9,7,10,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116002 : Forces 14 118 13 [1,4,12,0,9,7,10,11,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step116003 : Forces 14 118 13 [1,4,0,12,9,7,10,11,0,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step116004 : Forces 14 118 13 [1,4,0,0,9,7,10,11,12,3,0,6,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step116005 : Forces 14 118 13 [1,4,0,0,9,7,10,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step69622 : Forces 14 118 12 [1,4,0,0,9,7,10,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116002⟩, step116003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116004⟩, True.intro⟩, step116005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69623 : Forces 14 118 12 [1,4,0,0,9,7,10,0,11,3,0,6,2] [] Required := by
  refine priced 9999 [(602,p 0x366ad435692e520e290610828f34518828c2),(241,p 0x366ad435692e520e250610828f34518828c2),(121,p 0x1b356a16b495210710830b24318818c2),(361,p 0x172d6a1084091c318818c2)] ?_
  decide +kernel

theorem step69624 : Forces 14 118 12 [1,4,0,0,9,7,10,0,0,3,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step36705 : Forces 14 118 11 [1,4,0,0,9,7,10,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69620⟩, step69621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69622⟩, step69623⟩, True.intro⟩, step69624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69625 : Forces 14 118 12 [1,4,0,0,9,7,0,10,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step69626 : Forces 14 118 12 [1,4,11,0,9,7,0,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step69627 : Forces 14 118 12 [1,4,0,11,9,7,0,10,0,3,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cc4a0a94730839441c834618830c2),(555,p 0x1b356a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step116006 : Forces 14 118 13 [1,4,0,0,9,7,11,10,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116007 : Forces 14 118 13 [1,4,12,0,9,7,11,10,0,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step116008 : Forces 14 118 13 [1,4,0,12,9,7,11,10,0,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step116009 : Forces 14 118 13 [1,4,0,0,9,7,11,10,12,3,0,6,2] [] Required := by
  refine priced 9999 [(233,p 0x6cd5a86ad2356816b38f34518828c2),(465,p 0x366ad4356916b40f34518828c2),(232,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step116010 : Forces 14 118 13 [1,4,0,0,9,7,11,10,0,3,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step69628 : Forces 14 118 12 [1,4,0,0,9,7,11,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116007⟩, step116008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116009⟩, True.intro⟩, step116010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69629 : Forces 14 118 12 [1,4,0,0,9,7,0,10,11,3,0,6,2] [] Required := by
  refine priced 10003 [(337,p 0x366ad435691ab41728e614728f34618830c2),(450,p 0x366ad4356916b41524e610728f34518828c2),(112,p 0x366ad4356916b41520e60e728d24418820c2)] ?_
  decide +kernel

theorem step69630 : Forces 14 118 12 [1,4,0,0,9,7,0,10,0,3,11,6,2] [] Required := by
  refine priced 80 [(4,p 0xd96941524e610728f34518828c2),(1,p 0xd96941520e610728d34518828c2),(2,p 0xb94941120e610728d2c418820c2),(4,p 0xa94941120e60e728b24318818c2)] ?_
  decide +kernel

theorem step36706 : Forces 14 118 11 [1,4,0,0,9,7,0,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69626⟩, step69627⟩, True.intro⟩, True.intro⟩, step69628⟩, True.intro⟩, step69629⟩, True.intro⟩, step69630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36707 : Forces 14 118 11 [1,4,0,0,9,7,0,0,10,3,0,6,2] [] Required := by
  refine priced 10000 [(182,p 0x6cd5a86ad26d528e612728f34618830c2),(363,p 0x6cd5a86ad25d528e610728f34518828c2),(182,p 0x6cd5a86ad25d524e610728f34518828c2),(182,p 0x6cd5a86ad255520e60e728d2c418820c2),(364,p 0x172d6a2278e73091c318818c2)] ?_
  decide +kernel

theorem step36708 : Forces 14 118 11 [1,4,0,0,9,7,0,0,0,3,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step19428 : Forces 14 118 10 [1,4,0,0,9,7,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36703⟩, step36704⟩, True.intro⟩, True.intro⟩, step36705⟩, step36706⟩, step36707⟩, True.intro⟩, step36708⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
