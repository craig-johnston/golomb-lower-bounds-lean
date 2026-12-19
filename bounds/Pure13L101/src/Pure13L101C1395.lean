import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8286 : Forces 13 101 7 [1,0,0,0,5,0,0,3,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d320c51e5962882),(1,p 0x19316a324a504d11cc51a4922082),(1,p 0x19316a264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step39662 : Forces 13 101 9 [1,6,0,0,5,0,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step82666 : Forces 13 101 10 [1,6,8,0,5,0,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step82667 : Forces 13 101 10 [1,6,8,9,5,0,0,3,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step82668 : Forces 13 101 10 [1,6,8,0,5,9,0,3,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step143451 : Forces 13 101 11 [1,6,8,0,5,0,9,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step143452 : Forces 13 101 11 [1,6,8,10,5,0,9,3,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step143453 : Forces 13 101 11 [1,6,8,0,5,10,9,3,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step143454 : Forces 13 101 11 [1,6,8,0,5,0,9,3,10,4,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step143455 : Forces 13 101 11 [1,6,8,0,5,0,9,3,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82669 : Forces 13 101 10 [1,6,8,0,5,0,9,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143452⟩, True.intro⟩, step143453⟩, True.intro⟩, True.intro⟩, step143454⟩, True.intro⟩, step143455⟩, True.intro⟩
  decide +kernel

theorem step82670 : Forces 13 101 10 [1,6,8,0,5,0,0,3,9,4,0,2] [] Required := by
  refine priced 10000 [(882,p 0x3262d4316918b4154c831468c41852082902),(294,p 0xc98b5113c63142908),(295,p 0xc98b5113463142908),(294,p 0xc5ac89a318a)] ?_
  decide +kernel

theorem step82671 : Forces 13 101 10 [1,6,8,0,5,0,0,3,0,4,9,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step39663 : Forces 13 101 9 [1,6,8,0,5,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82667⟩, True.intro⟩, step82668⟩, step82669⟩, True.intro⟩, step82670⟩, True.intro⟩, step82671⟩, True.intro⟩
  decide +kernel

theorem step39664 : Forces 13 101 9 [1,6,0,8,5,0,0,3,0,4,0,2] [] Required := by
  refine priced 61 [(2,p 0x64c5a8c9894154c8314418834618830c2),(1,p 0x64c5a8c989415448314418834518828c2),(2,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x64c5a8c96941544831439882c518828c2),(1,p 0x316b22318c)] ?_
  decide +kernel

theorem step82672 : Forces 13 101 10 [1,6,0,0,5,8,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step143456 : Forces 13 101 11 [1,6,9,0,5,8,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143457 : Forces 13 101 11 [1,6,9,10,5,8,0,3,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step143458 : Forces 13 101 11 [1,6,9,0,5,8,10,3,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step143459 : Forces 13 101 11 [1,6,9,0,5,8,0,3,10,4,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step143460 : Forces 13 101 11 [1,6,9,0,5,8,0,3,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step82673 : Forces 13 101 10 [1,6,9,0,5,8,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143457⟩, True.intro⟩, True.intro⟩, step143458⟩, True.intro⟩, step143459⟩, True.intro⟩, step143460⟩, True.intro⟩
  decide +kernel

theorem step82674 : Forces 13 101 10 [1,6,0,9,5,8,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82675 : Forces 13 101 10 [1,6,0,0,5,8,9,3,0,4,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step82676 : Forces 13 101 10 [1,6,0,0,5,8,0,3,9,4,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step82677 : Forces 13 101 10 [1,6,0,0,5,8,0,3,0,4,9,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step39665 : Forces 13 101 9 [1,6,0,0,5,8,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82673⟩, step82674⟩, True.intro⟩, True.intro⟩, step82675⟩, True.intro⟩, step82676⟩, True.intro⟩, step82677⟩, True.intro⟩
  decide +kernel

theorem step82678 : Forces 13 101 10 [1,6,0,0,5,0,8,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step143461 : Forces 13 101 11 [1,6,9,0,5,0,8,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step143462 : Forces 13 101 11 [1,6,9,10,5,0,8,3,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step143463 : Forces 13 101 11 [1,6,9,0,5,10,8,3,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step143464 : Forces 13 101 11 [1,6,9,0,5,0,8,3,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step143465 : Forces 13 101 11 [1,6,9,0,5,0,8,3,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step82679 : Forces 13 101 10 [1,6,9,0,5,0,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143462⟩, True.intro⟩, step143463⟩, True.intro⟩, True.intro⟩, step143464⟩, True.intro⟩, step143465⟩, True.intro⟩
  decide +kernel

theorem step82680 : Forces 13 101 10 [1,6,0,9,5,0,8,3,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0xc98b50631818c6)] ?_
  decide +kernel

theorem step82681 : Forces 13 101 10 [1,6,0,0,5,9,8,3,0,4,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step82682 : Forces 13 101 10 [1,6,0,0,5,0,8,3,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step82683 : Forces 13 101 10 [1,6,0,0,5,0,8,3,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39666 : Forces 13 101 9 [1,6,0,0,5,0,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82679⟩, step82680⟩, True.intro⟩, step82681⟩, True.intro⟩, True.intro⟩, step82682⟩, True.intro⟩, step82683⟩, True.intro⟩
  decide +kernel

theorem step39667 : Forces 13 101 9 [1,6,0,0,5,0,0,3,8,4,0,2] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d231682e990628f2c518828c2),(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0x64c5a862d231682a88e628d2c418820c2),(1,p 0x64c5a862d231682688e628d2c418820c2)] ?_
  decide +kernel

theorem step82684 : Forces 13 101 10 [1,6,0,0,5,0,0,3,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step82685 : Forces 13 101 10 [1,6,9,0,5,0,0,3,0,4,8,2] [] Required := by
  refine priced 9998 [(833,p 0xc98941544831468c41852082902),(1667,p 0x1294913463142108)] ?_
  decide +kernel

theorem step82686 : Forces 13 101 10 [1,6,0,9,5,0,0,3,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step82687 : Forces 13 101 10 [1,6,0,0,5,9,0,3,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step82688 : Forces 13 101 10 [1,6,0,0,5,0,9,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step82689 : Forces 13 101 10 [1,6,0,0,5,0,0,3,9,4,8,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39668 : Forces 13 101 9 [1,6,0,0,5,0,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step82684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82685⟩, step82686⟩, True.intro⟩, step82687⟩, step82688⟩, True.intro⟩, step82689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17875 : Forces 13 101 8 [1,6,0,0,5,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39663⟩, step39664⟩, True.intro⟩, step39665⟩, step39666⟩, True.intro⟩, step39667⟩, True.intro⟩, step39668⟩, True.intro⟩
  decide +kernel

theorem step8287 : Forces 13 101 7 [1,6,0,0,5,0,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step17875
  decide +kernel

theorem step17876 : Forces 13 101 8 [1,0,6,0,5,0,0,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82690 : Forces 13 101 10 [1,7,6,0,5,0,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step82691 : Forces 13 101 10 [1,7,6,9,5,0,0,3,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step82692 : Forces 13 101 10 [1,7,6,0,5,9,0,3,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step143466 : Forces 13 101 11 [1,7,6,0,5,0,9,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step143467 : Forces 13 101 11 [1,7,6,10,5,0,9,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step143468 : Forces 13 101 11 [1,7,6,0,5,10,9,3,0,4,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94940949c68a41842082102),(6,p 0xc98b5152928162106),(1,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step143469 : Forces 13 101 11 [1,7,6,0,5,0,9,3,10,4,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step143470 : Forces 13 101 11 [1,7,6,0,5,0,9,3,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82693 : Forces 13 101 10 [1,7,6,0,5,0,9,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143467⟩, True.intro⟩, step143468⟩, True.intro⟩, True.intro⟩, step143469⟩, True.intro⟩, step143470⟩, True.intro⟩
  decide +kernel

theorem step82694 : Forces 13 101 10 [1,7,6,0,5,0,0,3,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step82695 : Forces 13 101 10 [1,7,6,0,5,0,0,3,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step39669 : Forces 13 101 9 [1,7,6,0,5,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82691⟩, True.intro⟩, step82692⟩, step82693⟩, True.intro⟩, step82694⟩, True.intro⟩, step82695⟩, True.intro⟩
  decide +kernel

theorem step17877 : Forces 13 101 8 [1,7,6,0,5,0,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step39669
  decide +kernel

theorem step17878 : Forces 13 101 8 [1,0,6,7,5,0,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step39670 : Forces 13 101 9 [1,0,6,0,5,7,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step143471 : Forces 13 101 11 [1,8,6,0,5,7,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143472 : Forces 13 101 11 [1,8,6,10,5,7,0,3,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step143473 : Forces 13 101 11 [1,8,6,0,5,7,10,3,0,4,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94940949c68a41842082102),(6,p 0xc98b5152928162106),(1,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step143474 : Forces 13 101 11 [1,8,6,0,5,7,0,3,10,4,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step143475 : Forces 13 101 11 [1,8,6,0,5,7,0,3,0,4,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step82696 : Forces 13 101 10 [1,8,6,0,5,7,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143472⟩, True.intro⟩, True.intro⟩, step143473⟩, True.intro⟩, step143474⟩, True.intro⟩, step143475⟩, True.intro⟩
  decide +kernel

theorem step39671 : Forces 13 101 9 [1,8,6,0,5,7,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step82696
  decide +kernel

theorem step39672 : Forces 13 101 9 [1,0,6,8,5,7,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39673 : Forces 13 101 9 [1,0,6,0,5,7,8,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39674 : Forces 13 101 9 [1,0,6,0,5,7,0,3,8,4,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step39675 : Forces 13 101 9 [1,0,6,0,5,7,0,3,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step17879 : Forces 13 101 8 [1,0,6,0,5,7,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39671⟩, True.intro⟩, step39672⟩, True.intro⟩, True.intro⟩, step39673⟩, True.intro⟩, step39674⟩, True.intro⟩, step39675⟩, True.intro⟩
  decide +kernel

theorem step39676 : Forces 13 101 9 [1,0,6,0,5,0,7,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step221352 : Forces 13 101 12 [1,8,6,0,5,0,7,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step221353 : Forces 13 101 12 [1,8,6,11,5,0,7,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0x3262d464c4a0524e4c83143188),(953,p 0x19316a2a5250252722398a),(1190,p 0xc5ac318c)] ?_
  decide +kernel

theorem step221354 : Forces 13 101 12 [1,8,6,0,5,11,7,3,0,4,0,2] [] Required := by
  refine priced 16 [(3,p 0x64c5a8a94940949c58841842082102),(1,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step221355 : Forces 13 101 12 [1,8,6,0,5,0,7,3,11,4,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step221356 : Forces 13 101 12 [1,8,6,0,5,0,7,3,0,4,11,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step143476 : Forces 13 101 11 [1,8,6,0,5,0,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221353⟩, True.intro⟩, step221354⟩, True.intro⟩, True.intro⟩, step221355⟩, True.intro⟩, step221356⟩, True.intro⟩
  decide +kernel

theorem step82697 : Forces 13 101 10 [1,8,6,0,5,0,7,3,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step143476
  decide +kernel

theorem step39677 : Forces 13 101 9 [1,8,6,0,5,0,7,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step82697
  decide +kernel

theorem step39678 : Forces 13 101 9 [1,0,6,8,5,0,7,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step39679 : Forces 13 101 9 [1,0,6,0,5,8,7,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39680 : Forces 13 101 9 [1,0,6,0,5,0,7,3,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step39681 : Forces 13 101 9 [1,0,6,0,5,0,7,3,0,4,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17880 : Forces 13 101 8 [1,0,6,0,5,0,7,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39677⟩, True.intro⟩, step39678⟩, True.intro⟩, step39679⟩, True.intro⟩, True.intro⟩, step39680⟩, True.intro⟩, step39681⟩, True.intro⟩
  decide +kernel

theorem step17881 : Forces 13 101 8 [1,0,6,0,5,0,0,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f1483162882),(1,p 0x3262d431692688e628d1083122082),(1,p 0x64c5a889e318a14840e1882)] ?_
  decide +kernel

theorem step39682 : Forces 13 101 9 [1,0,6,0,5,0,0,3,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step39683 : Forces 13 101 9 [1,8,6,0,5,0,0,3,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39684 : Forces 13 101 9 [1,0,6,8,5,0,0,3,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step39685 : Forces 13 101 9 [1,0,6,0,5,8,0,3,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step39686 : Forces 13 101 9 [1,0,6,0,5,0,8,3,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step39687 : Forces 13 101 9 [1,0,6,0,5,0,0,3,8,4,7,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17882 : Forces 13 101 8 [1,0,6,0,5,0,0,3,0,4,7,2] [] Required := by
  refine splitGap ?_ step39682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39683⟩, True.intro⟩, step39684⟩, True.intro⟩, step39685⟩, step39686⟩, True.intro⟩, step39687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8288 : Forces 13 101 7 [1,0,6,0,5,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17877⟩, True.intro⟩, step17878⟩, True.intro⟩, step17879⟩, step17880⟩, True.intro⟩, step17881⟩, True.intro⟩, step17882⟩, True.intro⟩
  decide +kernel

theorem step8289 : Forces 13 101 7 [1,0,0,6,5,0,0,3,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51931282a89062883106962882)] ?_
  decide +kernel

theorem step17883 : Forces 13 101 8 [1,0,0,0,5,6,0,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step82698 : Forces 13 101 10 [1,7,0,0,5,6,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step143477 : Forces 13 101 11 [1,7,9,0,5,6,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143478 : Forces 13 101 11 [1,7,9,10,5,6,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143479 : Forces 13 101 11 [1,7,9,0,5,6,10,3,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143480 : Forces 13 101 11 [1,7,9,0,5,6,0,3,10,4,0,2] [] Required := by
  refine collision 0 3 7 10 17 ?_
  decide +kernel

theorem step143481 : Forces 13 101 11 [1,7,9,0,5,6,0,3,0,4,10,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step82699 : Forces 13 101 10 [1,7,9,0,5,6,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143478⟩, True.intro⟩, True.intro⟩, step143479⟩, True.intro⟩, step143480⟩, True.intro⟩, step143481⟩, True.intro⟩
  decide +kernel

theorem step82700 : Forces 13 101 10 [1,7,0,9,5,6,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82701 : Forces 13 101 10 [1,7,0,0,5,6,9,3,0,4,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step82702 : Forces 13 101 10 [1,7,0,0,5,6,0,3,9,4,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step82703 : Forces 13 101 10 [1,7,0,0,5,6,0,3,0,4,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step39688 : Forces 13 101 9 [1,7,0,0,5,6,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82699⟩, step82700⟩, True.intro⟩, True.intro⟩, step82701⟩, True.intro⟩, step82702⟩, True.intro⟩, step82703⟩, True.intro⟩
  decide +kernel

theorem step17884 : Forces 13 101 8 [1,7,0,0,5,6,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step39688
  decide +kernel

theorem step39689 : Forces 13 101 9 [1,0,7,0,5,6,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step143482 : Forces 13 101 11 [1,8,7,0,5,6,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143483 : Forces 13 101 11 [1,8,7,10,5,6,0,3,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step143484 : Forces 13 101 11 [1,8,7,0,5,6,10,3,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143485 : Forces 13 101 11 [1,8,7,0,5,6,0,3,10,4,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step143486 : Forces 13 101 11 [1,8,7,0,5,6,0,3,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step82704 : Forces 13 101 10 [1,8,7,0,5,6,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143483⟩, True.intro⟩, True.intro⟩, step143484⟩, True.intro⟩, step143485⟩, True.intro⟩, step143486⟩, True.intro⟩
  decide +kernel

theorem step39690 : Forces 13 101 9 [1,8,7,0,5,6,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step82704
  decide +kernel

theorem step39691 : Forces 13 101 9 [1,0,7,8,5,6,0,3,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39692 : Forces 13 101 9 [1,0,7,0,5,6,8,3,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step39693 : Forces 13 101 9 [1,0,7,0,5,6,0,3,8,4,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step82705 : Forces 13 101 10 [1,0,7,0,5,6,0,3,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step82706 : Forces 13 101 10 [1,9,7,0,5,6,0,3,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step82707 : Forces 13 101 10 [1,0,7,9,5,6,0,3,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step82708 : Forces 13 101 10 [1,0,7,0,5,6,9,3,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step82709 : Forces 13 101 10 [1,0,7,0,5,6,0,3,9,4,8,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39694 : Forces 13 101 9 [1,0,7,0,5,6,0,3,0,4,8,2] [] Required := by
  refine splitGap ?_ step82705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82706⟩, True.intro⟩, step82707⟩, True.intro⟩, True.intro⟩, step82708⟩, True.intro⟩, step82709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17885 : Forces 13 101 8 [1,0,7,0,5,6,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39690⟩, True.intro⟩, step39691⟩, True.intro⟩, True.intro⟩, step39692⟩, True.intro⟩, step39693⟩, True.intro⟩, step39694⟩, True.intro⟩
  decide +kernel

theorem step17886 : Forces 13 101 8 [1,0,0,7,5,6,0,3,0,4,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17887 : Forces 13 101 8 [1,0,0,0,5,6,7,3,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a04a4e25261e5962882),(834,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step17888 : Forces 13 101 8 [1,0,0,0,5,6,0,3,7,4,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step17889 : Forces 13 101 8 [1,0,0,0,5,6,0,3,0,4,7,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step8290 : Forces 13 101 7 [1,0,0,0,5,6,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17884⟩, step17885⟩, step17886⟩, True.intro⟩, True.intro⟩, step17887⟩, True.intro⟩, step17888⟩, True.intro⟩, step17889⟩, True.intro⟩
  decide +kernel

theorem step17890 : Forces 13 101 8 [1,0,0,0,5,0,6,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step143487 : Forces 13 101 11 [1,7,0,0,5,0,6,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step221357 : Forces 13 101 12 [1,7,10,0,5,0,6,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step221358 : Forces 13 101 12 [1,7,10,11,5,0,6,3,0,4,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step221359 : Forces 13 101 12 [1,7,10,0,5,11,6,3,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step221360 : Forces 13 101 12 [1,7,10,0,5,0,6,3,11,4,0,2] [] Required := by
  refine collision 0 3 7 10 18 ?_
  decide +kernel

theorem step221361 : Forces 13 101 12 [1,7,10,0,5,0,6,3,0,4,11,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143488 : Forces 13 101 11 [1,7,10,0,5,0,6,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221358⟩, True.intro⟩, step221359⟩, True.intro⟩, True.intro⟩, step221360⟩, True.intro⟩, step221361⟩, True.intro⟩
  decide +kernel

theorem step143489 : Forces 13 101 11 [1,7,0,10,5,0,6,3,0,4,0,2] [] Required := by
  refine priced 119 [(1,p 0x3262d464c4a0624e549314418844718838c2),(4,p 0x3262d464c4a05a4e4c8314418834518828c2),(7,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step143490 : Forces 13 101 11 [1,7,0,0,5,10,6,3,0,4,0,2] [] Required := by
  refine priced 9993 [(265,p 0x3262d464c4a0624e312614929344818840c2),(177,p 0x3262d464c4a0624e292612929134518828c2),(1151,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step143491 : Forces 13 101 11 [1,7,0,0,5,0,6,3,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step221362 : Forces 13 101 12 [1,7,0,0,5,0,6,3,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step385035 : Forces 13 101 14 [1,7,11,0,5,0,6,3,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step385036 : Forces 13 101 14 [1,7,11,13,5,0,6,3,0,4,10,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step385037 : Forces 13 101 14 [1,7,11,0,5,13,6,3,0,4,10,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step385038 : Forces 13 101 14 [1,7,11,0,5,0,6,3,13,4,10,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314615 : Forces 13 101 13 [1,7,11,0,5,0,6,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step385035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385036⟩, True.intro⟩, step385037⟩, True.intro⟩, True.intro⟩, step385038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221363 : Forces 13 101 12 [1,7,11,0,5,0,6,3,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step314615
  decide +kernel

theorem step221364 : Forces 13 101 12 [1,7,0,11,5,0,6,3,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step221365 : Forces 13 101 12 [1,7,0,0,5,11,6,3,0,4,10,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step221366 : Forces 13 101 12 [1,7,0,0,5,0,6,3,11,4,10,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143492 : Forces 13 101 11 [1,7,0,0,5,0,6,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step221362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221363⟩, step221364⟩, True.intro⟩, step221365⟩, True.intro⟩, True.intro⟩, step221366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82710 : Forces 13 101 10 [1,7,0,0,5,0,6,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143488⟩, step143489⟩, True.intro⟩, step143490⟩, True.intro⟩, True.intro⟩, step143491⟩, True.intro⟩, step143492⟩, True.intro⟩
  decide +kernel

theorem step39695 : Forces 13 101 9 [1,7,0,0,5,0,6,3,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step82710
  decide +kernel

theorem step17891 : Forces 13 101 8 [1,7,0,0,5,0,6,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step39695
  decide +kernel

theorem step39696 : Forces 13 101 9 [1,0,7,0,5,0,6,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step39697 : Forces 13 101 9 [1,8,7,0,5,0,6,3,0,4,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step39698 : Forces 13 101 9 [1,0,7,8,5,0,6,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step39699 : Forces 13 101 9 [1,0,7,0,5,8,6,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39700 : Forces 13 101 9 [1,0,7,0,5,0,6,3,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step39701 : Forces 13 101 9 [1,0,7,0,5,0,6,3,0,4,8,2] [] Required := by
  refine priced 9998 [(481,p 0xc98940c49c99062911c83162882),(288,p 0xc98940c49c990628f1883162882),(577,p 0x318c10840e1882),(769,p 0x18c60a1082)] ?_
  decide +kernel

theorem step17892 : Forces 13 101 8 [1,0,7,0,5,0,6,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39697⟩, True.intro⟩, step39698⟩, True.intro⟩, step39699⟩, True.intro⟩, True.intro⟩, step39700⟩, True.intro⟩, step39701⟩, True.intro⟩
  decide +kernel

theorem step17893 : Forces 13 101 8 [1,0,0,7,5,0,6,3,0,4,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17894 : Forces 13 101 8 [1,0,0,0,5,7,6,3,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a04a4e25261e5962882),(834,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step17895 : Forces 13 101 8 [1,0,0,0,5,0,6,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step17896 : Forces 13 101 8 [1,0,0,0,5,0,6,3,0,4,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8291 : Forces 13 101 7 [1,0,0,0,5,0,6,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17891⟩, step17892⟩, step17893⟩, True.intro⟩, step17894⟩, True.intro⟩, True.intro⟩, step17895⟩, True.intro⟩, step17896⟩, True.intro⟩
  decide +kernel

theorem step8292 : Forces 13 101 7 [1,0,0,0,5,0,0,3,6,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d320c51e5962882),(1,p 0x64c5a862d24d11cc51a4922082),(1,p 0x3262d444f18c51638e1882)] ?_
  decide +kernel

theorem step17897 : Forces 13 101 8 [1,0,0,0,5,0,0,3,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step17898 : Forces 13 101 8 [1,7,0,0,5,0,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step82711 : Forces 13 101 10 [1,0,7,0,5,0,0,3,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82712 : Forces 13 101 10 [1,9,7,0,5,0,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step82713 : Forces 13 101 10 [1,0,7,9,5,0,0,3,0,4,6,2] [] Required := by
  refine priced 10000 [(1071,p 0xc989413448314318818c3162882),(358,p 0x4a5244d18c50e1882),(714,p 0x318c)] ?_
  decide +kernel

theorem step221367 : Forces 13 101 12 [1,0,7,0,5,9,0,3,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step221368 : Forces 13 101 12 [1,11,7,0,5,9,0,3,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step221369 : Forces 13 101 12 [1,0,7,11,5,9,0,3,0,4,6,2] [] Required := by
  refine priced 10004 [(323,p 0x64c4a0a92730839441c820e31a3082),(645,p 0x3262504c939841ca1ce4162882)] ?_
  decide +kernel

theorem step221370 : Forces 13 101 12 [1,0,7,0,5,9,11,3,0,4,6,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step221371 : Forces 13 101 12 [1,0,7,0,5,9,0,3,11,4,6,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step143493 : Forces 13 101 11 [1,0,7,0,5,9,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step221367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221368⟩, True.intro⟩, step221369⟩, True.intro⟩, True.intro⟩, step221370⟩, True.intro⟩, step221371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82714 : Forces 13 101 10 [1,0,7,0,5,9,0,3,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step143493
  decide +kernel

theorem step82715 : Forces 13 101 10 [1,0,7,0,5,0,9,3,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step82716 : Forces 13 101 10 [1,0,7,0,5,0,0,3,9,4,6,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step39702 : Forces 13 101 9 [1,0,7,0,5,0,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step82711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82712⟩, True.intro⟩, step82713⟩, True.intro⟩, step82714⟩, step82715⟩, True.intro⟩, step82716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17899 : Forces 13 101 8 [1,0,7,0,5,0,0,3,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step39702
  decide +kernel

theorem step17900 : Forces 13 101 8 [1,0,0,7,5,0,0,3,0,4,6,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step17901 : Forces 13 101 8 [1,0,0,0,5,7,0,3,0,4,6,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step17902 : Forces 13 101 8 [1,0,0,0,5,0,7,3,0,4,6,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step17903 : Forces 13 101 8 [1,0,0,0,5,0,0,3,7,4,6,2] [] Required := by
  refine collision 7 9 9 11 10 ?_
  decide +kernel

theorem step8293 : Forces 13 101 7 [1,0,0,0,5,0,0,3,0,4,6,2] [] Required := by
  refine splitGap ?_ step17897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17898⟩, step17899⟩, step17900⟩, True.intro⟩, step17901⟩, step17902⟩, True.intro⟩, step17903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3175 : Forces 13 101 6 [1,0,0,0,5,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step8286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8287⟩, step8288⟩, step8289⟩, True.intro⟩, step8290⟩, step8291⟩, True.intro⟩, step8292⟩, True.intro⟩, step8293⟩, True.intro⟩
  decide +kernel

end Pure13L101
