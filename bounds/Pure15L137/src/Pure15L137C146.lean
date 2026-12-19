import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5434 : Forces 15 137 11 [1,3,0,0,9,0,6,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c990628f34518828c2),(2,p 0x3a73165d754941c88e628d24418820c2),(2,p 0x73185554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12388 : Forces 15 137 12 [1,3,10,0,9,0,6,0,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e4c831478c41852082902),(2,p 0x1d398b2ebaa4a0e44731468841842082102),(2,p 0x398c2aaa6420e3c63142108)] ?_
  decide +kernel

theorem step12389 : Forces 15 137 12 [1,3,10,11,9,0,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c99062873103186),(2,p 0x1d398b2ebaa4a0e4473143188),(2,p 0x1cc61555321071e318a)] ?_
  decide +kernel

theorem step22590 : Forces 15 137 13 [1,3,10,0,9,11,6,0,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d657290712830841478c41852082902),(2,p 0x74e62cbaea92838841868841842082102),(2,p 0x73185554c841c2108)] ?_
  decide +kernel

theorem step22591 : Forces 15 137 13 [1,3,10,12,9,11,6,0,0,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step22592 : Forces 15 137 13 [1,3,10,0,9,11,6,12,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63185494a42108)] ?_
  decide +kernel

theorem step22593 : Forces 15 137 13 [1,3,10,0,9,11,6,0,12,0,8,0,5,2] [] Required := by
  refine priced 9997 [(408,p 0x74e62ce9ca4972d0714830941488e41872083902),(204,p 0x3a731664b524992838841858841842082102),(408,p 0x3a73165cb524992838841858841842082102),(1225,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step22594 : Forces 15 137 13 [1,3,10,0,9,11,6,0,0,12,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step22595 : Forces 15 137 13 [1,3,10,0,9,11,6,0,0,0,8,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step12390 : Forces 15 137 12 [1,3,10,0,9,11,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22592⟩, step22593⟩, step22594⟩, True.intro⟩, step22595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12391 : Forces 15 137 12 [1,3,10,0,9,0,6,11,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(465,p 0xe9cc59d5cb4a0524e4c831478a41852082902),(233,p 0xe9cc59b5cb4a0524e4c831468a41852082902),(232,p 0xe9cc5995ca4a0524e4c831468a41852082902),(233,p 0xe9cc5975494a04a4e44731458841842082102),(930,p 0x63185494a4318c)] ?_
  decide +kernel

theorem step22596 : Forces 15 137 13 [1,3,10,0,9,0,6,0,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step22597 : Forces 15 137 13 [1,3,10,12,9,0,6,0,11,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39366 : Forces 15 137 16 [1,3,10,0,9,12,6,0,11,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39367 : Forces 15 137 16 [1,3,10,15,9,12,6,0,11,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step39368 : Forces 15 137 16 [1,3,10,0,9,12,6,15,11,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step41132 : Forces 15 137 17 [1,3,10,0,9,12,6,0,11,15,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41133 : Forces 15 137 17 [1,3,10,16,9,12,6,0,11,15,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step41134 : Forces 15 137 17 [1,3,10,0,9,12,6,16,11,15,8,0,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step41135 : Forces 15 137 17 [1,3,10,0,9,12,6,0,11,15,8,16,5,2] [] Required := by
  refine collision 9 11 11 14 23 ?_
  decide +kernel

theorem step39369 : Forces 15 137 16 [1,3,10,0,9,12,6,0,11,15,8,0,5,2] [] Required := by
  refine splitGap ?_ step41132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39370 : Forces 15 137 16 [1,3,10,0,9,12,6,0,11,0,8,15,5,2] [] Required := by
  refine priced 5 [(1,p 0x5cb524992838841858841842082102),(1,p 0x5294)] ?_
  decide +kernel

theorem step36608 : Forces 15 137 15 [1,3,10,0,9,12,6,0,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39368⟩, True.intro⟩, step39369⟩, True.intro⟩, step39370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31413 : Forces 15 137 14 [1,3,10,0,9,12,6,0,11,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36608
  decide +kernel

theorem step22598 : Forces 15 137 13 [1,3,10,0,9,12,6,0,11,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31413
  decide +kernel

theorem step22599 : Forces 15 137 13 [1,3,10,0,9,0,6,12,11,0,8,0,5,2] [] Required := by
  refine priced 10002 [(714,p 0x74e62cd96a48b520528e4c831468a41852082902),(715,p 0x1d398b2e5a9244731458841842082102),(714,p 0xa528318c)] ?_
  decide +kernel

theorem step22600 : Forces 15 137 13 [1,3,10,0,9,0,6,0,11,12,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22601 : Forces 15 137 13 [1,3,10,0,9,0,6,0,11,0,8,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step12392 : Forces 15 137 12 [1,3,10,0,9,0,6,0,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22597⟩, True.intro⟩, step22598⟩, True.intro⟩, step22599⟩, True.intro⟩, step22600⟩, True.intro⟩, step22601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12393 : Forces 15 137 12 [1,3,10,0,9,0,6,0,0,11,8,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xe9cc58e628cae520e4c831478a41852082902),(527,p 0xe9cc58e628baa4a0e44831468a41852082902),(1052,p 0x4c8420318c),(527,p 0x94a4318c)] ?_
  decide +kernel

theorem step12394 : Forces 15 137 12 [1,3,10,0,9,0,6,0,0,0,8,11,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x32ba64a0e44731458a41852082902),(1579,p 0x2aaa6420e3c63142108)] ?_
  decide +kernel

theorem step5435 : Forces 15 137 11 [1,3,10,0,9,0,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step12388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12389⟩, True.intro⟩, step12390⟩, True.intro⟩, step12391⟩, step12392⟩, step12393⟩, True.intro⟩, step12394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5436 : Forces 15 137 11 [1,3,0,10,9,0,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x1d398b3acae520e4c8314398834518828c2),(1,p 0x1d398b32ba64a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step12395 : Forces 15 137 12 [1,3,0,0,9,10,6,0,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e250610828f34518828c2),(2,p 0xe9cc5975d5250710830d24418820c2),(2,p 0xe630aaa99083891c318818c2)] ?_
  decide +kernel

theorem step22602 : Forces 15 137 13 [1,3,11,0,9,10,6,0,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d657290712830841478c41852082902),(2,p 0x74e62cbaea92838841868841842082102),(2,p 0x73185554c841c2108)] ?_
  decide +kernel

theorem step22603 : Forces 15 137 13 [1,3,11,12,9,10,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ceb2b948389418420a),(2,p 0x3a73165d754941c420c),(2,p 0x398c2aaa6420e)] ?_
  decide +kernel

theorem step22604 : Forces 15 137 13 [1,3,11,0,9,10,6,12,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63185494a42108)] ?_
  decide +kernel

theorem step31414 : Forces 15 137 14 [1,3,11,0,9,10,6,0,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31415 : Forces 15 137 14 [1,3,11,13,9,10,6,0,12,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step31416 : Forces 15 137 14 [1,3,11,0,9,10,6,13,12,0,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step31417 : Forces 15 137 14 [1,3,11,0,9,10,6,0,12,13,8,0,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step31418 : Forces 15 137 14 [1,3,11,0,9,10,6,0,12,0,8,13,5,2] [] Required := by
  refine priced 9998 [(526,p 0xe9ca497290712830941478c41862083102),(1053,p 0xb94a4932507162106)] ?_
  decide +kernel

theorem step22605 : Forces 15 137 13 [1,3,11,0,9,10,6,0,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31416⟩, True.intro⟩, step31417⟩, True.intro⟩, step31418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22606 : Forces 15 137 13 [1,3,11,0,9,10,6,0,0,12,8,0,5,2] [] Required := by
  refine priced 9998 [(526,p 0x74e62c73147572d0714830941488e41872083902),(527,p 0xe98c59544841c2108),(526,p 0x1ac61344841c2108),(526,p 0x318c264210)] ?_
  decide +kernel

theorem step22607 : Forces 15 137 13 [1,3,11,0,9,10,6,0,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12396 : Forces 15 137 12 [1,3,11,0,9,10,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22604⟩, step22605⟩, step22606⟩, True.intro⟩, step22607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12397 : Forces 15 137 12 [1,3,0,11,9,10,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62cebab96838a4184a0a34618830c2),(91,p 0x74e62ceb2b9683894184a0a34618830c2),(91,p 0x74e62ceb2b948389418420a34518828c2),(363,p 0x74e62ceaeb928389418420a2c518828c2),(91,p 0x3a73165d754941c420c24418820c2),(273,p 0x3a73165d74c941c420c24418820c2),(91,p 0x3a73165d74c941c420c24318818c2)] ?_
  decide +kernel

theorem step12398 : Forces 15 137 12 [1,3,0,0,9,10,6,11,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(172,p 0xe9cc59d5cb4a05a4e252612928f34518828c2),(173,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(172,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(345,p 0x74e62ceae5a50292712930f2c518828c2),(345,p 0x3a73165d5252812938b24318818c2),(172,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step22608 : Forces 15 137 13 [1,3,0,0,9,10,6,0,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step22609 : Forces 15 137 13 [1,3,12,0,9,10,6,0,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step22610 : Forces 15 137 13 [1,3,0,12,9,10,6,0,11,0,8,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x74e62ce9ca4972d0712830941442083c618830c2),(312,p 0x3a731674d524b9483894184a0a34518828c2),(469,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step22611 : Forces 15 137 13 [1,3,0,0,9,10,6,12,11,0,8,0,5,2] [] Required := by
  refine priced 10000 [(789,p 0x1d398b3a5a922d4814a38f2c518828c2),(264,p 0xe9cc5972d4914a40d24418820c2),(263,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step22612 : Forces 15 137 13 [1,3,0,0,9,10,6,0,11,12,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x74e62c731439892e5a0e290612828f34618830c2),(277,p 0x74e62c731439892e520e250610828f2c518828c2)] ?_
  decide +kernel

theorem step22613 : Forces 15 137 13 [1,3,0,0,9,10,6,0,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12399 : Forces 15 137 12 [1,3,0,0,9,10,6,0,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22609⟩, step22610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22611⟩, True.intro⟩, step22612⟩, True.intro⟩, step22613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12400 : Forces 15 137 12 [1,3,0,0,9,10,6,0,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step12401 : Forces 15 137 12 [1,3,0,0,9,10,6,0,0,0,8,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5437 : Forces 15 137 11 [1,3,0,0,9,10,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step12395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12396⟩, step12397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12398⟩, step12399⟩, step12400⟩, True.intro⟩, step12401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5438 : Forces 15 137 11 [1,3,0,0,9,0,6,10,0,0,8,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x1d398b3ab96940a49c992628f2c518828c2),(1,p 0x1d398b3ab96940a49c990628d2c518828c2),(1,p 0x1d398b36b94940a49c990628d2c518828c2),(1,p 0x1d398b2ea92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step12402 : Forces 15 137 12 [1,3,0,0,9,0,6,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22614 : Forces 15 137 13 [1,3,11,0,9,0,6,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step22615 : Forces 15 137 13 [1,3,11,12,9,0,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step31419 : Forces 15 137 14 [1,3,11,0,9,12,6,0,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31420 : Forces 15 137 14 [1,3,11,13,9,12,6,0,10,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step41136 : Forces 15 137 17 [1,3,11,0,9,12,6,13,10,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41137 : Forces 15 137 17 [1,3,11,16,9,12,6,13,10,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step42235 : Forces 15 137 18 [1,3,11,0,9,12,6,13,10,16,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42236 : Forces 15 137 18 [1,3,11,17,9,12,6,13,10,16,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step42237 : Forces 15 137 18 [1,3,11,0,9,12,6,13,10,16,8,17,5,2] [] Required := by
  refine collision 9 11 11 14 24 ?_
  decide +kernel

theorem step41138 : Forces 15 137 17 [1,3,11,0,9,12,6,13,10,16,8,0,5,2] [] Required := by
  refine splitGap ?_ step42235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41139 : Forces 15 137 17 [1,3,11,0,9,12,6,13,10,0,8,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step39371 : Forces 15 137 16 [1,3,11,0,9,12,6,13,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step41136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41138⟩, True.intro⟩, step41139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36609 : Forces 15 137 15 [1,3,11,0,9,12,6,13,10,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39371
  decide +kernel

theorem step31421 : Forces 15 137 14 [1,3,11,0,9,12,6,13,10,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36609
  decide +kernel

theorem step31422 : Forces 15 137 14 [1,3,11,0,9,12,6,0,10,13,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step31423 : Forces 15 137 14 [1,3,11,0,9,12,6,0,10,0,8,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step22616 : Forces 15 137 13 [1,3,11,0,9,12,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31421⟩, True.intro⟩, step31422⟩, True.intro⟩, step31423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31424 : Forces 15 137 14 [1,3,11,0,9,0,6,12,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step31425 : Forces 15 137 14 [1,3,11,13,9,0,6,12,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step31426 : Forces 15 137 14 [1,3,11,0,9,13,6,12,10,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step31427 : Forces 15 137 14 [1,3,11,0,9,0,6,12,10,13,8,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step31428 : Forces 15 137 14 [1,3,11,0,9,0,6,12,10,0,8,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step22617 : Forces 15 137 13 [1,3,11,0,9,0,6,12,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31425⟩, True.intro⟩, step31426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31427⟩, True.intro⟩, step31428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22618 : Forces 15 137 13 [1,3,11,0,9,0,6,0,10,12,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22619 : Forces 15 137 13 [1,3,11,0,9,0,6,0,10,0,8,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step12403 : Forces 15 137 12 [1,3,11,0,9,0,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22615⟩, True.intro⟩, step22616⟩, True.intro⟩, step22617⟩, True.intro⟩, step22618⟩, True.intro⟩, step22619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12404 : Forces 15 137 12 [1,3,0,11,9,0,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 147 [(10,p 0xe9cc59d31492e520e4c831439882c518828c2),(4,p 0xe9cc5992d492a4a0e4c831439882c518828c2),(1,p 0xe9cc5992d49264a0e44731439882c518828c2),(2,p 0xe9cc5972d49264a0e447314398824418820c2)] ?_
  decide +kernel

theorem step22620 : Forces 15 137 13 [1,3,0,0,9,11,6,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step31429 : Forces 15 137 14 [1,3,12,0,9,11,6,0,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31430 : Forces 15 137 14 [1,3,12,13,9,11,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step36610 : Forces 15 137 15 [1,3,12,0,9,11,6,13,10,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36611 : Forces 15 137 15 [1,3,12,14,9,11,6,13,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step36612 : Forces 15 137 15 [1,3,12,0,9,11,6,13,10,14,8,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0x1d398b1cc50e62478c41862083102),(323,p 0xe9cc58c62858841842082102)] ?_
  decide +kernel

theorem step36613 : Forces 15 137 15 [1,3,12,0,9,11,6,13,10,0,8,14,5,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step31431 : Forces 15 137 14 [1,3,12,0,9,11,6,13,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step36610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36612⟩, True.intro⟩, step36613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31432 : Forces 15 137 14 [1,3,12,0,9,11,6,0,10,13,8,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step31433 : Forces 15 137 14 [1,3,12,0,9,11,6,0,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step22621 : Forces 15 137 13 [1,3,12,0,9,11,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31431⟩, True.intro⟩, step31432⟩, True.intro⟩, step31433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22622 : Forces 15 137 13 [1,3,0,12,9,11,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x74e62ce9ca4972d0712830941442083c618830c2),(312,p 0x3a731674d524b9483894184a0a34518828c2),(469,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step22623 : Forces 15 137 13 [1,3,0,0,9,11,6,12,10,0,8,0,5,2] [] Required := by
  refine priced 10000 [(789,p 0x1d398b3a5a922d4814a38f2c518828c2),(264,p 0xe9cc5972d4914a40d24418820c2),(263,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step22624 : Forces 15 137 13 [1,3,0,0,9,11,6,0,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step22625 : Forces 15 137 13 [1,3,0,0,9,11,6,0,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step12405 : Forces 15 137 12 [1,3,0,0,9,11,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22621⟩, step22622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22623⟩, True.intro⟩, step22624⟩, True.intro⟩, step22625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12406 : Forces 15 137 12 [1,3,0,0,9,0,6,11,10,0,8,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xe9cc59d2d4916a40a51c992628f2c518828c2),(666,p 0x74e62cb96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step12407 : Forces 15 137 12 [1,3,0,0,9,0,6,0,10,11,8,0,5,2] [] Required := by
  refine priced 10000 [(429,p 0xe9cc58e62873125cb41ca92628f34618830c2),(142,p 0xe9cc58e62873125ca41c990628f34518828c2),(143,p 0xe9cc58e62873125ca41c990628f2c518828c2),(143,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step12408 : Forces 15 137 12 [1,3,0,0,9,0,6,0,10,0,8,11,5,2] [] Required := by
  refine priced 9998 [(263,p 0x3a62925ca41c992628f2c518828c2),(526,p 0x3a629254941c990628f2c518828c2),(264,p 0x2e52924c941c78e628b24318818c2),(263,p 0x2e52924c941c78c628b24318818c2),(263,p 0x2e52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step5439 : Forces 15 137 11 [1,3,0,0,9,0,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step12402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12403⟩, step12404⟩, True.intro⟩, step12405⟩, True.intro⟩, step12406⟩, True.intro⟩, step12407⟩, True.intro⟩, step12408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5440 : Forces 15 137 11 [1,3,0,0,9,0,6,0,0,10,8,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x1d398b1cc5195ca41c990628f34518828c2),(645,p 0x1d398b1cc5195ca41c990628f2c518828c2),(322,p 0x18c61321081e318a1c318818c2)] ?_
  decide +kernel

theorem step5441 : Forces 15 137 11 [1,3,0,0,9,0,6,0,0,0,8,10,5,2] [] Required := by
  refine priced 10002 [(455,p 0x7595ca41c990628f34518828c2),(454,p 0x75754941c990628d2c518828c2),(455,p 0x5d54c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step2421 : Forces 15 137 10 [1,3,0,0,9,0,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step5434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5435⟩, step5436⟩, True.intro⟩, step5437⟩, True.intro⟩, step5438⟩, step5439⟩, step5440⟩, True.intro⟩, step5441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5442 : Forces 15 137 11 [1,3,0,0,0,9,6,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c4a0c44f34518828c2),(2,p 0x3a73165d754941c420c3cd24418820c2),(2,p 0x398c2aaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step5443 : Forces 15 137 11 [1,3,10,0,0,9,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2eba6420e21061e58841842082102),(1428,p 0x63185532108162108),(1429,p 0x5532108162108),(1428,p 0x154c8420294a)] ?_
  decide +kernel

theorem step5444 : Forces 15 137 11 [1,3,0,10,0,9,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d398b3aeae5a0e29062641483c718838c2),(3,p 0x1d398b32baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12409 : Forces 15 137 12 [1,3,0,0,10,9,6,0,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e250610828f34518828c2),(2,p 0xe9cc5975d5250710830d24418820c2),(2,p 0xe630aaa99083891c318818c2)] ?_
  decide +kernel

theorem step12410 : Forces 15 137 12 [1,3,11,0,10,9,6,0,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step12411 : Forces 15 137 12 [1,3,0,11,10,9,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62cebab96838a4184a0a34618830c2),(91,p 0x74e62ceb2b9683894184a0a34618830c2),(91,p 0x74e62ceb2b948389418420a34518828c2),(363,p 0x74e62ceaeb928389418420a2c518828c2),(91,p 0x3a73165d754941c420c24418820c2),(273,p 0x3a73165d74c941c420c24418820c2),(91,p 0x3a73165d74c941c420c24318818c2)] ?_
  decide +kernel

theorem step12412 : Forces 15 137 12 [1,3,0,0,10,9,6,11,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(172,p 0xe9cc59d5cb4a05a4e252612928f34518828c2),(173,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(172,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(345,p 0x74e62ceae5a50292712930f2c518828c2),(345,p 0x3a73165d5252812938b24318818c2),(172,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step22626 : Forces 15 137 13 [1,3,0,0,10,9,6,0,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step22627 : Forces 15 137 13 [1,3,12,0,10,9,6,0,11,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step22628 : Forces 15 137 13 [1,3,0,12,10,9,6,0,11,0,8,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x74e62ce9ca4972d0712830941442083c618830c2),(312,p 0x3a731674d524b9483894184a0a34518828c2),(469,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step22629 : Forces 15 137 13 [1,3,0,0,10,9,6,12,11,0,8,0,5,2] [] Required := by
  refine priced 10000 [(789,p 0x1d398b3a5a922d4814a38f2c518828c2),(264,p 0xe9cc5972d4914a40d24418820c2),(263,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step22630 : Forces 15 137 13 [1,3,0,0,10,9,6,0,11,12,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x74e62c731439892e5a0e290612828f34618830c2),(277,p 0x74e62c731439892e520e250610828f2c518828c2)] ?_
  decide +kernel

theorem step22631 : Forces 15 137 13 [1,3,0,0,10,9,6,0,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12413 : Forces 15 137 12 [1,3,0,0,10,9,6,0,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22627⟩, step22628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22629⟩, True.intro⟩, step22630⟩, True.intro⟩, step22631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12414 : Forces 15 137 12 [1,3,0,0,10,9,6,0,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step12415 : Forces 15 137 12 [1,3,0,0,10,9,6,0,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step5445 : Forces 15 137 11 [1,3,0,0,10,9,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step12409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12410⟩, step12411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12412⟩, step12413⟩, step12414⟩, True.intro⟩, step12415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5446 : Forces 15 137 11 [1,3,0,0,0,9,6,10,0,0,8,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x1d398b3ab96940a49c4a4c44f34518828c2),(1,p 0x1d398b3ab96940a49c4a4c44f2c518828c2),(3,p 0x1d398b32b94940949c4a4c44d24418820c2),(1,p 0x318c2e4a522c91c318818c2)] ?_
  decide +kernel

theorem step12416 : Forces 15 137 12 [1,3,0,0,0,9,6,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step12417 : Forces 15 137 12 [1,3,11,0,0,9,6,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step12418 : Forces 15 137 12 [1,3,0,11,0,9,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0xe9cc59d39492e5a0e29062641483c618830c2),(322,p 0xe9cc5992d492a4a0e21061e314824418820c2),(323,p 0xe9cc5972d492a4a0e21061e314824418820c2),(322,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22632 : Forces 15 137 13 [1,3,0,0,11,9,6,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step22633 : Forces 15 137 13 [1,3,12,0,11,9,6,0,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step22634 : Forces 15 137 13 [1,3,0,12,11,9,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x74e62ce9ca4972d0712830941442083c618830c2),(312,p 0x3a731674d524b9483894184a0a34518828c2),(469,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step22635 : Forces 15 137 13 [1,3,0,0,11,9,6,12,10,0,8,0,5,2] [] Required := by
  refine priced 10000 [(789,p 0x1d398b3a5a922d4814a38f2c518828c2),(264,p 0xe9cc5972d4914a40d24418820c2),(263,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step22636 : Forces 15 137 13 [1,3,0,0,11,9,6,0,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step22637 : Forces 15 137 13 [1,3,0,0,11,9,6,0,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step12419 : Forces 15 137 12 [1,3,0,0,11,9,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22633⟩, step22634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22635⟩, True.intro⟩, step22636⟩, True.intro⟩, step22637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12420 : Forces 15 137 12 [1,3,0,0,0,9,6,11,10,0,8,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step12421 : Forces 15 137 12 [1,3,0,0,0,9,6,0,10,11,8,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12422 : Forces 15 137 12 [1,3,0,0,0,9,6,0,10,0,8,11,5,2] [] Required := by
  refine priced 10001 [(395,p 0x3a629254941c4a0c44f2c418820c2),(921,p 0x325a924c941c420c3cd24418820c2),(131,p 0x2e5a924c941c420c3cd24318818c2),(132,p 0x2e5a924c941c420c3cb1c318818c2),(132,p 0x2e52924c841c420c3cb1c318818c2),(131,p 0x17294926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step5447 : Forces 15 137 11 [1,3,0,0,0,9,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step12416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12417⟩, step12418⟩, step12419⟩, True.intro⟩, True.intro⟩, step12420⟩, True.intro⟩, step12421⟩, True.intro⟩, step12422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12423 : Forces 15 137 12 [1,3,0,0,0,9,6,0,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(2,p 0xe9cc59754941c420c3cd24418820c2),(2,p 0xe630aa6420e3491c318818c2)] ?_
  decide +kernel

theorem step12424 : Forces 15 137 12 [1,3,11,0,0,9,6,0,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step12425 : Forces 15 137 12 [1,3,0,11,0,9,6,0,0,10,8,0,5,2] [] Required := by
  refine priced 9997 [(111,p 0xe9cc58e628eae5a0e2d062641483c718838c2),(111,p 0xe9cc58e628eae5a0e29062241483c718838c2),(222,p 0xe9cc58e628bae520e25062239482c518828c2),(667,p 0xe9cc58c628baa4a0e21061e314824418820c2),(111,p 0x74e62cbaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12426 : Forces 15 137 12 [1,3,0,0,11,9,6,0,0,10,8,0,5,2] [] Required := by
  refine priced 10004 [(115,p 0xe9cc58e628eae5a0e2d061482913c718838c2),(115,p 0xe9cc58e628eae5a0e290612828f3c618830c2),(230,p 0xe9cc58e628cae520e250610828f34518828c2),(345,p 0xe9cc58e628bae520e250610828f2c518828c2),(459,p 0x1d318b2a89083891c318818c2)] ?_
  decide +kernel

theorem step12427 : Forces 15 137 12 [1,3,0,0,0,9,6,11,0,10,8,0,5,2] [] Required := by
  refine priced 10001 [(268,p 0xe9cc58e628c96940b49c524c44f2c518828c2),(625,p 0xe9cc58e628b96940a49c4a4c44f2c518828c2),(89,p 0xe9cc58e628b94940a49c4a4c44d2c418820c2),(447,p 0xd6304a522c91c318818c2)] ?_
  decide +kernel

theorem step12428 : Forces 15 137 12 [1,3,0,0,0,9,6,0,11,10,8,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12429 : Forces 15 137 12 [1,3,0,0,0,9,6,0,0,10,8,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step5448 : Forces 15 137 11 [1,3,0,0,0,9,6,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step12423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12424⟩, step12425⟩, step12426⟩, True.intro⟩, True.intro⟩, step12427⟩, step12428⟩, True.intro⟩, True.intro⟩, step12429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5449 : Forces 15 137 11 [1,3,0,0,0,9,6,0,0,0,8,10,5,2] [] Required := by
  refine collision 5 7 11 13 15 ?_
  decide +kernel

theorem step2422 : Forces 15 137 10 [1,3,0,0,0,9,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step5442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5443⟩, step5444⟩, step5445⟩, True.intro⟩, True.intro⟩, step5446⟩, step5447⟩, step5448⟩, True.intro⟩, step5449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2423 : Forces 15 137 10 [1,3,0,0,0,0,6,9,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(632,p 0x3a73167572d2814939344f2c518828c2),(157,p 0x3a73167572d2814939344d2c518828c2),(316,p 0x3a73165d7292812939344b24418820c2),(106,p 0x3a73165d525281293913cb24418820c2),(52,p 0x3a73165d525281293913cb24318818c2),(53,p 0x18c61525291a294a1c318818c2)] ?_
  decide +kernel

end Pure15L137
