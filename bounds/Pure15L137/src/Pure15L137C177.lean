import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5826 : Forces 15 137 11 [1,3,0,0,8,0,0,0,6,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa990628f34518828c2),(2,p 0x3a73165cb524aa688e628d24418820c2),(2,p 0x731854a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step13382 : Forces 15 137 12 [1,3,10,0,8,0,0,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d54c831478c41852082902),(2,p 0x1d398b2e5a9255344731468841842082102),(2,p 0x398c2a52924d13c63142108)] ?_
  decide +kernel

theorem step13383 : Forces 15 137 12 [1,3,10,11,8,0,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa99062873103186),(2,p 0x1d398b2e5a925534473143188),(2,p 0x1cc61529492689e318a)] ?_
  decide +kernel

theorem step13384 : Forces 15 137 12 [1,3,10,0,8,11,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xe9cc59d39492ea92730939478c41862083102),(769,p 0x318c2239ce),(770,p 0x2239ce)] ?_
  decide +kernel

theorem step24012 : Forces 15 137 13 [1,3,10,0,8,0,11,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step24013 : Forces 15 137 13 [1,3,10,12,8,0,11,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39627 : Forces 15 137 16 [1,3,10,0,8,12,11,0,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39628 : Forces 15 137 16 [1,3,10,15,8,12,11,0,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step41335 : Forces 15 137 17 [1,3,10,0,8,12,11,15,6,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41336 : Forces 15 137 17 [1,3,10,16,8,12,11,15,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step41337 : Forces 15 137 17 [1,3,10,0,8,12,11,15,6,16,9,0,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step41338 : Forces 15 137 17 [1,3,10,0,8,12,11,15,6,0,9,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step39629 : Forces 15 137 16 [1,3,10,0,8,12,11,15,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41337⟩, True.intro⟩, step41338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39630 : Forces 15 137 16 [1,3,10,0,8,12,11,0,6,15,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc4972d0712830941478c41862083102),(1,p 0xc6304210)] ?_
  decide +kernel

theorem step39631 : Forces 15 137 16 [1,3,10,0,8,12,11,0,6,0,9,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step37106 : Forces 15 137 15 [1,3,10,0,8,12,11,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39629⟩, True.intro⟩, step39630⟩, True.intro⟩, step39631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32276 : Forces 15 137 14 [1,3,10,0,8,12,11,0,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37106
  decide +kernel

theorem step24014 : Forces 15 137 13 [1,3,10,0,8,12,11,0,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32276
  decide +kernel

theorem step39632 : Forces 15 137 16 [1,3,10,0,8,0,11,12,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step39633 : Forces 15 137 16 [1,3,10,15,8,0,11,12,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step39634 : Forces 15 137 16 [1,3,10,0,8,15,11,12,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step39635 : Forces 15 137 16 [1,3,10,0,8,0,11,12,6,15,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73144c831468a41852082902)] ?_
  decide +kernel

theorem step39636 : Forces 15 137 16 [1,3,10,0,8,0,11,12,6,0,9,15,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step37107 : Forces 15 137 15 [1,3,10,0,8,0,11,12,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39633⟩, True.intro⟩, step39634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39635⟩, True.intro⟩, step39636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32277 : Forces 15 137 14 [1,3,10,0,8,0,11,12,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37107
  decide +kernel

theorem step24015 : Forces 15 137 13 [1,3,10,0,8,0,11,12,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32277
  decide +kernel

theorem step24016 : Forces 15 137 13 [1,3,10,0,8,0,11,0,6,12,9,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step24017 : Forces 15 137 13 [1,3,10,0,8,0,11,0,6,0,9,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step13385 : Forces 15 137 12 [1,3,10,0,8,0,11,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24013⟩, True.intro⟩, step24014⟩, True.intro⟩, step24015⟩, True.intro⟩, step24016⟩, True.intro⟩, step24017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24018 : Forces 15 137 13 [1,3,10,0,8,0,0,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step24019 : Forces 15 137 13 [1,3,10,12,8,0,0,11,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step39637 : Forces 15 137 16 [1,3,10,0,8,12,0,11,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39638 : Forces 15 137 16 [1,3,10,15,8,12,0,11,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41339 : Forces 15 137 17 [1,3,10,0,8,12,15,11,6,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41340 : Forces 15 137 17 [1,3,10,16,8,12,15,11,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step41341 : Forces 15 137 17 [1,3,10,0,8,12,15,11,6,16,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e62478c41862083102)] ?_
  decide +kernel

theorem step41342 : Forces 15 137 17 [1,3,10,0,8,12,15,11,6,0,9,16,5,2] [] Required := by
  refine collision 6 9 10 14 32 ?_
  decide +kernel

theorem step39639 : Forces 15 137 16 [1,3,10,0,8,12,15,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41341⟩, True.intro⟩, step41342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39640 : Forces 15 137 16 [1,3,10,0,8,12,0,11,6,15,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e624a94730939478c41862083102),(1,p 0xc63039ce)] ?_
  decide +kernel

theorem step39641 : Forces 15 137 16 [1,3,10,0,8,12,0,11,6,0,9,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step37108 : Forces 15 137 15 [1,3,10,0,8,12,0,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39638⟩, True.intro⟩, True.intro⟩, step39639⟩, True.intro⟩, True.intro⟩, step39640⟩, True.intro⟩, step39641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32278 : Forces 15 137 14 [1,3,10,0,8,12,0,11,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37108
  decide +kernel

theorem step24020 : Forces 15 137 13 [1,3,10,0,8,12,0,11,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32278
  decide +kernel

theorem step39642 : Forces 15 137 16 [1,3,10,0,8,0,12,11,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step39643 : Forces 15 137 16 [1,3,10,15,8,0,12,11,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step39644 : Forces 15 137 16 [1,3,10,0,8,15,12,11,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step39645 : Forces 15 137 16 [1,3,10,0,8,0,12,11,6,15,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73144c831468a41852082902)] ?_
  decide +kernel

theorem step39646 : Forces 15 137 16 [1,3,10,0,8,0,12,11,6,0,9,15,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step37109 : Forces 15 137 15 [1,3,10,0,8,0,12,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39643⟩, True.intro⟩, step39644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39645⟩, True.intro⟩, step39646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32279 : Forces 15 137 14 [1,3,10,0,8,0,12,11,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37109
  decide +kernel

theorem step24021 : Forces 15 137 13 [1,3,10,0,8,0,12,11,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32279
  decide +kernel

theorem step24022 : Forces 15 137 13 [1,3,10,0,8,0,0,11,6,12,9,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c7314398918c41754931478c41862083102),(217,p 0x3a7316398a18c4954c831478c41852082902),(218,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step24023 : Forces 15 137 13 [1,3,10,0,8,0,0,11,6,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step13386 : Forces 15 137 12 [1,3,10,0,8,0,0,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24019⟩, True.intro⟩, step24020⟩, step24021⟩, True.intro⟩, True.intro⟩, step24022⟩, True.intro⟩, step24023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13387 : Forces 15 137 12 [1,3,10,0,8,0,0,0,6,11,9,0,5,2] [] Required := by
  refine priced 10000 [(467,p 0xe9cc58e628731265754931478c41862083102),(94,p 0xe9cc58e62873125d54c831478c41852082902),(187,p 0xe9cc58e62863125d54c831478c41852082902),(93,p 0xe9cc58e62863125d344731468a41852082902),(94,p 0x1e318c)] ?_
  decide +kernel

theorem step13388 : Forces 15 137 12 [1,3,10,0,8,0,0,0,6,0,9,11,5,2] [] Required := by
  refine priced 10002 [(417,p 0x3a62925d344731468a41852082902),(833,p 0x2e5a924d33c631458a41842082102),(1250,p 0x2a52924d13c63142108)] ?_
  decide +kernel

theorem step5827 : Forces 15 137 11 [1,3,10,0,8,0,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13383⟩, True.intro⟩, step13384⟩, step13385⟩, step13386⟩, True.intro⟩, step13387⟩, True.intro⟩, step13388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5828 : Forces 15 137 11 [1,3,0,10,8,0,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b3662925d34c831439882c518828c2)] ?_
  decide +kernel

theorem step13389 : Forces 15 137 12 [1,3,0,0,8,10,0,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step24024 : Forces 15 137 13 [1,3,11,0,8,10,0,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step24025 : Forces 15 137 13 [1,3,11,12,8,10,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step32280 : Forces 15 137 14 [1,3,11,0,8,10,12,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32281 : Forces 15 137 14 [1,3,11,13,8,10,12,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41343 : Forces 15 137 17 [1,3,11,0,8,10,12,13,6,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41344 : Forces 15 137 17 [1,3,11,16,8,10,12,13,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step41345 : Forces 15 137 17 [1,3,11,0,8,10,12,13,6,16,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step41346 : Forces 15 137 17 [1,3,11,0,8,10,12,13,6,0,9,16,5,2] [] Required := by
  refine collision 4 7 10 13 30 ?_
  decide +kernel

theorem step39647 : Forces 15 137 16 [1,3,11,0,8,10,12,13,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41345⟩, True.intro⟩, step41346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37110 : Forces 15 137 15 [1,3,11,0,8,10,12,13,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39647
  decide +kernel

theorem step32282 : Forces 15 137 14 [1,3,11,0,8,10,12,13,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37110
  decide +kernel

theorem step32283 : Forces 15 137 14 [1,3,11,0,8,10,12,0,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step32284 : Forces 15 137 14 [1,3,11,0,8,10,12,0,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step24026 : Forces 15 137 13 [1,3,11,0,8,10,12,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32282⟩, True.intro⟩, step32283⟩, True.intro⟩, step32284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24027 : Forces 15 137 13 [1,3,11,0,8,10,0,12,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step24028 : Forces 15 137 13 [1,3,11,0,8,10,0,0,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step24029 : Forces 15 137 13 [1,3,11,0,8,10,0,0,6,0,9,12,5,2] [] Required := by
  refine priced 3 [(1,p 0x2e52924d11ce6162106)] ?_
  decide +kernel

theorem step13390 : Forces 15 137 12 [1,3,11,0,8,10,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24025⟩, True.intro⟩, True.intro⟩, step24026⟩, step24027⟩, True.intro⟩, step24028⟩, True.intro⟩, step24029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13391 : Forces 15 137 12 [1,3,0,11,8,10,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc59d39492ea92730939441c834618830c2),(222,p 0xe9cc5992d492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step24030 : Forces 15 137 13 [1,3,0,0,8,10,11,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32285 : Forces 15 137 14 [1,3,12,0,8,10,11,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32286 : Forces 15 137 14 [1,3,12,13,8,10,11,0,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step37111 : Forces 15 137 15 [1,3,12,0,8,10,11,13,6,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37112 : Forces 15 137 15 [1,3,12,14,8,10,11,13,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step37113 : Forces 15 137 15 [1,3,12,0,8,10,11,13,6,14,9,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step37114 : Forces 15 137 15 [1,3,12,0,8,10,11,13,6,0,9,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step32287 : Forces 15 137 14 [1,3,12,0,8,10,11,13,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step37111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37113⟩, True.intro⟩, step37114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32288 : Forces 15 137 14 [1,3,12,0,8,10,11,0,6,13,9,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step32289 : Forces 15 137 14 [1,3,12,0,8,10,11,0,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step24031 : Forces 15 137 13 [1,3,12,0,8,10,11,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32287⟩, True.intro⟩, step32288⟩, True.intro⟩, step32289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24032 : Forces 15 137 13 [1,3,0,12,8,10,11,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x74e62ce9ca4972d0712830941442083c618830c2),(312,p 0x3a731674d524b9483894184a0a34518828c2),(469,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step24033 : Forces 15 137 13 [1,3,0,0,8,10,11,12,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step24034 : Forces 15 137 13 [1,3,0,0,8,10,11,0,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step24035 : Forces 15 137 13 [1,3,0,0,8,10,11,0,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step13392 : Forces 15 137 12 [1,3,0,0,8,10,11,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24031⟩, step24032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24033⟩, True.intro⟩, step24034⟩, True.intro⟩, step24035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24036 : Forces 15 137 13 [1,3,0,0,8,10,0,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32290 : Forces 15 137 14 [1,3,12,0,8,10,0,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32291 : Forces 15 137 14 [1,3,12,13,8,10,0,11,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step37115 : Forces 15 137 15 [1,3,12,0,8,10,13,11,6,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37116 : Forces 15 137 15 [1,3,12,14,8,10,13,11,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step37117 : Forces 15 137 15 [1,3,12,0,8,10,13,11,6,14,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step37118 : Forces 15 137 15 [1,3,12,0,8,10,13,11,6,0,9,14,5,2] [] Required := by
  refine collision 6 9 10 14 30 ?_
  decide +kernel

theorem step32292 : Forces 15 137 14 [1,3,12,0,8,10,13,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step37115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37117⟩, True.intro⟩, step37118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32293 : Forces 15 137 14 [1,3,12,0,8,10,0,11,6,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step32294 : Forces 15 137 14 [1,3,12,0,8,10,0,11,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step24037 : Forces 15 137 13 [1,3,12,0,8,10,0,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32291⟩, True.intro⟩, True.intro⟩, step32292⟩, True.intro⟩, True.intro⟩, step32293⟩, True.intro⟩, step32294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24038 : Forces 15 137 13 [1,3,0,12,8,10,0,11,6,0,9,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step32295 : Forces 15 137 14 [1,3,0,0,8,10,12,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step32296 : Forces 15 137 14 [1,3,13,0,8,10,12,11,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step32297 : Forces 15 137 14 [1,3,0,13,8,10,12,11,6,0,9,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step32298 : Forces 15 137 14 [1,3,0,0,8,10,12,11,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step32299 : Forces 15 137 14 [1,3,0,0,8,10,12,11,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step24039 : Forces 15 137 13 [1,3,0,0,8,10,12,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32296⟩, step32297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32298⟩, True.intro⟩, step32299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24040 : Forces 15 137 13 [1,3,0,0,8,10,0,11,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step24041 : Forces 15 137 13 [1,3,0,0,8,10,0,11,6,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step13393 : Forces 15 137 12 [1,3,0,0,8,10,0,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24037⟩, step24038⟩, True.intro⟩, True.intro⟩, step24039⟩, True.intro⟩, True.intro⟩, step24040⟩, True.intro⟩, step24041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13394 : Forces 15 137 12 [1,3,0,0,8,10,0,0,6,11,9,0,5,2] [] Required := by
  refine priced 10004 [(217,p 0xe9cc58e62873126572ce614728f34618830c2),(326,p 0xe9cc58e62873125d524e610728f34518828c2),(327,p 0xe9cc58e62863125d524e610728f34518828c2)] ?_
  decide +kernel

theorem step13395 : Forces 15 137 12 [1,3,0,0,8,10,0,0,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step5829 : Forces 15 137 11 [1,3,0,0,8,10,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13390⟩, step13391⟩, True.intro⟩, True.intro⟩, step13392⟩, step13393⟩, True.intro⟩, step13394⟩, True.intro⟩, step13395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13396 : Forces 15 137 12 [1,3,0,0,8,0,10,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24042 : Forces 15 137 13 [1,3,11,0,8,0,10,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step24043 : Forces 15 137 13 [1,3,11,12,8,0,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step32300 : Forces 15 137 14 [1,3,11,0,8,12,10,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32301 : Forces 15 137 14 [1,3,11,13,8,12,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41347 : Forces 15 137 17 [1,3,11,0,8,12,10,13,6,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41348 : Forces 15 137 17 [1,3,11,16,8,12,10,13,6,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 35 ?_
  decide +kernel

theorem step41349 : Forces 15 137 17 [1,3,11,0,8,12,10,13,6,16,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step41350 : Forces 15 137 17 [1,3,11,0,8,12,10,13,6,0,9,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step39648 : Forces 15 137 16 [1,3,11,0,8,12,10,13,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41349⟩, True.intro⟩, step41350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37119 : Forces 15 137 15 [1,3,11,0,8,12,10,13,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39648
  decide +kernel

theorem step32302 : Forces 15 137 14 [1,3,11,0,8,12,10,13,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37119
  decide +kernel

theorem step32303 : Forces 15 137 14 [1,3,11,0,8,12,10,0,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step32304 : Forces 15 137 14 [1,3,11,0,8,12,10,0,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24044 : Forces 15 137 13 [1,3,11,0,8,12,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32302⟩, True.intro⟩, step32303⟩, True.intro⟩, step32304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32305 : Forces 15 137 14 [1,3,11,0,8,0,10,12,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step32306 : Forces 15 137 14 [1,3,11,13,8,0,10,12,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step41351 : Forces 15 137 17 [1,3,11,0,8,13,10,12,6,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41352 : Forces 15 137 17 [1,3,11,16,8,13,10,12,6,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 35 ?_
  decide +kernel

theorem step41353 : Forces 15 137 17 [1,3,11,0,8,13,10,12,6,16,9,0,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step41354 : Forces 15 137 17 [1,3,11,0,8,13,10,12,6,0,9,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step39649 : Forces 15 137 16 [1,3,11,0,8,13,10,12,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41353⟩, True.intro⟩, step41354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37120 : Forces 15 137 15 [1,3,11,0,8,13,10,12,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39649
  decide +kernel

theorem step32307 : Forces 15 137 14 [1,3,11,0,8,13,10,12,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37120
  decide +kernel

theorem step32308 : Forces 15 137 14 [1,3,11,0,8,0,10,12,6,13,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step32309 : Forces 15 137 14 [1,3,11,0,8,0,10,12,6,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step24045 : Forces 15 137 13 [1,3,11,0,8,0,10,12,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32306⟩, True.intro⟩, step32307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32308⟩, True.intro⟩, step32309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24046 : Forces 15 137 13 [1,3,11,0,8,0,10,0,6,12,9,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step24047 : Forces 15 137 13 [1,3,11,0,8,0,10,0,6,0,9,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step13397 : Forces 15 137 12 [1,3,11,0,8,0,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24043⟩, True.intro⟩, step24044⟩, True.intro⟩, step24045⟩, True.intro⟩, step24046⟩, True.intro⟩, step24047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13398 : Forces 15 137 12 [1,3,0,11,8,0,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0xe9cc59d31492e520e4c9314398834518828c2),(232,p 0xe9cc59d31492e520e4c931439882c518828c2),(233,p 0xe9cc59d31492e520e4c831439882c518828c2),(232,p 0xe9cc5992d492a4a0e4c731439882c518828c2),(233,p 0xe9cc5972d49264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step24048 : Forces 15 137 13 [1,3,0,0,8,11,10,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32310 : Forces 15 137 14 [1,3,12,0,8,11,10,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32311 : Forces 15 137 14 [1,3,12,13,8,11,10,0,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step32312 : Forces 15 137 14 [1,3,12,0,8,11,10,13,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step32313 : Forces 15 137 14 [1,3,12,0,8,11,10,0,6,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32314 : Forces 15 137 14 [1,3,12,0,8,11,10,0,6,0,9,13,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step24049 : Forces 15 137 13 [1,3,12,0,8,11,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32312⟩, True.intro⟩, step32313⟩, True.intro⟩, step32314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24050 : Forces 15 137 13 [1,3,0,12,8,11,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x74e62ce9ca4972d0712830941442083c618830c2),(312,p 0x3a731674d524b9483894184a0a34518828c2),(469,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step32315 : Forces 15 137 14 [1,3,0,0,8,11,10,12,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step37121 : Forces 15 137 15 [1,3,13,0,8,11,10,12,6,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37122 : Forces 15 137 15 [1,3,13,14,8,11,10,12,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step37123 : Forces 15 137 15 [1,3,13,0,8,11,10,12,6,14,9,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step37124 : Forces 15 137 15 [1,3,13,0,8,11,10,12,6,0,9,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step32316 : Forces 15 137 14 [1,3,13,0,8,11,10,12,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step37121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37123⟩, True.intro⟩, step37124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32317 : Forces 15 137 14 [1,3,0,13,8,11,10,12,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step32318 : Forces 15 137 14 [1,3,0,0,8,11,10,12,6,13,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step32319 : Forces 15 137 14 [1,3,0,0,8,11,10,12,6,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step24051 : Forces 15 137 13 [1,3,0,0,8,11,10,12,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32316⟩, step32317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32318⟩, True.intro⟩, step32319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24052 : Forces 15 137 13 [1,3,0,0,8,11,10,0,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step24053 : Forces 15 137 13 [1,3,0,0,8,11,10,0,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13399 : Forces 15 137 12 [1,3,0,0,8,11,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24049⟩, step24050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24051⟩, True.intro⟩, step24052⟩, True.intro⟩, step24053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24054 : Forces 15 137 13 [1,3,0,0,8,0,10,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step32320 : Forces 15 137 14 [1,3,12,0,8,0,10,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step32321 : Forces 15 137 14 [1,3,12,13,8,0,10,11,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step32322 : Forces 15 137 14 [1,3,12,0,8,13,10,11,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step32323 : Forces 15 137 14 [1,3,12,0,8,0,10,11,6,13,9,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step32324 : Forces 15 137 14 [1,3,12,0,8,0,10,11,6,0,9,13,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step24055 : Forces 15 137 13 [1,3,12,0,8,0,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32321⟩, True.intro⟩, step32322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32323⟩, True.intro⟩, step32324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24056 : Forces 15 137 13 [1,3,0,12,8,0,10,11,6,0,9,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x74e62ce98a48b520528e4c931439882c518828c2),(159,p 0x3a731664b52452904c831439882c518828c2),(238,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step32325 : Forces 15 137 14 [1,3,0,0,8,12,10,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step32326 : Forces 15 137 14 [1,3,13,0,8,12,10,11,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step32327 : Forces 15 137 14 [1,3,0,13,8,12,10,11,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step32328 : Forces 15 137 14 [1,3,0,0,8,12,10,11,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step32329 : Forces 15 137 14 [1,3,0,0,8,12,10,11,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24057 : Forces 15 137 13 [1,3,0,0,8,12,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32326⟩, step32327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32328⟩, True.intro⟩, step32329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24058 : Forces 15 137 13 [1,3,0,0,8,0,10,11,6,12,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step24059 : Forces 15 137 13 [1,3,0,0,8,0,10,11,6,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step13400 : Forces 15 137 12 [1,3,0,0,8,0,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24055⟩, step24056⟩, True.intro⟩, step24057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24058⟩, True.intro⟩, step24059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13401 : Forces 15 137 12 [1,3,0,0,8,0,10,0,6,11,9,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step13402 : Forces 15 137 12 [1,3,0,0,8,0,10,0,6,0,9,11,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3a6a925ca41c992628f2c518828c2),(527,p 0x2e5a924c941c78e628d24418820c2),(526,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step5830 : Forces 15 137 11 [1,3,0,0,8,0,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13397⟩, step13398⟩, True.intro⟩, step13399⟩, True.intro⟩, step13400⟩, True.intro⟩, step13401⟩, True.intro⟩, step13402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13403 : Forces 15 137 12 [1,3,0,0,8,0,0,10,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step24060 : Forces 15 137 13 [1,3,11,0,8,0,0,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step24061 : Forces 15 137 13 [1,3,11,12,8,0,0,10,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step32330 : Forces 15 137 14 [1,3,11,0,8,12,0,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32331 : Forces 15 137 14 [1,3,11,13,8,12,0,10,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step42320 : Forces 15 137 18 [1,3,11,0,8,12,13,10,6,0,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step42321 : Forces 15 137 18 [1,3,11,17,8,12,13,10,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step42322 : Forces 15 137 18 [1,3,11,0,8,12,13,10,6,17,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step42323 : Forces 15 137 18 [1,3,11,0,8,12,13,10,6,0,9,17,5,2] [] Required := by
  refine collision 4 7 10 14 33 ?_
  decide +kernel

theorem step41355 : Forces 15 137 17 [1,3,11,0,8,12,13,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step42320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42322⟩, True.intro⟩, step42323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39650 : Forces 15 137 16 [1,3,11,0,8,12,13,10,6,0,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step41355
  decide +kernel

theorem step37125 : Forces 15 137 15 [1,3,11,0,8,12,13,10,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39650
  decide +kernel

theorem step32332 : Forces 15 137 14 [1,3,11,0,8,12,13,10,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37125
  decide +kernel

theorem step32333 : Forces 15 137 14 [1,3,11,0,8,12,0,10,6,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step32334 : Forces 15 137 14 [1,3,11,0,8,12,0,10,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24062 : Forces 15 137 13 [1,3,11,0,8,12,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32331⟩, True.intro⟩, True.intro⟩, step32332⟩, True.intro⟩, True.intro⟩, step32333⟩, True.intro⟩, step32334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32335 : Forces 15 137 14 [1,3,11,0,8,0,12,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step32336 : Forces 15 137 14 [1,3,11,13,8,0,12,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step42324 : Forces 15 137 18 [1,3,11,0,8,13,12,10,6,0,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step42325 : Forces 15 137 18 [1,3,11,17,8,13,12,10,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step42326 : Forces 15 137 18 [1,3,11,0,8,13,12,10,6,17,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step42327 : Forces 15 137 18 [1,3,11,0,8,13,12,10,6,0,9,17,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step41356 : Forces 15 137 17 [1,3,11,0,8,13,12,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step42324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42326⟩, True.intro⟩, step42327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39651 : Forces 15 137 16 [1,3,11,0,8,13,12,10,6,0,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step41356
  decide +kernel

theorem step37126 : Forces 15 137 15 [1,3,11,0,8,13,12,10,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39651
  decide +kernel

theorem step32337 : Forces 15 137 14 [1,3,11,0,8,13,12,10,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37126
  decide +kernel

theorem step32338 : Forces 15 137 14 [1,3,11,0,8,0,12,10,6,13,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step32339 : Forces 15 137 14 [1,3,11,0,8,0,12,10,6,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step24063 : Forces 15 137 13 [1,3,11,0,8,0,12,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32336⟩, True.intro⟩, step32337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32338⟩, True.intro⟩, step32339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24064 : Forces 15 137 13 [1,3,11,0,8,0,0,10,6,12,9,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c7314398918c41754931478c41862083102),(217,p 0x3a7316398a18c4954c831478c41852082902),(218,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step24065 : Forces 15 137 13 [1,3,11,0,8,0,0,10,6,0,9,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step13404 : Forces 15 137 12 [1,3,11,0,8,0,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24061⟩, True.intro⟩, step24062⟩, step24063⟩, True.intro⟩, True.intro⟩, step24064⟩, True.intro⟩, step24065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13405 : Forces 15 137 12 [1,3,0,11,8,0,0,10,6,0,9,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step24066 : Forces 15 137 13 [1,3,0,0,8,11,0,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24067 : Forces 15 137 13 [1,3,12,0,8,11,0,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step24068 : Forces 15 137 13 [1,3,0,12,8,11,0,10,6,0,9,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step32340 : Forces 15 137 14 [1,3,0,0,8,11,12,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step32341 : Forces 15 137 14 [1,3,13,0,8,11,12,10,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step32342 : Forces 15 137 14 [1,3,0,13,8,11,12,10,6,0,9,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step32343 : Forces 15 137 14 [1,3,0,0,8,11,12,10,6,13,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step32344 : Forces 15 137 14 [1,3,0,0,8,11,12,10,6,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step24069 : Forces 15 137 13 [1,3,0,0,8,11,12,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32341⟩, step32342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32343⟩, True.intro⟩, step32344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24070 : Forces 15 137 13 [1,3,0,0,8,11,0,10,6,12,9,0,5,2] [] Required := by
  refine priced 10000 [(210,p 0x74e62c731439891cc4192ce614729134618830c2),(70,p 0x74e62c731439891cc41528e612728f34618830c2),(559,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step24071 : Forces 15 137 13 [1,3,0,0,8,11,0,10,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13406 : Forces 15 137 12 [1,3,0,0,8,11,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24067⟩, step24068⟩, True.intro⟩, True.intro⟩, step24069⟩, True.intro⟩, True.intro⟩, step24070⟩, True.intro⟩, step24071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24072 : Forces 15 137 13 [1,3,0,0,8,0,11,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step24073 : Forces 15 137 13 [1,3,12,0,8,0,11,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step24074 : Forces 15 137 13 [1,3,0,12,8,0,11,10,6,0,9,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x74e62ce98a48b520528e4c931439882c518828c2),(159,p 0x3a731664b52452904c831439882c518828c2),(238,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step32345 : Forces 15 137 14 [1,3,0,0,8,12,11,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step32346 : Forces 15 137 14 [1,3,13,0,8,12,11,10,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step32347 : Forces 15 137 14 [1,3,0,13,8,12,11,10,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step32348 : Forces 15 137 14 [1,3,0,0,8,12,11,10,6,13,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c48f34518828c2),(2,p 0xe9cc58d24418820c2),(2,p 0x1cc6091c318818c2)] ?_
  decide +kernel

theorem step32349 : Forces 15 137 14 [1,3,0,0,8,12,11,10,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24075 : Forces 15 137 13 [1,3,0,0,8,12,11,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32346⟩, step32347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32348⟩, True.intro⟩, step32349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24076 : Forces 15 137 13 [1,3,0,0,8,0,11,10,6,12,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step24077 : Forces 15 137 13 [1,3,0,0,8,0,11,10,6,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step13407 : Forces 15 137 12 [1,3,0,0,8,0,11,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24073⟩, step24074⟩, True.intro⟩, step24075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24076⟩, True.intro⟩, step24077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13408 : Forces 15 137 12 [1,3,0,0,8,0,0,10,6,11,9,0,5,2] [] Required := by
  refine priced 10000 [(197,p 0xe9cc58e628731239882eb94629134618830c2),(42,p 0xe9cc58e628731239882ea92628f34518828c2),(15,p 0xe9cc58e628731239882e990628f34518828c2),(42,p 0x74e62c731431892e990628f34518828c2),(479,p 0x74e62c731431892a990628f34518828c2),(98,p 0x74e62c731431892a990628d2c518828c2)] ?_
  decide +kernel

theorem step13409 : Forces 15 137 12 [1,3,0,0,8,0,0,10,6,0,9,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5831 : Forces 15 137 11 [1,3,0,0,8,0,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13404⟩, step13405⟩, True.intro⟩, step13406⟩, step13407⟩, True.intro⟩, True.intro⟩, step13408⟩, True.intro⟩, step13409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5832 : Forces 15 137 11 [1,3,0,0,8,0,0,0,6,10,9,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x1d398b1cc50e624baea92628f34618830c2),(416,p 0x1d398b1cc50e624baa990628f34518828c2)] ?_
  decide +kernel

theorem step5833 : Forces 15 137 11 [1,3,0,0,8,0,0,0,6,0,9,10,5,2] [] Required := by
  refine priced 10002 [(192,p 0x74e524baa992628f34618830c2),(193,p 0x74e524baa990628f2c518828c2),(769,p 0x5cb524aa688e628d24418820c2),(192,p 0x5ca5249a678c628b24318818c2),(192,p 0x5ca5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2515 : Forces 15 137 10 [1,3,0,0,8,0,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step5826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5827⟩, step5828⟩, True.intro⟩, step5829⟩, step5830⟩, step5831⟩, True.intro⟩, step5832⟩, True.intro⟩, step5833⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
