import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5690 : Forces 15 137 11 [1,3,0,0,0,0,0,6,9,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c5245a9055344f34518828c2),(2,p 0x3a73165cb52452904d13cd24418820c2),(2,p 0x398c2a529244f3491c318818c2)] ?_
  decide +kernel

theorem step5691 : Forces 15 137 11 [1,3,10,0,0,0,0,6,9,0,8,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x1d398b3a62922d482a9a268a41852082902),(267,p 0x1d398b365a922d482a9a268a41852082902),(133,p 0x1d398b365a922d48269a268a41852082902),(267,p 0x1d398b325a922d48269a268a41852082902),(200,p 0x1d398b2e5a9229482689a58841842082102),(400,p 0xc63079a294a)] ?_
  decide +kernel

theorem step5692 : Forces 15 137 11 [1,3,0,10,0,0,0,6,9,0,8,0,5,2] [] Required := by
  refine priced 9996 [(111,p 0x1d398b3a729239482eaa6414834618830c2),(111,p 0x1d398b3a729231482eaa6414834618830c2),(222,p 0x1d398b325a922d482a9a231482c518828c2),(445,p 0x1d398b2e5a9229482689e314824418820c2),(444,p 0x1d398b2e5a9229482689a314824418820c2)] ?_
  decide +kernel

theorem step13018 : Forces 15 137 12 [1,3,0,0,10,0,0,6,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step13019 : Forces 15 137 12 [1,3,11,0,10,0,0,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step13020 : Forces 15 137 12 [1,3,0,11,10,0,0,6,9,0,8,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step23448 : Forces 15 137 13 [1,3,0,0,10,11,0,6,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23449 : Forces 15 137 13 [1,3,12,0,10,11,0,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step23450 : Forces 15 137 13 [1,3,0,12,10,11,0,6,9,0,8,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23451 : Forces 15 137 13 [1,3,0,0,10,11,12,6,9,0,8,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1d398b3a5a922d4814a38d2c518828c2),(666,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step23452 : Forces 15 137 13 [1,3,0,0,10,11,0,6,9,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step23453 : Forces 15 137 13 [1,3,0,0,10,11,0,6,9,0,8,12,5,2] [] Required := by
  refine priced 10002 [(119,p 0x1d39491ca41728e612729134618830c2),(238,p 0x1d314916a41324e610728d2c518828c2),(953,p 0x172d4914a41320e60e728d24418820c2),(238,p 0x5ca52488e730b1c318818c2)] ?_
  decide +kernel

theorem step13021 : Forces 15 137 12 [1,3,0,0,10,11,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step23448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23449⟩, step23450⟩, True.intro⟩, True.intro⟩, step23451⟩, True.intro⟩, True.intro⟩, step23452⟩, True.intro⟩, step23453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13022 : Forces 15 137 12 [1,3,0,0,10,0,11,6,9,0,8,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xe9cc59d2d4916a40a51c992628f2c518828c2),(2,p 0xe9cc59d2d4916a40a51c992628d2c518828c2),(1,p 0x3a73165ca52488e628b24418820c2)] ?_
  decide +kernel

theorem step13023 : Forces 15 137 12 [1,3,0,0,10,0,0,6,9,11,8,0,5,2] [] Required := by
  refine priced 10000 [(197,p 0xe9cc58e628731239882eb94629134618830c2),(42,p 0xe9cc58e628731239882ea92628f34518828c2),(15,p 0xe9cc58e628731239882e990628f34518828c2),(42,p 0x74e62c731431892e990628f34518828c2),(479,p 0x74e62c731431892a990628f34518828c2),(98,p 0x74e62c731431892a990628d2c518828c2)] ?_
  decide +kernel

theorem step13024 : Forces 15 137 12 [1,3,0,0,10,0,0,6,9,0,8,11,5,2] [] Required := by
  refine priced 10001 [(116,p 0x3a729239482ea92629134618830c2),(233,p 0x3a62922d4826990628d2c518828c2),(930,p 0x2e5a9229482688e628d24418820c2),(233,p 0x2e529229482678c628b24318818c2)] ?_
  decide +kernel

theorem step5693 : Forces 15 137 11 [1,3,0,0,10,0,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13019⟩, step13020⟩, True.intro⟩, step13021⟩, step13022⟩, True.intro⟩, True.intro⟩, step13023⟩, True.intro⟩, step13024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13025 : Forces 15 137 12 [1,3,0,0,0,10,0,6,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step13026 : Forces 15 137 12 [1,3,11,0,0,10,0,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step13027 : Forces 15 137 12 [1,3,0,11,0,10,0,6,9,0,8,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23454 : Forces 15 137 13 [1,3,0,0,11,10,0,6,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23455 : Forces 15 137 13 [1,3,12,0,11,10,0,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step23456 : Forces 15 137 13 [1,3,0,12,11,10,0,6,9,0,8,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23457 : Forces 15 137 13 [1,3,0,0,11,10,12,6,9,0,8,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1d398b3a5a922d4814a38d2c518828c2),(666,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step23458 : Forces 15 137 13 [1,3,0,0,11,10,0,6,9,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step23459 : Forces 15 137 13 [1,3,0,0,11,10,0,6,9,0,8,12,5,2] [] Required := by
  refine priced 10002 [(119,p 0x1d39491ca41728e612729134618830c2),(238,p 0x1d314916a41324e610728d2c518828c2),(953,p 0x172d4914a41320e60e728d24418820c2),(238,p 0x5ca52488e730b1c318818c2)] ?_
  decide +kernel

theorem step13028 : Forces 15 137 12 [1,3,0,0,11,10,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step23454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23455⟩, step23456⟩, True.intro⟩, True.intro⟩, step23457⟩, True.intro⟩, True.intro⟩, step23458⟩, True.intro⟩, step23459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13029 : Forces 15 137 12 [1,3,0,0,0,10,11,6,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step13030 : Forces 15 137 12 [1,3,0,0,0,10,0,6,9,11,8,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step13031 : Forces 15 137 12 [1,3,0,0,0,10,0,6,9,0,8,11,5,2] [] Required := by
  refine priced 4998 [(128,p 0x3a729239482e51cc4d134618830c2),(513,p 0x2e5a9229482641cc3cd24418820c2),(128,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step5694 : Forces 15 137 11 [1,3,0,0,0,10,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13026⟩, step13027⟩, step13028⟩, True.intro⟩, step13029⟩, True.intro⟩, True.intro⟩, step13030⟩, True.intro⟩, step13031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5695 : Forces 15 137 11 [1,3,0,0,0,0,10,6,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b3a62922d4816a3934cf2c518828c2),(175,p 0x1d398b325a922d4814a39344d2c518828c2),(527,p 0xe9cc5972d4914a4113cd24418820c2),(351,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step5696 : Forces 15 137 11 [1,3,0,0,0,0,0,6,9,10,8,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0xe9cc58e62873125d54cf34618830c2),(91,p 0xe9cc58e62863125d34cf34618830c2),(91,p 0xe9cc58e628631255344f34518828c2),(363,p 0x74e62c73144d344d2c518828c2),(91,p 0x3a73164d13cd24418820c2),(273,p 0x3a73164d13cb24418820c2),(91,p 0x3a73164d13cb24318818c2),(91,p 0x318c)] ?_
  decide +kernel

theorem step5697 : Forces 15 137 11 [1,3,0,0,0,0,0,6,9,0,8,10,5,2] [] Required := by
  refine collision 7 9 11 13 15 ?_
  decide +kernel

theorem step2487 : Forces 15 137 10 [1,3,0,0,0,0,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step5690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5691⟩, step5692⟩, step5693⟩, step5694⟩, step5695⟩, True.intro⟩, True.intro⟩, step5696⟩, True.intro⟩, step5697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2488 : Forces 15 137 10 [1,3,0,0,0,0,0,6,0,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a7316398a2e5a5055344d2c518828c2)] ?_
  decide +kernel

theorem step2489 : Forces 15 137 10 [1,3,0,0,0,0,0,6,0,0,8,9,5,2] [] Required := by
  refine priced 10000 [(119,p 0xeba72505d34d134518828c2),(357,p 0xeb25a5055344f34518828c2),(119,p 0xeb25a5055344f2c518828c2),(238,p 0xbae52504d13cd24418820c2),(119,p 0xbaa4a504cf34b24318818c2),(477,p 0xba64a5044f34b24318818c2),(119,p 0xba64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step2490 : Forces 15 137 10 [1,3,0,0,0,0,0,6,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0x3aeb25a5055344f34518828c2),(2,p 0x3abae52504d13cd24418820c2),(2,p 0x2eaaa4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step2491 : Forces 15 137 10 [1,3,9,0,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 13 13 ?_
  decide +kernel

end Pure15L137
