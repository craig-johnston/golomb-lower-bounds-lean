import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5674 : Forces 15 137 11 [1,3,0,0,9,0,0,6,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a990628f34518828c2),(2,p 0x3a73165d729282688e628d24418820c2),(2,p 0x731855525282278c62891c318818c2)] ?_
  decide +kernel

theorem step5675 : Forces 15 137 11 [1,3,10,0,9,0,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b3ab9694134c831468a41852082902),(1,p 0x25291e318c)] ?_
  decide +kernel

theorem step5676 : Forces 15 137 11 [1,3,0,10,9,0,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3ac9694154c8314398834518828c2),(1,p 0x1d398b2eb949413447314318824418820c2)] ?_
  decide +kernel

theorem step12983 : Forces 15 137 12 [1,3,0,0,9,10,0,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23394 : Forces 15 137 13 [1,3,11,0,9,10,0,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step23395 : Forces 15 137 13 [1,3,11,12,9,10,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step23396 : Forces 15 137 13 [1,3,11,0,9,10,12,6,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(435,p 0x74e62ceae5a50292712930949468a41852082902),(652,p 0x3a73166d72d2812938949868a41852082902),(217,p 0xe98c5974c94a02108)] ?_
  decide +kernel

theorem step31919 : Forces 15 137 14 [1,3,11,0,9,10,0,6,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31920 : Forces 15 137 14 [1,3,11,13,9,10,0,6,12,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31921 : Forces 15 137 14 [1,3,11,0,9,10,13,6,12,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step31922 : Forces 15 137 14 [1,3,11,0,9,10,0,6,12,13,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xe9cc58e628a92730839468c41852082902),(1,p 0xc63039ce)] ?_
  decide +kernel

theorem step31923 : Forces 15 137 14 [1,3,11,0,9,10,0,6,12,0,8,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step23397 : Forces 15 137 13 [1,3,11,0,9,10,0,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31920⟩, True.intro⟩, True.intro⟩, step31921⟩, True.intro⟩, True.intro⟩, step31922⟩, True.intro⟩, step31923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23398 : Forces 15 137 13 [1,3,11,0,9,10,0,6,0,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step23399 : Forces 15 137 13 [1,3,11,0,9,10,0,6,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12984 : Forces 15 137 12 [1,3,11,0,9,10,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step23394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23395⟩, True.intro⟩, True.intro⟩, step23396⟩, True.intro⟩, step23397⟩, step23398⟩, True.intro⟩, step23399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12985 : Forces 15 137 12 [1,3,0,11,9,10,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc59d64b4a0a92730939441c834618830c2),(454,p 0xe9cc59d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12986 : Forces 15 137 12 [1,3,0,0,9,10,11,6,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ceae5a50292712930d2c518828c2),(1,p 0x74e62ccae5250252712930d2c418820c2)] ?_
  decide +kernel

theorem step23400 : Forces 15 137 13 [1,3,0,0,9,10,0,6,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31924 : Forces 15 137 14 [1,3,12,0,9,10,0,6,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31925 : Forces 15 137 14 [1,3,12,13,9,10,0,6,11,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31926 : Forces 15 137 14 [1,3,12,0,9,10,13,6,11,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step31927 : Forces 15 137 14 [1,3,12,0,9,10,0,6,11,13,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31928 : Forces 15 137 14 [1,3,12,0,9,10,0,6,11,0,8,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step23401 : Forces 15 137 13 [1,3,12,0,9,10,0,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31925⟩, True.intro⟩, True.intro⟩, step31926⟩, True.intro⟩, True.intro⟩, step31927⟩, True.intro⟩, step31928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23402 : Forces 15 137 13 [1,3,0,12,9,10,0,6,11,0,8,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23403 : Forces 15 137 13 [1,3,0,0,9,10,12,6,11,0,8,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1d398b3a5a922d4814a38d2c518828c2),(666,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step23404 : Forces 15 137 13 [1,3,0,0,9,10,0,6,11,12,8,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step23405 : Forces 15 137 13 [1,3,0,0,9,10,0,6,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12987 : Forces 15 137 12 [1,3,0,0,9,10,0,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step23400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23401⟩, step23402⟩, True.intro⟩, True.intro⟩, step23403⟩, True.intro⟩, True.intro⟩, step23404⟩, True.intro⟩, step23405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12988 : Forces 15 137 12 [1,3,0,0,9,10,0,6,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step12989 : Forces 15 137 12 [1,3,0,0,9,10,0,6,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step5677 : Forces 15 137 11 [1,3,0,0,9,10,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step12983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12984⟩, step12985⟩, True.intro⟩, True.intro⟩, step12986⟩, True.intro⟩, step12987⟩, step12988⟩, True.intro⟩, step12989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5678 : Forces 15 137 11 [1,3,0,0,9,0,10,6,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x1d398b3ab96940a49c992628f2c518828c2),(416,p 0x1d398b3ab96940a49c990628d2c518828c2),(417,p 0x1d398b2ea94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step12990 : Forces 15 137 12 [1,3,0,0,9,0,0,6,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step12991 : Forces 15 137 12 [1,3,11,0,9,0,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc59b2d4916a4134c831468a41852082902),(1,p 0x6318294a1e318c)] ?_
  decide +kernel

theorem step12992 : Forces 15 137 12 [1,3,0,11,9,0,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step23406 : Forces 15 137 13 [1,3,0,0,9,11,0,6,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23407 : Forces 15 137 13 [1,3,12,0,9,11,0,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step23408 : Forces 15 137 13 [1,3,0,12,9,11,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23409 : Forces 15 137 13 [1,3,0,0,9,11,12,6,10,0,8,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1d398b3a5a922d4814a38d2c518828c2),(666,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step23410 : Forces 15 137 13 [1,3,0,0,9,11,0,6,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step23411 : Forces 15 137 13 [1,3,0,0,9,11,0,6,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step12993 : Forces 15 137 12 [1,3,0,0,9,11,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step23406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23407⟩, step23408⟩, True.intro⟩, True.intro⟩, step23409⟩, True.intro⟩, True.intro⟩, step23410⟩, True.intro⟩, step23411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12994 : Forces 15 137 12 [1,3,0,0,9,0,11,6,10,0,8,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xe9cc59d2d4916a40a51c992628f2c518828c2),(2,p 0xe9cc59d2d4916a40a51c992628d2c518828c2),(1,p 0x3a73165ca52488e628b24418820c2)] ?_
  decide +kernel

theorem step12995 : Forces 15 137 12 [1,3,0,0,9,0,0,6,10,11,8,0,5,2] [] Required := by
  refine priced 10000 [(197,p 0xe9cc58e628731239882eb94629134618830c2),(42,p 0xe9cc58e628731239882ea92628f34518828c2),(15,p 0xe9cc58e628731239882e990628f34518828c2),(42,p 0x74e62c731431892e990628f34518828c2),(479,p 0x74e62c731431892a990628f34518828c2),(98,p 0x74e62c731431892a990628d2c518828c2)] ?_
  decide +kernel

theorem step12996 : Forces 15 137 12 [1,3,0,0,9,0,0,6,10,0,8,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5679 : Forces 15 137 11 [1,3,0,0,9,0,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step12990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12991⟩, step12992⟩, True.intro⟩, step12993⟩, step12994⟩, True.intro⟩, True.intro⟩, step12995⟩, True.intro⟩, step12996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5680 : Forces 15 137 11 [1,3,0,0,9,0,0,6,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a990628d2c518828c2)] ?_
  decide +kernel

theorem step5681 : Forces 15 137 11 [1,3,0,0,9,0,0,6,0,0,8,10,5,2] [] Required := by
  refine priced 9998 [(156,p 0x7592d282a992628f34518828c2),(469,p 0x7592d282a990628f34518828c2),(156,p 0x7592d282a990628f2c518828c2),(313,p 0x5d525282278c628b1c318818c2),(156,p 0x55325282278c628b1c318818c2),(312,p 0x55325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step2484 : Forces 15 137 10 [1,3,0,0,9,0,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step5674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5675⟩, step5676⟩, True.intro⟩, step5677⟩, step5678⟩, True.intro⟩, step5679⟩, step5680⟩, True.intro⟩, step5681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5682 : Forces 15 137 11 [1,3,0,0,0,9,0,6,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a49cc44f34518828c2),(2,p 0x3a73165d729282641cc3cd24418820c2),(2,p 0x731855525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12997 : Forces 15 137 12 [1,3,10,0,0,9,0,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step12998 : Forces 15 137 12 [1,3,10,11,0,9,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(351,p 0xe9cc59d5cb4a0a9273111ca40c51862883142),(175,p 0xe9cc5995cb4a0990730d18a40a51852882942),(1404,p 0x1d318b2ea92941120e61a2948),(1052,p 0x2a4a52)] ?_
  decide +kernel

theorem step23412 : Forces 15 137 13 [1,3,10,0,11,9,0,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step23413 : Forces 15 137 13 [1,3,10,12,11,9,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step23414 : Forces 15 137 13 [1,3,10,0,11,9,12,6,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(536,p 0x3a73167572d2812938949868a41852082902),(535,p 0x3a73166572d2812938949868a41852082902),(358,p 0xe98c5974c94a02108),(714,p 0x2a4a52)] ?_
  decide +kernel

theorem step39487 : Forces 15 137 16 [1,3,10,0,11,9,0,6,12,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39488 : Forces 15 137 16 [1,3,10,15,11,9,0,6,12,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41194 : Forces 15 137 17 [1,3,10,0,11,9,15,6,12,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41195 : Forces 15 137 17 [1,3,10,16,11,9,15,6,12,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step41196 : Forces 15 137 17 [1,3,10,0,11,9,15,6,12,16,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step41197 : Forces 15 137 17 [1,3,10,0,11,9,15,6,12,0,8,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step39489 : Forces 15 137 16 [1,3,10,0,11,9,15,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step41194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41196⟩, True.intro⟩, step41197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39490 : Forces 15 137 16 [1,3,10,0,11,9,0,6,12,15,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628992730839468a41852082902)] ?_
  decide +kernel

theorem step39491 : Forces 15 137 16 [1,3,10,0,11,9,0,6,12,0,8,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step36728 : Forces 15 137 15 [1,3,10,0,11,9,0,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39488⟩, True.intro⟩, True.intro⟩, step39489⟩, True.intro⟩, True.intro⟩, step39490⟩, True.intro⟩, step39491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31929 : Forces 15 137 14 [1,3,10,0,11,9,0,6,12,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36728
  decide +kernel

theorem step23415 : Forces 15 137 13 [1,3,10,0,11,9,0,6,12,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31929
  decide +kernel

theorem step23416 : Forces 15 137 13 [1,3,10,0,11,9,0,6,0,12,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step23417 : Forces 15 137 13 [1,3,10,0,11,9,0,6,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step12999 : Forces 15 137 12 [1,3,10,0,11,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step23412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23413⟩, True.intro⟩, True.intro⟩, step23414⟩, True.intro⟩, step23415⟩, step23416⟩, True.intro⟩, step23417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13000 : Forces 15 137 12 [1,3,10,0,0,9,11,6,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d5cb4a0524e25262268a41852082902),(1,p 0xe9cc5995ca4a04a4e25262268a41842082102)] ?_
  decide +kernel

theorem step23418 : Forces 15 137 13 [1,3,10,0,0,9,0,6,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step23419 : Forces 15 137 13 [1,3,10,12,0,9,0,6,11,0,8,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x3a731664b5245a904c939878c520528c2944),(527,p 0x3a73165cb5245a904c939878c520528c2944),(526,p 0x1d398b2e5a922d482641cc3462902946)] ?_
  decide +kernel

theorem step39492 : Forces 15 137 16 [1,3,10,0,12,9,0,6,11,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39493 : Forces 15 137 16 [1,3,10,15,12,9,0,6,11,0,8,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62ce9ca48b520b94730939439c8),(91,p 0x74e62ce98a48b520b92730939439c8),(91,p 0x74e62ce98a48b520a92730839439c8),(363,p 0x3a731674b5245a904c939841ca),(91,p 0x3a73165cb52452904c839839ca),(364,p 0x1d398b2e5a924c839839ca)] ?_
  decide +kernel

theorem step39494 : Forces 15 137 16 [1,3,10,0,12,9,15,6,11,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step39495 : Forces 15 137 16 [1,3,10,0,12,9,0,6,11,15,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628a92730839468a41852082902)] ?_
  decide +kernel

theorem step39496 : Forces 15 137 16 [1,3,10,0,12,9,0,6,11,0,8,15,5,2] [] Required := by
  refine priced 10002 [(714,p 0xe96a48b520992730839468a41852082902),(715,p 0xb96a48a520990730739458841842082102)] ?_
  decide +kernel

theorem step36729 : Forces 15 137 15 [1,3,10,0,12,9,0,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39493⟩, True.intro⟩, True.intro⟩, step39494⟩, True.intro⟩, True.intro⟩, step39495⟩, True.intro⟩, step39496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31930 : Forces 15 137 14 [1,3,10,0,12,9,0,6,11,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36729
  decide +kernel

theorem step23420 : Forces 15 137 13 [1,3,10,0,12,9,0,6,11,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31930
  decide +kernel

theorem step23421 : Forces 15 137 13 [1,3,10,0,0,9,12,6,11,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x6318294a162108),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step23422 : Forces 15 137 13 [1,3,10,0,0,9,0,6,11,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc51524e62268a41852082902)] ?_
  decide +kernel

theorem step23423 : Forces 15 137 13 [1,3,10,0,0,9,0,6,11,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step13001 : Forces 15 137 12 [1,3,10,0,0,9,0,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step23418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23419⟩, step23420⟩, True.intro⟩, step23421⟩, True.intro⟩, True.intro⟩, step23422⟩, True.intro⟩, step23423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13002 : Forces 15 137 12 [1,3,10,0,0,9,0,6,0,11,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step13003 : Forces 15 137 12 [1,3,10,0,0,9,0,6,0,0,8,11,5,2] [] Required := by
  refine priced 10000 [(1579,p 0x32a92941120e61e58841842082102),(526,p 0x2ea9294111ce61a2108),(527,p 0xaaa4a501ce71a2108),(1052,p 0x5532528162108)] ?_
  decide +kernel

theorem step5683 : Forces 15 137 11 [1,3,10,0,0,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step12997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12998⟩, step12999⟩, True.intro⟩, step13000⟩, True.intro⟩, step13001⟩, step13002⟩, True.intro⟩, step13003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5684 : Forces 15 137 11 [1,3,0,10,0,9,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x1d398b3ae98941728e626414834618830c2),(1,p 0x1d398b3ac96941524e622394834618830c2),(2,p 0x1d398b3ab96941524e622394834518828c2),(3,p 0x1d398b32b94941320e61e314824418820c2),(3,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step13004 : Forces 15 137 12 [1,3,0,0,10,9,0,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23424 : Forces 15 137 13 [1,3,11,0,10,9,0,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step23425 : Forces 15 137 13 [1,3,11,12,10,9,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step31931 : Forces 15 137 14 [1,3,11,0,10,9,12,6,0,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step31932 : Forces 15 137 14 [1,3,11,13,10,9,12,6,0,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step31933 : Forces 15 137 14 [1,3,11,0,10,9,12,6,13,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step31934 : Forces 15 137 14 [1,3,11,0,10,9,12,6,0,13,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step31935 : Forces 15 137 14 [1,3,11,0,10,9,12,6,0,0,8,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step23426 : Forces 15 137 13 [1,3,11,0,10,9,12,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31933⟩, step31934⟩, True.intro⟩, step31935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31936 : Forces 15 137 14 [1,3,11,0,10,9,0,6,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31937 : Forces 15 137 14 [1,3,11,13,10,9,0,6,12,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31938 : Forces 15 137 14 [1,3,11,0,10,9,13,6,12,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step31939 : Forces 15 137 14 [1,3,11,0,10,9,0,6,12,13,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31940 : Forces 15 137 14 [1,3,11,0,10,9,0,6,12,0,8,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step23427 : Forces 15 137 13 [1,3,11,0,10,9,0,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31937⟩, True.intro⟩, True.intro⟩, step31938⟩, True.intro⟩, True.intro⟩, step31939⟩, True.intro⟩, step31940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23428 : Forces 15 137 13 [1,3,11,0,10,9,0,6,0,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step23429 : Forces 15 137 13 [1,3,11,0,10,9,0,6,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13005 : Forces 15 137 12 [1,3,11,0,10,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step23424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23425⟩, True.intro⟩, True.intro⟩, step23426⟩, True.intro⟩, step23427⟩, step23428⟩, True.intro⟩, step23429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13006 : Forces 15 137 12 [1,3,0,11,10,9,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc59d64b4a0a92730939441c834618830c2),(454,p 0xe9cc59d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step13007 : Forces 15 137 12 [1,3,0,0,10,9,11,6,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ceae5a50292712930d2c518828c2),(1,p 0x74e62ccae5250252712930d2c418820c2)] ?_
  decide +kernel

theorem step23430 : Forces 15 137 13 [1,3,0,0,10,9,0,6,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31941 : Forces 15 137 14 [1,3,12,0,10,9,0,6,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31942 : Forces 15 137 14 [1,3,12,13,10,9,0,6,11,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31943 : Forces 15 137 14 [1,3,12,0,10,9,13,6,11,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step31944 : Forces 15 137 14 [1,3,12,0,10,9,0,6,11,13,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31945 : Forces 15 137 14 [1,3,12,0,10,9,0,6,11,0,8,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step23431 : Forces 15 137 13 [1,3,12,0,10,9,0,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31942⟩, True.intro⟩, True.intro⟩, step31943⟩, True.intro⟩, True.intro⟩, step31944⟩, True.intro⟩, step31945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23432 : Forces 15 137 13 [1,3,0,12,10,9,0,6,11,0,8,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23433 : Forces 15 137 13 [1,3,0,0,10,9,12,6,11,0,8,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1d398b3a5a922d4814a38d2c518828c2),(666,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step23434 : Forces 15 137 13 [1,3,0,0,10,9,0,6,11,12,8,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step23435 : Forces 15 137 13 [1,3,0,0,10,9,0,6,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13008 : Forces 15 137 12 [1,3,0,0,10,9,0,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step23430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23431⟩, step23432⟩, True.intro⟩, True.intro⟩, step23433⟩, True.intro⟩, True.intro⟩, step23434⟩, True.intro⟩, step23435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13009 : Forces 15 137 12 [1,3,0,0,10,9,0,6,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step13010 : Forces 15 137 12 [1,3,0,0,10,9,0,6,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step5685 : Forces 15 137 11 [1,3,0,0,10,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13005⟩, step13006⟩, True.intro⟩, True.intro⟩, step13007⟩, True.intro⟩, step13008⟩, step13009⟩, True.intro⟩, step13010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5686 : Forces 15 137 11 [1,3,0,0,0,9,10,6,0,0,8,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1d398b3ab96940a49c4a4c44f2c518828c2),(2,p 0x1d398b32b94940949c4a4c44d24418820c2),(1,p 0x318c2a4a522c91c318818c2)] ?_
  decide +kernel

theorem step13011 : Forces 15 137 12 [1,3,0,0,0,9,0,6,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step23436 : Forces 15 137 13 [1,3,11,0,0,9,0,6,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step23437 : Forces 15 137 13 [1,3,11,12,0,9,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x3a731664b5245a904c939878c520528c2944),(527,p 0x3a73165cb5245a904c939878c520528c2944),(526,p 0x1d398b2e5a922d482641cc3462902946)] ?_
  decide +kernel

theorem step31946 : Forces 15 137 14 [1,3,11,0,12,9,0,6,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31947 : Forces 15 137 14 [1,3,11,13,12,9,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31948 : Forces 15 137 14 [1,3,11,0,12,9,13,6,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52068841842082102),(1666,p 0x5294)] ?_
  decide +kernel

theorem step31949 : Forces 15 137 14 [1,3,11,0,12,9,0,6,10,13,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step31950 : Forces 15 137 14 [1,3,11,0,12,9,0,6,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step23438 : Forces 15 137 13 [1,3,11,0,12,9,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31947⟩, True.intro⟩, True.intro⟩, step31948⟩, True.intro⟩, True.intro⟩, step31949⟩, True.intro⟩, step31950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23439 : Forces 15 137 13 [1,3,11,0,0,9,12,6,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x6318294a162108),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step23440 : Forces 15 137 13 [1,3,11,0,0,9,0,6,10,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc51524e62268a41852082902)] ?_
  decide +kernel

theorem step23441 : Forces 15 137 13 [1,3,11,0,0,9,0,6,10,0,8,12,5,2] [] Required := by
  refine priced 10000 [(690,p 0x192d4914a41320e61e68841842082102),(344,p 0x172d4914a41320e61e68841842082102),(690,p 0x172d4914a41120e61a58841842082102),(345,p 0xa94a4911ce61a2108)] ?_
  decide +kernel

theorem step13012 : Forces 15 137 12 [1,3,11,0,0,9,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step23436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23437⟩, step23438⟩, True.intro⟩, step23439⟩, True.intro⟩, True.intro⟩, step23440⟩, True.intro⟩, step23441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13013 : Forces 15 137 12 [1,3,0,11,0,9,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23442 : Forces 15 137 13 [1,3,0,0,11,9,0,6,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23443 : Forces 15 137 13 [1,3,12,0,11,9,0,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step23444 : Forces 15 137 13 [1,3,0,12,11,9,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23445 : Forces 15 137 13 [1,3,0,0,11,9,12,6,10,0,8,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1d398b3a5a922d4814a38d2c518828c2),(666,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step23446 : Forces 15 137 13 [1,3,0,0,11,9,0,6,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step23447 : Forces 15 137 13 [1,3,0,0,11,9,0,6,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step13014 : Forces 15 137 12 [1,3,0,0,11,9,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step23442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23443⟩, step23444⟩, True.intro⟩, True.intro⟩, step23445⟩, True.intro⟩, True.intro⟩, step23446⟩, True.intro⟩, step23447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13015 : Forces 15 137 12 [1,3,0,0,0,9,11,6,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step13016 : Forces 15 137 12 [1,3,0,0,0,9,0,6,10,11,8,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step13017 : Forces 15 137 12 [1,3,0,0,0,9,0,6,10,0,8,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5687 : Forces 15 137 11 [1,3,0,0,0,9,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13012⟩, step13013⟩, step13014⟩, True.intro⟩, step13015⟩, True.intro⟩, True.intro⟩, step13016⟩, True.intro⟩, step13017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5688 : Forces 15 137 11 [1,3,0,0,0,9,0,6,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a49cc44d2c518828c2)] ?_
  decide +kernel

theorem step5689 : Forces 15 137 11 [1,3,0,0,0,9,0,6,0,0,8,10,5,2] [] Required := by
  refine priced 10003 [(95,p 0x75d35282e51cc4d134618830c2),(191,p 0x75d31282a49cc4cf34618830c2),(333,p 0x6d729282641cc3cd24418820c2),(333,p 0x5d729282641cc3cd24418820c2),(858,p 0x5d325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step2485 : Forces 15 137 10 [1,3,0,0,0,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step5682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5683⟩, step5684⟩, step5685⟩, True.intro⟩, step5686⟩, True.intro⟩, step5687⟩, step5688⟩, True.intro⟩, step5689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2486 : Forces 15 137 10 [1,3,0,0,0,0,9,6,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(632,p 0x3a73167572d2814939344f2c518828c2),(157,p 0x3a73167572d2814939344d2c518828c2),(316,p 0x3a73165d7292812939344b24418820c2),(106,p 0x3a73165d525281293913cb24418820c2),(52,p 0x3a73165d525281293913cb24318818c2),(53,p 0x18c61525291a294a1c318818c2)] ?_
  decide +kernel

end Pure15L137
