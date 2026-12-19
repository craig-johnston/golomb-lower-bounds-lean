import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5530 : Forces 15 137 11 [1,3,0,0,8,0,0,6,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a990628f34518828c2),(2,p 0x3a73165d729282688e628d24418820c2),(2,p 0x731855525282278c62891c318818c2)] ?_
  decide +kernel

theorem step5531 : Forces 15 137 11 [1,3,10,0,8,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b3ab9694134c831468a41852082902),(1,p 0x25291e318c)] ?_
  decide +kernel

theorem step5532 : Forces 15 137 11 [1,3,0,10,8,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x1d398b3ac9694154c8314398834518828c2),(1,p 0x1d398b2eb9494134c831439882c518828c2)] ?_
  decide +kernel

theorem step12605 : Forces 15 137 12 [1,3,0,0,8,10,0,6,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step22854 : Forces 15 137 13 [1,3,11,0,8,10,0,6,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step22855 : Forces 15 137 13 [1,3,11,12,8,10,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step22856 : Forces 15 137 13 [1,3,11,0,8,10,12,6,0,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step22857 : Forces 15 137 13 [1,3,11,0,8,10,0,6,12,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step22858 : Forces 15 137 13 [1,3,11,0,8,10,0,6,0,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step22859 : Forces 15 137 13 [1,3,11,0,8,10,0,6,0,0,9,12,5,2] [] Required := by
  refine priced 3 [(1,p 0x2ea9294111ce6162106)] ?_
  decide +kernel

theorem step12606 : Forces 15 137 12 [1,3,11,0,8,10,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step22854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22855⟩, True.intro⟩, True.intro⟩, step22856⟩, True.intro⟩, step22857⟩, step22858⟩, True.intro⟩, step22859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12607 : Forces 15 137 12 [1,3,0,11,8,10,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0xe9cc59d64b4a0a92730939441c834618830c2),(313,p 0xe9cc59d64b4a0a92730839439c834518828c2),(312,p 0xe9cc59d5cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12608 : Forces 15 137 12 [1,3,0,0,8,10,11,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(370,p 0xe9cc59d5cb4a0524e252612928d2c518828c2),(185,p 0x1d358b2e992940b1c318818c2),(185,p 0x1d318b2e99294091c318818c2)] ?_
  decide +kernel

theorem step22860 : Forces 15 137 13 [1,3,0,0,8,10,0,6,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31562 : Forces 15 137 14 [1,3,12,0,8,10,0,6,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31563 : Forces 15 137 14 [1,3,12,13,8,10,0,6,11,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31564 : Forces 15 137 14 [1,3,12,0,8,10,13,6,11,0,9,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xe9cc59b2d4916a40a51c68a41852082902),(526,p 0x1cc60a5282108)] ?_
  decide +kernel

theorem step31565 : Forces 15 137 14 [1,3,12,0,8,10,0,6,11,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31566 : Forces 15 137 14 [1,3,12,0,8,10,0,6,11,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step22861 : Forces 15 137 13 [1,3,12,0,8,10,0,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31563⟩, True.intro⟩, True.intro⟩, step31564⟩, True.intro⟩, True.intro⟩, step31565⟩, True.intro⟩, step31566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22862 : Forces 15 137 13 [1,3,0,12,8,10,0,6,11,0,9,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step22863 : Forces 15 137 13 [1,3,0,0,8,10,12,6,11,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step22864 : Forces 15 137 13 [1,3,0,0,8,10,0,6,11,12,9,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step22865 : Forces 15 137 13 [1,3,0,0,8,10,0,6,11,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step12609 : Forces 15 137 12 [1,3,0,0,8,10,0,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step22860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22861⟩, step22862⟩, True.intro⟩, True.intro⟩, step22863⟩, True.intro⟩, True.intro⟩, step22864⟩, True.intro⟩, step22865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12610 : Forces 15 137 12 [1,3,0,0,8,10,0,6,0,11,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step12611 : Forces 15 137 12 [1,3,0,0,8,10,0,6,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step5533 : Forces 15 137 11 [1,3,0,0,8,10,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12606⟩, step12607⟩, True.intro⟩, True.intro⟩, step12608⟩, True.intro⟩, step12609⟩, step12610⟩, True.intro⟩, step12611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5534 : Forces 15 137 11 [1,3,0,0,8,0,10,6,0,0,9,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x1d398b3ab96940a49c992628f2c518828c2),(1,p 0x1d398b3ab96940a49c990628d2c518828c2),(1,p 0x1d398b36b94940a49c990628d2c518828c2),(1,p 0x1d398b2ea92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step12612 : Forces 15 137 12 [1,3,0,0,8,0,0,6,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step12613 : Forces 15 137 12 [1,3,11,0,8,0,0,6,10,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc59b2d4916a4134c831468a41852082902),(1,p 0x6318294a1e318c)] ?_
  decide +kernel

theorem step12614 : Forces 15 137 12 [1,3,0,11,8,0,0,6,10,0,9,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0xe9cc59d394918a4154c9314418834618830c2),(303,p 0xe9cc59d314916a4154c831439882c518828c2),(303,p 0xe9cc59b2d4916a4134c831439882c518828c2),(303,p 0xe9cc5992d4916a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step22866 : Forces 15 137 13 [1,3,0,0,8,11,0,6,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step22867 : Forces 15 137 13 [1,3,12,0,8,11,0,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step22868 : Forces 15 137 13 [1,3,0,12,8,11,0,6,10,0,9,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step22869 : Forces 15 137 13 [1,3,0,0,8,11,12,6,10,0,9,0,5,2] [] Required := by
  refine priced 10000 [(789,p 0x1d398b3a5a922d4814a38f2c518828c2),(264,p 0xe9cc5972d4914a40d24418820c2),(263,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step22870 : Forces 15 137 13 [1,3,0,0,8,11,0,6,10,12,9,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step22871 : Forces 15 137 13 [1,3,0,0,8,11,0,6,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12615 : Forces 15 137 12 [1,3,0,0,8,11,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step22866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22867⟩, step22868⟩, True.intro⟩, True.intro⟩, step22869⟩, True.intro⟩, True.intro⟩, step22870⟩, True.intro⟩, step22871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12616 : Forces 15 137 12 [1,3,0,0,8,0,11,6,10,0,9,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xe9cc59d2d4916a40a51c992628f2c518828c2),(2,p 0xe9cc59d2d4916a40a51c992628d2c518828c2),(1,p 0x3a73165ca52488e628b24418820c2)] ?_
  decide +kernel

theorem step12617 : Forces 15 137 12 [1,3,0,0,8,0,0,6,10,11,9,0,5,2] [] Required := by
  refine priced 10000 [(197,p 0xe9cc58e628731239882eb94629134618830c2),(42,p 0xe9cc58e628731239882ea92628f34518828c2),(15,p 0xe9cc58e628731239882e990628f34518828c2),(42,p 0x74e62c731431892e990628f34518828c2),(479,p 0x74e62c731431892a990628f34518828c2),(98,p 0x74e62c731431892a990628d2c518828c2)] ?_
  decide +kernel

theorem step12618 : Forces 15 137 12 [1,3,0,0,8,0,0,6,10,0,9,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5535 : Forces 15 137 11 [1,3,0,0,8,0,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12613⟩, step12614⟩, True.intro⟩, step12615⟩, step12616⟩, True.intro⟩, True.intro⟩, step12617⟩, True.intro⟩, step12618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5536 : Forces 15 137 11 [1,3,0,0,8,0,0,6,0,10,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a990628d2c518828c2)] ?_
  decide +kernel

theorem step5537 : Forces 15 137 11 [1,3,0,0,8,0,0,6,0,0,9,10,5,2] [] Required := by
  refine priced 9998 [(156,p 0x7592d282a992628f34518828c2),(469,p 0x7592d282a990628f34518828c2),(156,p 0x7592d282a990628f2c518828c2),(313,p 0x5d525282278c628b1c318818c2),(156,p 0x55325282278c628b1c318818c2),(312,p 0x55325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step2452 : Forces 15 137 10 [1,3,0,0,8,0,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step5530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5531⟩, step5532⟩, True.intro⟩, step5533⟩, step5534⟩, True.intro⟩, step5535⟩, step5536⟩, True.intro⟩, step5537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5538 : Forces 15 137 11 [1,3,0,0,8,0,0,6,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a990628f34518828c2),(2,p 0x1d5d729282688e628d24418820c2),(2,p 0x1755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step5539 : Forces 15 137 11 [1,3,10,0,8,0,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step12619 : Forces 15 137 12 [1,3,0,10,8,0,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac9694154c8314398834518828c2),(2,p 0xeaeb949413447314318824418820c2),(2,p 0x5d55494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step12620 : Forces 15 137 12 [1,3,11,10,8,0,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step12621 : Forces 15 137 12 [1,3,0,10,8,11,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(111,p 0x75d74c4a0a94730939441c834618830c2),(556,p 0x75d64b4a0a92730839441c834618830c2),(222,p 0x75d5cb4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step12622 : Forces 15 137 12 [1,3,0,10,8,0,11,6,0,0,0,9,5,2] [] Required := by
  refine priced 40 [(3,p 0x75d5cb4a0524e4c831441882c518828c2),(1,p 0x75954a4a04a4e44731431882c518828c2),(4,p 0xbaa992940631818c6)] ?_
  decide +kernel

theorem step22872 : Forces 15 137 13 [1,3,0,10,8,0,0,6,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step22873 : Forces 15 137 13 [1,3,12,10,8,0,0,6,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22874 : Forces 15 137 13 [1,3,0,10,8,12,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 12 [(1,p 0x3ae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step22875 : Forces 15 137 13 [1,3,0,10,8,0,12,6,11,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step31567 : Forces 15 137 14 [1,3,0,10,8,0,0,6,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step31568 : Forces 15 137 14 [1,3,13,10,8,0,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31569 : Forces 15 137 14 [1,3,0,10,8,13,0,6,11,12,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step31570 : Forces 15 137 14 [1,3,0,10,8,0,13,6,11,12,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50b5a45ad04c831439882c518828c2),(477,p 0xb5ac318c1c318818c2),(952,p 0x318c)] ?_
  decide +kernel

theorem step31571 : Forces 15 137 14 [1,3,0,10,8,0,0,6,11,12,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step22876 : Forces 15 137 13 [1,3,0,10,8,0,0,6,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step31567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31568⟩, True.intro⟩, True.intro⟩, step31569⟩, step31570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22877 : Forces 15 137 13 [1,3,0,10,8,0,0,6,11,0,12,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d2d4916a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step12623 : Forces 15 137 12 [1,3,0,10,8,0,0,6,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step22872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22873⟩, True.intro⟩, True.intro⟩, step22874⟩, step22875⟩, True.intro⟩, True.intro⟩, step22876⟩, step22877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22878 : Forces 15 137 13 [1,3,0,10,8,0,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step22879 : Forces 15 137 13 [1,3,12,10,8,0,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22880 : Forces 15 137 13 [1,3,0,10,8,12,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step22881 : Forces 15 137 13 [1,3,0,10,8,0,12,6,0,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step22882 : Forces 15 137 13 [1,3,0,10,8,0,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step22883 : Forces 15 137 13 [1,3,0,10,8,0,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc9694154c8314398834518828c2),(2,p 0xb949413447314318824418820c2),(2,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step12624 : Forces 15 137 12 [1,3,0,10,8,0,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22879⟩, True.intro⟩, True.intro⟩, step22880⟩, step22881⟩, True.intro⟩, step22882⟩, True.intro⟩, step22883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12625 : Forces 15 137 12 [1,3,0,10,8,0,0,6,0,0,11,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ab9694134c831439882c518828c2)] ?_
  decide +kernel

theorem step5540 : Forces 15 137 11 [1,3,0,10,8,0,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step12619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12620⟩, True.intro⟩, True.intro⟩, step12621⟩, step12622⟩, True.intro⟩, step12623⟩, step12624⟩, step12625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12626 : Forces 15 137 12 [1,3,0,0,8,10,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e610728f34518828c2),(2,p 0xeaeb94941320e60e728d24418820c2),(2,p 0x5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step12627 : Forces 15 137 12 [1,3,11,0,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step12628 : Forces 15 137 12 [1,3,0,11,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(111,p 0x75d74c4a0a94730939441c834618830c2),(556,p 0x75d64b4a0a92730839441c834618830c2),(222,p 0x75d5cb4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step12629 : Forces 15 137 12 [1,3,0,0,8,10,11,6,0,0,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x3aeae5250292712930f2c518828c2),(2,p 0x1d5d5292812938d24318818c2),(1,p 0xbaa992940b1c318818c2)] ?_
  decide +kernel

theorem step22884 : Forces 15 137 13 [1,3,0,0,8,10,0,6,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step22885 : Forces 15 137 13 [1,3,12,0,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22886 : Forces 15 137 13 [1,3,0,12,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 12 [(1,p 0x3ae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step22887 : Forces 15 137 13 [1,3,0,0,8,10,12,6,11,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step22888 : Forces 15 137 13 [1,3,0,0,8,10,0,6,11,12,0,9,5,2] [] Required := by
  refine priced 10004 [(290,p 0x3a72d439691cb41728e614729134618830c2),(145,p 0x3a72d4396918b41528e612729134618830c2),(145,p 0x3a72d4396918b41528e612728f34618830c2),(1014,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step22889 : Forces 15 137 13 [1,3,0,0,8,10,0,6,11,0,12,9,5,2] [] Required := by
  refine priced 10006 [(370,p 0x1d39491aa41728e612729134618830c2),(186,p 0x1d394918a41524e612729134618830c2),(370,p 0xa52888e730b1c318818c2),(741,p 0x294a10738b1c318818c2)] ?_
  decide +kernel

theorem step12630 : Forces 15 137 12 [1,3,0,0,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step22884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22885⟩, step22886⟩, True.intro⟩, True.intro⟩, step22887⟩, True.intro⟩, True.intro⟩, step22888⟩, step22889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22890 : Forces 15 137 13 [1,3,0,0,8,10,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step22891 : Forces 15 137 13 [1,3,12,0,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22892 : Forces 15 137 13 [1,3,0,12,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step22893 : Forces 15 137 13 [1,3,0,0,8,10,12,6,0,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step22894 : Forces 15 137 13 [1,3,0,0,8,10,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step22895 : Forces 15 137 13 [1,3,0,0,8,10,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step12631 : Forces 15 137 12 [1,3,0,0,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22891⟩, step22892⟩, True.intro⟩, True.intro⟩, step22893⟩, True.intro⟩, step22894⟩, True.intro⟩, step22895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12632 : Forces 15 137 12 [1,3,0,0,8,10,0,6,0,0,11,9,5,2] [] Required := by
  refine priced 10006 [(556,p 0x3ae98941524e612729134618830c2),(1111,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step5541 : Forces 15 137 11 [1,3,0,0,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step12626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12627⟩, step12628⟩, True.intro⟩, True.intro⟩, step12629⟩, True.intro⟩, step12630⟩, step12631⟩, step12632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5542 : Forces 15 137 11 [1,3,0,0,8,0,10,6,0,0,0,9,5,2] [] Required := by
  refine collision 6 8 11 14 16 ?_
  decide +kernel

theorem step5543 : Forces 15 137 11 [1,3,0,0,8,0,0,6,10,0,0,9,5,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step12633 : Forces 15 137 12 [1,3,0,0,8,0,0,6,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step12634 : Forces 15 137 12 [1,3,11,0,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step22896 : Forces 15 137 13 [1,3,0,11,8,0,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step22897 : Forces 15 137 13 [1,3,12,11,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22898 : Forces 15 137 13 [1,3,0,11,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step22899 : Forces 15 137 13 [1,3,0,11,8,0,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d45cb4a0524e4c831439882c518828c2),(555,p 0x3a6ad45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step22900 : Forces 15 137 13 [1,3,0,11,8,0,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 9996 [(169,p 0x3a72d4396918b415549314418834618830c2),(339,p 0x3a72d4316916b4154c8314398834518828c2),(339,p 0x3a72d42d6916b4154c831439882c518828c2),(509,p 0xb5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step22901 : Forces 15 137 13 [1,3,0,11,8,0,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc9694154c8314398834518828c2),(2,p 0xb949413447314318824418820c2),(2,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step12635 : Forces 15 137 12 [1,3,0,11,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22897⟩, True.intro⟩, True.intro⟩, step22898⟩, step22899⟩, True.intro⟩, step22900⟩, True.intro⟩, step22901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22902 : Forces 15 137 13 [1,3,0,0,8,11,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step22903 : Forces 15 137 13 [1,3,12,0,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22904 : Forces 15 137 13 [1,3,0,12,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step31572 : Forces 15 137 14 [1,3,0,0,8,11,12,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step31573 : Forces 15 137 14 [1,3,13,0,8,11,12,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31574 : Forces 15 137 14 [1,3,0,13,8,11,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8c96940a49c4a4c34518828c2),(1,p 0x74e5a8b94940a49c4a4c34518828c2),(2,p 0x4a52)] ?_
  decide +kernel

theorem step31575 : Forces 15 137 14 [1,3,0,0,8,11,12,6,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step31576 : Forces 15 137 14 [1,3,0,0,8,11,12,6,0,10,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step22905 : Forces 15 137 13 [1,3,0,0,8,11,12,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31573⟩, step31574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31575⟩, True.intro⟩, step31576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22906 : Forces 15 137 13 [1,3,0,0,8,11,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 10004 [(290,p 0x3a72d439691cb41728e614729134618830c2),(145,p 0x3a72d4396918b41528e612729134618830c2),(145,p 0x3a72d4396918b41528e612728f34618830c2),(1014,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step22907 : Forces 15 137 13 [1,3,0,0,8,11,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step12636 : Forces 15 137 12 [1,3,0,0,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22903⟩, step22904⟩, True.intro⟩, True.intro⟩, step22905⟩, True.intro⟩, step22906⟩, True.intro⟩, step22907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22908 : Forces 15 137 13 [1,3,0,0,8,0,11,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step22909 : Forces 15 137 13 [1,3,12,0,8,0,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22910 : Forces 15 137 13 [1,3,0,12,8,0,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d45cb4a0524e4c831439882c518828c2),(555,p 0x3a6ad45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step31577 : Forces 15 137 14 [1,3,0,0,8,12,11,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step31578 : Forces 15 137 14 [1,3,13,0,8,12,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31579 : Forces 15 137 14 [1,3,0,13,8,12,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8c96940a49c4a4c34518828c2),(1,p 0x74e5a8b94940a49c4a4c34518828c2),(2,p 0x4a52)] ?_
  decide +kernel

theorem step31580 : Forces 15 137 14 [1,3,0,0,8,12,11,6,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step31581 : Forces 15 137 14 [1,3,0,0,8,12,11,6,0,10,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step22911 : Forces 15 137 13 [1,3,0,0,8,12,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31578⟩, step31579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31580⟩, True.intro⟩, step31581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22912 : Forces 15 137 13 [1,3,0,0,8,0,11,6,12,10,0,9,5,2] [] Required := by
  refine priced 9996 [(128,p 0x1d396a18b48b5a0a92628f2c518828c2),(257,p 0x1d396a18b48b5a0990628f2c518828c2),(256,p 0x1d396a16b48b5a0990628f2c518828c2),(256,p 0x1d396a16b48b5a0990628d2c518828c2),(641,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step22913 : Forces 15 137 13 [1,3,0,0,8,0,11,6,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step12637 : Forces 15 137 12 [1,3,0,0,8,0,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22909⟩, step22910⟩, True.intro⟩, step22911⟩, True.intro⟩, True.intro⟩, step22912⟩, True.intro⟩, step22913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12638 : Forces 15 137 12 [1,3,0,0,8,0,0,6,11,10,0,9,5,2] [] Required := by
  refine priced 10005 [(253,p 0x74e5a872d239682ea94629334618830c2),(50,p 0x74e5a872d235682aa92629134618830c2),(354,p 0x74e5a862d22d682a990628d2c518828c2),(1060,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step12639 : Forces 15 137 12 [1,3,0,0,8,0,0,6,0,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step5544 : Forces 15 137 11 [1,3,0,0,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step12633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12634⟩, step12635⟩, True.intro⟩, step12636⟩, step12637⟩, True.intro⟩, step12638⟩, True.intro⟩, step12639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5545 : Forces 15 137 11 [1,3,0,0,8,0,0,6,0,0,10,9,5,2] [] Required := by
  refine priced 9998 [(156,p 0x7592d282a992628f34518828c2),(469,p 0x7592d282a990628f34518828c2),(156,p 0x7592d282a990628f2c518828c2),(313,p 0x5d525282278c628b1c318818c2),(156,p 0x55325282278c628b1c318818c2),(312,p 0x55325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step2453 : Forces 15 137 10 [1,3,0,0,8,0,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step5538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5539⟩, step5540⟩, True.intro⟩, step5541⟩, step5542⟩, True.intro⟩, step5543⟩, step5544⟩, step5545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2454 : Forces 15 137 10 [1,3,0,0,0,8,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a49cc44f34518828c2),(2,p 0x75d5d729282641cc3cd24418820c2),(2,p 0x75755525282239cc3491c318818c2)] ?_
  decide +kernel

end Pure15L137
