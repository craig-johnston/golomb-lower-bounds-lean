import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11233 : Forces 15 137 12 [1,3,0,0,0,6,0,8,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d282a49cc44f34518828c2),(2,p 0xe9cc59729282641cc3cd24418820c2),(2,p 0x1cc61525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step20920 : Forces 15 137 13 [1,3,11,0,0,6,0,8,0,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step20921 : Forces 15 137 13 [1,3,11,12,0,6,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x74e62c73145cb4a0a9473111ca40c51862883142),(435,p 0x74e62cb94941120e61a3148),(869,p 0x74c62ca94941120e61a2948)] ?_
  decide +kernel

theorem step30583 : Forces 15 137 14 [1,3,11,0,12,6,0,8,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step30584 : Forces 15 137 14 [1,3,11,13,12,6,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step30585 : Forces 15 137 14 [1,3,11,0,12,6,13,8,0,10,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step30586 : Forces 15 137 14 [1,3,11,0,12,6,0,8,13,10,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step30587 : Forces 15 137 14 [1,3,11,0,12,6,0,8,0,10,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step20922 : Forces 15 137 13 [1,3,11,0,12,6,0,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step30583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30584⟩, True.intro⟩, True.intro⟩, step30585⟩, True.intro⟩, step30586⟩, True.intro⟩, True.intro⟩, step30587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30588 : Forces 15 137 14 [1,3,11,0,0,6,12,8,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step30589 : Forces 15 137 14 [1,3,11,13,0,6,12,8,0,10,9,0,5,2] [] Required := by
  refine priced 10003 [(444,p 0x3a7316398a325a502d271493111ca40c51862883142),(223,p 0x3a7316398a2e5a5029271293111ca40c51852882942),(889,p 0x3a63165494a0314a)] ?_
  decide +kernel

theorem step30590 : Forces 15 137 14 [1,3,11,0,13,6,12,8,0,10,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step30591 : Forces 15 137 14 [1,3,11,0,0,6,12,8,13,10,9,0,5,2] [] Required := by
  refine priced 40 [(1,p 0xe9cc58e628731231882678c41862083102),(2,p 0x74e62c731431892278c41852082902),(1,p 0x3a7316318a1e58841842082102)] ?_
  decide +kernel

theorem step30592 : Forces 15 137 14 [1,3,11,0,0,6,12,8,0,10,9,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step20923 : Forces 15 137 13 [1,3,11,0,0,6,12,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step30588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30589⟩, step30590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30591⟩, True.intro⟩, True.intro⟩, step30592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20924 : Forces 15 137 13 [1,3,11,0,0,6,0,8,12,10,9,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step20925 : Forces 15 137 13 [1,3,11,0,0,6,0,8,0,10,9,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step11234 : Forces 15 137 12 [1,3,11,0,0,6,0,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step20920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20921⟩, step20922⟩, True.intro⟩, step20923⟩, True.intro⟩, step20924⟩, True.intro⟩, True.intro⟩, step20925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11235 : Forces 15 137 12 [1,3,0,11,0,6,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc58e628c96941528e622394834618828c2),(1,p 0xe9cc58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step20926 : Forces 15 137 13 [1,3,0,0,11,6,0,8,0,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step30593 : Forces 15 137 14 [1,3,12,0,11,6,0,8,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step30594 : Forces 15 137 14 [1,3,12,13,11,6,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step30595 : Forces 15 137 14 [1,3,12,0,11,6,13,8,0,10,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step30596 : Forces 15 137 14 [1,3,12,0,11,6,0,8,13,10,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step30597 : Forces 15 137 14 [1,3,12,0,11,6,0,8,0,10,9,13,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0a92730839478c41852082902),(2,p 0x5ca4a0990730739468841842082102),(2,p 0x2a4a504473982108)] ?_
  decide +kernel

theorem step20927 : Forces 15 137 13 [1,3,12,0,11,6,0,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step30593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30594⟩, True.intro⟩, True.intro⟩, step30595⟩, True.intro⟩, step30596⟩, True.intro⟩, True.intro⟩, step30597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20928 : Forces 15 137 13 [1,3,0,12,11,6,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step20929 : Forces 15 137 13 [1,3,0,0,11,6,12,8,0,10,9,0,5,2] [] Required := by
  refine priced 10000 [(217,p 0x74e62c731464b4a05a4e292612929134618830c2),(218,p 0x3a7316398a2e5a50292712930f34518828c2),(652,p 0x3a7316398a2e5a50252712930d2c418820c2)] ?_
  decide +kernel

theorem step20930 : Forces 15 137 13 [1,3,0,0,11,6,0,8,12,10,9,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20931 : Forces 15 137 13 [1,3,0,0,11,6,0,8,0,10,9,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step11236 : Forces 15 137 12 [1,3,0,0,11,6,0,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step20926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20927⟩, step20928⟩, True.intro⟩, True.intro⟩, step20929⟩, True.intro⟩, step20930⟩, True.intro⟩, True.intro⟩, step20931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11237 : Forces 15 137 12 [1,3,0,0,0,6,11,8,0,10,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step11238 : Forces 15 137 12 [1,3,0,0,0,6,0,8,11,10,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step11239 : Forces 15 137 12 [1,3,0,0,0,6,0,8,0,10,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5008 : Forces 15 137 11 [1,3,0,0,0,6,0,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step11233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11234⟩, step11235⟩, step11236⟩, True.intro⟩, step11237⟩, True.intro⟩, step11238⟩, True.intro⟩, True.intro⟩, step11239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5009 : Forces 15 137 11 [1,3,0,0,0,6,0,8,0,0,9,10,5,2] [] Required := by
  refine priced 10003 [(95,p 0x75d35282e51cc4d134618830c2),(191,p 0x75d31282a49cc4cf34618830c2),(333,p 0x6d729282641cc3cd24418820c2),(333,p 0x5d729282641cc3cd24418820c2),(858,p 0x5d325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step5010 : Forces 15 137 11 [1,3,0,0,0,6,0,8,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5011 : Forces 15 137 11 [1,3,10,0,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step11240 : Forces 15 137 12 [1,3,0,10,0,6,0,8,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11241 : Forces 15 137 12 [1,3,11,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step11242 : Forces 15 137 12 [1,3,0,10,11,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(172,p 0x75d74c4a0a94730939441c834618830c2),(173,p 0x75d64b4a0a94730939441c834618830c2),(172,p 0x75d64b4a0a92730939441c834618830c2),(345,p 0x75d64b4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step11243 : Forces 15 137 12 [1,3,0,10,0,6,11,8,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(833,p 0x75954a4a0524e252622394824418820c2),(834,p 0x3acaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step20932 : Forces 15 137 13 [1,3,0,10,0,6,0,8,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step20933 : Forces 15 137 13 [1,3,12,10,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20934 : Forces 15 137 13 [1,3,0,10,12,6,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 9997 [(417,p 0x3ae9ca48b520a92730939441c834618830c2),(416,p 0x3ae98a48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step20935 : Forces 15 137 13 [1,3,0,10,0,6,12,8,11,0,0,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae529229481e314824418820c2),(1666,p 0x5ca528294a),(1667,p 0x5294)] ?_
  decide +kernel

theorem step30598 : Forces 15 137 14 [1,3,0,10,0,6,0,8,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30599 : Forces 15 137 14 [1,3,13,10,0,6,0,8,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30600 : Forces 15 137 14 [1,3,0,10,13,6,0,8,11,12,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step30601 : Forces 15 137 14 [1,3,0,10,0,6,13,8,11,12,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step30602 : Forces 15 137 14 [1,3,0,10,0,6,0,8,11,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step20936 : Forces 15 137 13 [1,3,0,10,0,6,0,8,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step30598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30599⟩, True.intro⟩, step30600⟩, True.intro⟩, step30601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20937 : Forces 15 137 13 [1,3,0,10,0,6,0,8,11,0,12,9,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1d394918a41528e626414834618830c2),(218,p 0x1d314916a41324e622394834518828c2),(217,p 0x192d4914a41320e61e314824418820c2),(652,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11244 : Forces 15 137 12 [1,3,0,10,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step20932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20933⟩, True.intro⟩, step20934⟩, True.intro⟩, step20935⟩, True.intro⟩, True.intro⟩, step20936⟩, step20937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20938 : Forces 15 137 13 [1,3,0,10,0,6,0,8,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step20939 : Forces 15 137 13 [1,3,12,10,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20940 : Forces 15 137 13 [1,3,0,10,12,6,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 10000 [(341,p 0x3a72d464b4a0a94730939441c834618830c2),(114,p 0x3a72d464b4a0a92730839439c834618830c2),(340,p 0x3a72d464b4a0a92730839439c834518828c2),(114,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step20941 : Forces 15 137 13 [1,3,0,10,0,6,12,8,0,11,0,9,5,2] [] Required := by
  refine priced 9999 [(185,p 0x3a72d464b4a0524e292626414834618830c2),(371,p 0x3a72d45ca4a0524e252622394824418820c2),(925,p 0x1d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step30603 : Forces 15 137 14 [1,3,0,10,0,6,0,8,12,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30604 : Forces 15 137 14 [1,3,13,10,0,6,0,8,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30605 : Forces 15 137 14 [1,3,0,10,13,6,0,8,12,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step30606 : Forces 15 137 14 [1,3,0,10,0,6,13,8,12,11,0,9,5,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d2316826414834618830c2),(167,p 0x3a62d42d691e314824418820c2),(833,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30607 : Forces 15 137 14 [1,3,0,10,0,6,0,8,12,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step20942 : Forces 15 137 13 [1,3,0,10,0,6,0,8,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step30603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30604⟩, True.intro⟩, step30605⟩, True.intro⟩, step30606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20943 : Forces 15 137 13 [1,3,0,10,0,6,0,8,0,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11245 : Forces 15 137 12 [1,3,0,10,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step20938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20939⟩, True.intro⟩, step20940⟩, True.intro⟩, step20941⟩, True.intro⟩, step20942⟩, True.intro⟩, step20943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11246 : Forces 15 137 12 [1,3,0,10,0,6,0,8,0,0,11,9,5,2] [] Required := by
  refine priced 9997 [(376,p 0x3ae98941528e626414834618830c2),(54,p 0x3ab94941324e61e314824418820c2),(269,p 0x32b94941320e61e314824418820c2),(215,p 0x32a94941320e61e314824418820c2),(108,p 0x32a92941320e61e314824418820c2),(53,p 0x2ea92941320e61e314824418820c2),(215,p 0x2ea92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step5012 : Forces 15 137 11 [1,3,0,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step11240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11241⟩, True.intro⟩, step11242⟩, True.intro⟩, step11243⟩, True.intro⟩, step11244⟩, step11245⟩, step11246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5013 : Forces 15 137 11 [1,3,0,0,10,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 11 14 16 ?_
  decide +kernel

theorem step5014 : Forces 15 137 11 [1,3,0,0,0,6,10,8,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 11 14 16 ?_
  decide +kernel

theorem step11247 : Forces 15 137 12 [1,3,0,0,0,6,0,8,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a49cc44f34518828c2),(2,p 0xeae5a9229482641cc3cd24418820c2),(2,p 0x5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step11248 : Forces 15 137 12 [1,3,11,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step20944 : Forces 15 137 13 [1,3,0,11,0,6,0,8,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step20945 : Forces 15 137 13 [1,3,12,11,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20946 : Forces 15 137 13 [1,3,0,11,12,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step20947 : Forces 15 137 13 [1,3,0,11,0,6,12,8,10,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step30608 : Forces 15 137 14 [1,3,0,11,0,6,0,8,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30609 : Forces 15 137 14 [1,3,13,11,0,6,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30610 : Forces 15 137 14 [1,3,0,11,13,6,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step30611 : Forces 15 137 14 [1,3,0,11,0,6,13,8,10,12,0,9,5,2] [] Required := by
  refine priced 10002 [(238,p 0x74e5a872d22d6826414834618830c2),(476,p 0x3a62d42d691e394824418820c2),(715,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30612 : Forces 15 137 14 [1,3,0,11,0,6,0,8,10,12,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step20948 : Forces 15 137 13 [1,3,0,11,0,6,0,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step30608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30609⟩, True.intro⟩, step30610⟩, True.intro⟩, step30611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20949 : Forces 15 137 13 [1,3,0,11,0,6,0,8,10,0,12,9,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1d394918a41528e626414834618830c2),(218,p 0x1d314916a41324e622394834518828c2),(217,p 0x192d4914a41320e61e314824418820c2),(652,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11249 : Forces 15 137 12 [1,3,0,11,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step20944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20945⟩, True.intro⟩, step20946⟩, True.intro⟩, step20947⟩, True.intro⟩, True.intro⟩, step20948⟩, step20949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20950 : Forces 15 137 13 [1,3,0,0,11,6,0,8,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step20951 : Forces 15 137 13 [1,3,12,0,11,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20952 : Forces 15 137 13 [1,3,0,12,11,6,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 9997 [(417,p 0x3ae9ca48b520a92730939441c834618830c2),(416,p 0x3ae98a48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step20953 : Forces 15 137 13 [1,3,0,0,11,6,12,8,10,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step20954 : Forces 15 137 13 [1,3,0,0,11,6,0,8,10,12,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step20955 : Forces 15 137 13 [1,3,0,0,11,6,0,8,10,0,12,9,5,2] [] Required := by
  refine priced 10001 [(513,p 0x1d394918a41528e612729134618830c2),(256,p 0x17294914a41320e60e728d24418820c2),(513,p 0x54a52488e730b1c318818c2),(256,p 0x294a0e73891c318818c2)] ?_
  decide +kernel

theorem step11250 : Forces 15 137 12 [1,3,0,0,11,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step20950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20951⟩, step20952⟩, True.intro⟩, True.intro⟩, step20953⟩, True.intro⟩, True.intro⟩, step20954⟩, step20955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11251 : Forces 15 137 12 [1,3,0,0,0,6,11,8,10,0,0,9,5,2] [] Required := by
  refine priced 10002 [(952,p 0x3ac96a48a520528e44f24418820c2),(477,p 0x1d5cb52452903cd24418820c2),(476,p 0xbaa52923491c318818c2)] ?_
  decide +kernel

theorem step20956 : Forces 15 137 13 [1,3,0,0,0,6,0,8,10,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step20957 : Forces 15 137 13 [1,3,12,0,0,6,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step30613 : Forces 15 137 14 [1,3,0,12,0,6,0,8,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30614 : Forces 15 137 14 [1,3,13,12,0,6,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30615 : Forces 15 137 14 [1,3,0,12,13,6,0,8,10,11,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(333,p 0x2d6b2239cc1c318818c2),(333,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step30616 : Forces 15 137 14 [1,3,0,12,0,6,13,8,10,11,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30617 : Forces 15 137 14 [1,3,0,12,0,6,0,8,10,11,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step20958 : Forces 15 137 13 [1,3,0,12,0,6,0,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step30613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30614⟩, True.intro⟩, step30615⟩, True.intro⟩, step30616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20959 : Forces 15 137 13 [1,3,0,0,12,6,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step20960 : Forces 15 137 13 [1,3,0,0,0,6,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step20961 : Forces 15 137 13 [1,3,0,0,0,6,0,8,10,11,12,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step11252 : Forces 15 137 12 [1,3,0,0,0,6,0,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step20956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20957⟩, step20958⟩, step20959⟩, True.intro⟩, step20960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11253 : Forces 15 137 12 [1,3,0,0,0,6,0,8,10,0,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x325a9229482641cc3cd24418820c2)] ?_
  decide +kernel

theorem step5015 : Forces 15 137 11 [1,3,0,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step11247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11248⟩, step11249⟩, step11250⟩, True.intro⟩, step11251⟩, True.intro⟩, True.intro⟩, step11252⟩, step11253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11254 : Forces 15 137 12 [1,3,0,0,0,6,0,8,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step11255 : Forces 15 137 12 [1,3,11,0,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step20962 : Forces 15 137 13 [1,3,0,11,0,6,0,8,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step20963 : Forces 15 137 13 [1,3,12,11,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20964 : Forces 15 137 13 [1,3,0,11,12,6,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(172,p 0x3a72d474c4a0a94730939441c834618830c2),(345,p 0x3a72d464b4a0a94730939441c834618830c2),(173,p 0x3a72d464b4a0a92730839439c834618830c2),(172,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step30618 : Forces 15 137 14 [1,3,0,11,0,6,12,8,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30619 : Forces 15 137 14 [1,3,13,11,0,6,12,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30620 : Forces 15 137 14 [1,3,0,11,13,6,12,8,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step30621 : Forces 15 137 14 [1,3,0,11,0,6,12,8,13,10,0,9,5,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a86ad22d6826414834618830c2),(1000,p 0x1d316a1e314824418820c2)] ?_
  decide +kernel

theorem step30622 : Forces 15 137 14 [1,3,0,11,0,6,12,8,0,10,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step20965 : Forces 15 137 13 [1,3,0,11,0,6,12,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step30618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30619⟩, True.intro⟩, step30620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30621⟩, True.intro⟩, step30622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30623 : Forces 15 137 14 [1,3,0,11,0,6,0,8,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30624 : Forces 15 137 14 [1,3,13,11,0,6,0,8,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30625 : Forces 15 137 14 [1,3,0,11,13,6,0,8,12,10,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step38981 : Forces 15 137 16 [1,3,0,11,0,6,13,8,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38982 : Forces 15 137 16 [1,3,15,11,0,6,13,8,12,10,0,9,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step38983 : Forces 15 137 16 [1,3,0,11,15,6,13,8,12,10,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step38984 : Forces 15 137 16 [1,3,0,11,0,6,13,8,12,10,15,9,5,2] [] Required := by
  refine collision 5 9 9 13 39 ?_
  decide +kernel

theorem step36189 : Forces 15 137 15 [1,3,0,11,0,6,13,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38982⟩, True.intro⟩, step38983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30626 : Forces 15 137 14 [1,3,0,11,0,6,13,8,12,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36189
  decide +kernel

theorem step30627 : Forces 15 137 14 [1,3,0,11,0,6,0,8,12,10,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step20966 : Forces 15 137 13 [1,3,0,11,0,6,0,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step30623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30624⟩, True.intro⟩, step30625⟩, True.intro⟩, step30626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20967 : Forces 15 137 13 [1,3,0,11,0,6,0,8,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11256 : Forces 15 137 12 [1,3,0,11,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step20962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20963⟩, True.intro⟩, step20964⟩, True.intro⟩, step20965⟩, True.intro⟩, step20966⟩, True.intro⟩, step20967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20968 : Forces 15 137 13 [1,3,0,0,11,6,0,8,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20969 : Forces 15 137 13 [1,3,12,0,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20970 : Forces 15 137 13 [1,3,0,12,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(172,p 0x3a72d474c4a0a94730939441c834618830c2),(345,p 0x3a72d464b4a0a94730939441c834618830c2),(173,p 0x3a72d464b4a0a92730839439c834618830c2),(172,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step20971 : Forces 15 137 13 [1,3,0,0,11,6,12,8,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(429,p 0x3a72d464b4a0524e292612929134618830c2),(142,p 0x1d396a2e5250292712930f2c418820c2),(143,p 0xe9ab515292812938d24418820c2),(1000,p 0x64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step20972 : Forces 15 137 13 [1,3,0,0,11,6,0,8,12,10,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step20973 : Forces 15 137 13 [1,3,0,0,11,6,0,8,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11257 : Forces 15 137 12 [1,3,0,0,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step20968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20969⟩, step20970⟩, True.intro⟩, True.intro⟩, step20971⟩, True.intro⟩, step20972⟩, True.intro⟩, step20973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11258 : Forces 15 137 12 [1,3,0,0,0,6,11,8,0,10,0,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x74c5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step20974 : Forces 15 137 13 [1,3,0,0,0,6,0,8,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step20975 : Forces 15 137 13 [1,3,12,0,0,6,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step30628 : Forces 15 137 14 [1,3,0,12,0,6,0,8,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30629 : Forces 15 137 14 [1,3,13,12,0,6,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30630 : Forces 15 137 14 [1,3,0,12,13,6,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step30631 : Forces 15 137 14 [1,3,0,12,0,6,13,8,11,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30632 : Forces 15 137 14 [1,3,0,12,0,6,0,8,11,10,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step20976 : Forces 15 137 13 [1,3,0,12,0,6,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step30628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30629⟩, True.intro⟩, step30630⟩, True.intro⟩, step30631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20977 : Forces 15 137 13 [1,3,0,0,12,6,0,8,11,10,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step20978 : Forces 15 137 13 [1,3,0,0,0,6,12,8,11,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74d5a85ad244f24418820c2),(1,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step20979 : Forces 15 137 13 [1,3,0,0,0,6,0,8,11,10,12,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step11259 : Forces 15 137 12 [1,3,0,0,0,6,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step20974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20975⟩, step20976⟩, step20977⟩, True.intro⟩, step20978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11260 : Forces 15 137 12 [1,3,0,0,0,6,0,8,0,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5016 : Forces 15 137 11 [1,3,0,0,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step11254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11255⟩, step11256⟩, step11257⟩, True.intro⟩, step11258⟩, True.intro⟩, step11259⟩, True.intro⟩, step11260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5017 : Forces 15 137 11 [1,3,0,0,0,6,0,8,0,0,10,9,5,2] [] Required := by
  refine priced 10003 [(95,p 0x75d35282e51cc4d134618830c2),(191,p 0x75d31282a49cc4cf34618830c2),(333,p 0x6d729282641cc3cd24418820c2),(333,p 0x5d729282641cc3cd24418820c2),(858,p 0x5d325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step2336 : Forces 15 137 10 [1,3,0,0,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step5010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5011⟩, step5012⟩, step5013⟩, True.intro⟩, step5014⟩, True.intro⟩, step5015⟩, step5016⟩, step5017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2337 : Forces 15 137 10 [1,3,0,0,0,6,0,0,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524baa49cc44f34518828c2),(2,p 0x75d5cb524aa641cc3cd24418820c2),(2,p 0x75754a5249a239cc3491c318818c2)] ?_
  decide +kernel

end Pure15L137
