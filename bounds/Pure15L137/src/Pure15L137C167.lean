import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13095 : Forces 15 137 12 [1,3,0,10,0,9,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step13096 : Forces 15 137 12 [1,3,11,10,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23580 : Forces 15 137 13 [1,3,0,10,11,9,0,6,0,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d64b4a0a92730839439c834518828c2),(2,p 0x3abae52504c839839ca24418820c2),(2,p 0x1755525282239cc1c318818c2)] ?_
  decide +kernel

theorem step23581 : Forces 15 137 13 [1,3,12,10,11,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23582 : Forces 15 137 13 [1,3,0,10,11,9,12,6,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step36880 : Forces 15 137 15 [1,3,0,10,11,9,0,6,12,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36881 : Forces 15 137 15 [1,3,14,10,11,9,0,6,12,0,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step36882 : Forces 15 137 15 [1,3,0,10,11,9,14,6,12,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step41240 : Forces 15 137 17 [1,3,0,10,11,9,0,6,12,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41241 : Forces 15 137 17 [1,3,16,10,11,9,0,6,12,14,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step41242 : Forces 15 137 17 [1,3,0,10,11,9,16,6,12,14,0,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9cb50e5a462d034618830c2),(833,p 0x3a5ad424418820c2)] ?_
  decide +kernel

theorem step41243 : Forces 15 137 17 [1,3,0,10,11,9,0,6,12,14,16,8,5,2] [] Required := by
  refine collision 3 6 9 11 30 ?_
  decide +kernel

theorem step39509 : Forces 15 137 16 [1,3,0,10,11,9,0,6,12,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step41240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36883 : Forces 15 137 15 [1,3,0,10,11,9,0,6,12,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39509
  decide +kernel

theorem step36884 : Forces 15 137 15 [1,3,0,10,11,9,0,6,12,0,14,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9ca48c520a92730939441c834618830c2),(833,p 0x2e529229482641cc24418820c2),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step31981 : Forces 15 137 14 [1,3,0,10,11,9,0,6,12,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36882⟩, True.intro⟩, True.intro⟩, step36883⟩, step36884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23583 : Forces 15 137 13 [1,3,0,10,11,9,0,6,12,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31981
  decide +kernel

theorem step36885 : Forces 15 137 15 [1,3,0,10,11,9,0,6,0,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36886 : Forces 15 137 15 [1,3,14,10,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36887 : Forces 15 137 15 [1,3,0,10,11,9,14,6,0,12,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step36888 : Forces 15 137 15 [1,3,0,10,11,9,0,6,14,12,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step36889 : Forces 15 137 15 [1,3,0,10,11,9,0,6,0,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0a92730839439c834518828c2),(2,p 0x2e52504c839839ca24418820c2),(2,p 0x1525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31982 : Forces 15 137 14 [1,3,0,10,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36887⟩, True.intro⟩, step36888⟩, True.intro⟩, step36889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23584 : Forces 15 137 13 [1,3,0,10,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31982
  decide +kernel

theorem step23585 : Forces 15 137 13 [1,3,0,10,11,9,0,6,0,0,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step13097 : Forces 15 137 12 [1,3,0,10,11,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23582⟩, True.intro⟩, step23583⟩, step23584⟩, step23585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13098 : Forces 15 137 12 [1,3,0,10,0,9,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3abaa525025271e314824418820c2),(1666,p 0x175494a4294a)] ?_
  decide +kernel

theorem step23586 : Forces 15 137 13 [1,3,0,10,0,9,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step23587 : Forces 15 137 13 [1,3,12,10,0,9,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23588 : Forces 15 137 13 [1,3,0,10,12,9,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9ca48c520a94730939441c834618830c2),(416,p 0x1d5ca52452904c839839ca24418820c2),(417,p 0xeae529229482641cc24418820c2),(417,p 0x5294)] ?_
  decide +kernel

theorem step23589 : Forces 15 137 13 [1,3,0,10,0,9,12,6,11,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae529229481e314824418820c2),(1666,p 0x5ca528294a)] ?_
  decide +kernel

theorem step36890 : Forces 15 137 15 [1,3,0,10,0,9,0,6,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36891 : Forces 15 137 15 [1,3,14,10,0,9,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step36892 : Forces 15 137 15 [1,3,0,10,14,9,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step36893 : Forces 15 137 15 [1,3,0,10,0,9,14,6,11,12,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step36894 : Forces 15 137 15 [1,3,0,10,0,9,0,6,11,12,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step31983 : Forces 15 137 14 [1,3,0,10,0,9,0,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36891⟩, True.intro⟩, step36892⟩, True.intro⟩, step36893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23590 : Forces 15 137 13 [1,3,0,10,0,9,0,6,11,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31983
  decide +kernel

theorem step23591 : Forces 15 137 13 [1,3,0,10,0,9,0,6,11,0,12,8,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1d39491ca41728e626414834618830c2),(333,p 0x192d4914a41320e61e314824418820c2),(667,p 0x172d4914a41320e61e314824418820c2),(333,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step13099 : Forces 15 137 12 [1,3,0,10,0,9,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23587⟩, True.intro⟩, step23588⟩, True.intro⟩, step23589⟩, True.intro⟩, True.intro⟩, step23590⟩, step23591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23592 : Forces 15 137 13 [1,3,0,10,0,9,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23593 : Forces 15 137 13 [1,3,12,10,0,9,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36895 : Forces 15 137 15 [1,3,0,10,12,9,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36896 : Forces 15 137 15 [1,3,14,10,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36897 : Forces 15 137 15 [1,3,0,10,12,9,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3a62d454a4a04a4e24418820c2),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step36898 : Forces 15 137 15 [1,3,0,10,12,9,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step36899 : Forces 15 137 15 [1,3,0,10,12,9,0,6,0,11,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step31984 : Forces 15 137 14 [1,3,0,10,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36897⟩, True.intro⟩, step36898⟩, True.intro⟩, step36899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23594 : Forces 15 137 13 [1,3,0,10,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31984
  decide +kernel

theorem step23595 : Forces 15 137 13 [1,3,0,10,0,9,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(132,p 0x3a72d45ca4a0524e252622394834518828c2),(394,p 0x3a72d45ca4a0524e252622394824418820c2),(1053,p 0x1d2d6a2a525025271e314824418820c2),(526,p 0x94a4294a)] ?_
  decide +kernel

theorem step36900 : Forces 15 137 15 [1,3,0,10,0,9,0,6,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36901 : Forces 15 137 15 [1,3,14,10,0,9,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step36902 : Forces 15 137 15 [1,3,0,10,14,9,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step36903 : Forces 15 137 15 [1,3,0,10,0,9,14,6,12,11,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step36904 : Forces 15 137 15 [1,3,0,10,0,9,0,6,12,11,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step31985 : Forces 15 137 14 [1,3,0,10,0,9,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36901⟩, True.intro⟩, step36902⟩, True.intro⟩, step36903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23596 : Forces 15 137 13 [1,3,0,10,0,9,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31985
  decide +kernel

theorem step23597 : Forces 15 137 13 [1,3,0,10,0,9,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step13100 : Forces 15 137 12 [1,3,0,10,0,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step23592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23593⟩, True.intro⟩, step23594⟩, True.intro⟩, step23595⟩, True.intro⟩, step23596⟩, True.intro⟩, step23597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13101 : Forces 15 137 12 [1,3,0,10,0,9,0,6,0,0,11,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x3ac96941524e622394834518828c2),(1,p 0x32a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step5716 : Forces 15 137 11 [1,3,0,10,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13096⟩, True.intro⟩, step13097⟩, True.intro⟩, step13098⟩, True.intro⟩, step13099⟩, step13100⟩, step13101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13102 : Forces 15 137 12 [1,3,0,0,10,9,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e610728f34518828c2),(2,p 0xeaeb94941320e60e728d24418820c2),(2,p 0x5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step13103 : Forces 15 137 12 [1,3,11,0,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23598 : Forces 15 137 13 [1,3,0,11,10,9,0,6,0,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d64b4a0a92730839439c834518828c2),(2,p 0x3abae52504c839839ca24418820c2),(2,p 0x1755525282239cc1c318818c2)] ?_
  decide +kernel

theorem step23599 : Forces 15 137 13 [1,3,12,11,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23600 : Forces 15 137 13 [1,3,0,11,10,9,12,6,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step36905 : Forces 15 137 15 [1,3,0,11,10,9,0,6,12,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36906 : Forces 15 137 15 [1,3,14,11,10,9,0,6,12,0,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step36907 : Forces 15 137 15 [1,3,0,11,10,9,14,6,12,0,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x3ae98a48b520528e34518828c2),(1,p 0x1d5ca524529024418820c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step41244 : Forces 15 137 17 [1,3,0,11,10,9,0,6,12,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41245 : Forces 15 137 17 [1,3,16,11,10,9,0,6,12,14,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step41246 : Forces 15 137 17 [1,3,0,11,10,9,16,6,12,14,0,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9cb50e5a462d034618830c2),(833,p 0x3a5ad424418820c2)] ?_
  decide +kernel

theorem step41247 : Forces 15 137 17 [1,3,0,11,10,9,0,6,12,14,16,8,5,2] [] Required := by
  refine collision 3 6 9 11 30 ?_
  decide +kernel

theorem step39510 : Forces 15 137 16 [1,3,0,11,10,9,0,6,12,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step41244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36908 : Forces 15 137 15 [1,3,0,11,10,9,0,6,12,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39510
  decide +kernel

theorem step36909 : Forces 15 137 15 [1,3,0,11,10,9,0,6,12,0,14,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step31986 : Forces 15 137 14 [1,3,0,11,10,9,0,6,12,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36907⟩, True.intro⟩, True.intro⟩, step36908⟩, step36909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23601 : Forces 15 137 13 [1,3,0,11,10,9,0,6,12,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31986
  decide +kernel

theorem step23602 : Forces 15 137 13 [1,3,0,11,10,9,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step23603 : Forces 15 137 13 [1,3,0,11,10,9,0,6,0,0,12,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0x1d74c4a0a92730939441c834618830c2),(833,p 0xcaa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step13104 : Forces 15 137 12 [1,3,0,11,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23600⟩, True.intro⟩, step23601⟩, step23602⟩, step23603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13105 : Forces 15 137 12 [1,3,0,0,10,9,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x3aeae5250292712930f2c518828c2),(2,p 0x1d5d5292812938d24318818c2),(1,p 0xbaa992940b1c318818c2)] ?_
  decide +kernel

theorem step23604 : Forces 15 137 13 [1,3,0,0,10,9,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23605 : Forces 15 137 13 [1,3,12,0,10,9,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36910 : Forces 15 137 15 [1,3,0,12,10,9,0,6,11,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36911 : Forces 15 137 15 [1,3,14,12,10,9,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step36912 : Forces 15 137 15 [1,3,0,12,10,9,14,6,11,0,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step36913 : Forces 15 137 15 [1,3,0,12,10,9,0,6,11,14,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step36914 : Forces 15 137 15 [1,3,0,12,10,9,0,6,11,0,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step31987 : Forces 15 137 14 [1,3,0,12,10,9,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36912⟩, True.intro⟩, True.intro⟩, step36913⟩, step36914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23606 : Forces 15 137 13 [1,3,0,12,10,9,0,6,11,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31987
  decide +kernel

theorem step23607 : Forces 15 137 13 [1,3,0,0,10,9,12,6,11,0,0,8,5,2] [] Required := by
  refine priced 9999 [(228,p 0x3ae9ca48e5205a8e294614a29334618830c2),(868,p 0x757294914a40d24418820c2),(137,p 0x757294914a40b1c318818c2),(548,p 0x655294914a40b1c318818c2)] ?_
  decide +kernel

theorem step23608 : Forces 15 137 13 [1,3,0,0,10,9,0,6,11,12,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41528e612729134618830c2),(2,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step23609 : Forces 15 137 13 [1,3,0,0,10,9,0,6,11,0,12,8,5,2] [] Required := by
  refine priced 10006 [(556,p 0x1d394918a41524e612729134618830c2),(1111,p 0x54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step13106 : Forces 15 137 12 [1,3,0,0,10,9,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23605⟩, step23606⟩, True.intro⟩, True.intro⟩, step23607⟩, True.intro⟩, True.intro⟩, step23608⟩, step23609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23610 : Forces 15 137 13 [1,3,0,0,10,9,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23611 : Forces 15 137 13 [1,3,12,0,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36915 : Forces 15 137 15 [1,3,0,12,10,9,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36916 : Forces 15 137 15 [1,3,14,12,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36917 : Forces 15 137 15 [1,3,0,12,10,9,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step36918 : Forces 15 137 15 [1,3,0,12,10,9,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step36919 : Forces 15 137 15 [1,3,0,12,10,9,0,6,0,11,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step31988 : Forces 15 137 14 [1,3,0,12,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36917⟩, True.intro⟩, step36918⟩, True.intro⟩, step36919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23612 : Forces 15 137 13 [1,3,0,12,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31988
  decide +kernel

theorem step23613 : Forces 15 137 13 [1,3,0,0,10,9,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(1071,p 0xe98b515292812938d24418820c2),(358,p 0xe98b515292812938d24318818c2),(714,p 0xc5aca92940b1c318818c2),(714,p 0x94a42108)] ?_
  decide +kernel

theorem step36920 : Forces 15 137 15 [1,3,0,0,10,9,0,6,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e610728f34518828c2),(2,p 0x1d2d6a16b49320e60e728d24418820c2),(2,p 0xb5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step36921 : Forces 15 137 15 [1,3,14,0,10,9,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step36922 : Forces 15 137 15 [1,3,0,14,10,9,0,6,12,11,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step36923 : Forces 15 137 15 [1,3,0,0,10,9,14,6,12,11,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step36924 : Forces 15 137 15 [1,3,0,0,10,9,0,6,12,11,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step31989 : Forces 15 137 14 [1,3,0,0,10,9,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36921⟩, step36922⟩, True.intro⟩, True.intro⟩, step36923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23614 : Forces 15 137 13 [1,3,0,0,10,9,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31989
  decide +kernel

theorem step23615 : Forces 15 137 13 [1,3,0,0,10,9,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step13107 : Forces 15 137 12 [1,3,0,0,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step23610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23611⟩, step23612⟩, True.intro⟩, True.intro⟩, step23613⟩, True.intro⟩, step23614⟩, True.intro⟩, step23615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13108 : Forces 15 137 12 [1,3,0,0,10,9,0,6,0,0,11,8,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step5717 : Forces 15 137 11 [1,3,0,0,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13103⟩, step13104⟩, True.intro⟩, True.intro⟩, step13105⟩, True.intro⟩, step13106⟩, step13107⟩, step13108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5718 : Forces 15 137 11 [1,3,0,0,0,9,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(392,p 0xebab94940a49c4a4c44f24418820c2),(981,p 0x75954a4a04a4e44d24418820c2),(588,p 0x2eaaa4a503491c318818c2),(196,p 0x152529162108),(196,p 0xa5282108)] ?_
  decide +kernel

theorem step13109 : Forces 15 137 12 [1,3,0,0,0,9,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a49cc44f34518828c2),(2,p 0xeae5a9229482641cc3cd24418820c2),(2,p 0x5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step13110 : Forces 15 137 12 [1,3,11,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23616 : Forces 15 137 13 [1,3,0,11,0,9,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step23617 : Forces 15 137 13 [1,3,12,11,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36925 : Forces 15 137 15 [1,3,0,11,12,9,0,6,10,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36926 : Forces 15 137 15 [1,3,14,11,12,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c8),(2,p 0x1d5cb52452904c839839ca),(2,p 0x5d529492239cc)] ?_
  decide +kernel

theorem step36927 : Forces 15 137 15 [1,3,0,11,12,9,14,6,10,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step42286 : Forces 15 137 18 [1,3,0,11,12,9,0,6,10,14,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step42287 : Forces 15 137 18 [1,3,17,11,12,9,0,6,10,14,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step42288 : Forces 15 137 18 [1,3,0,11,12,9,17,6,10,14,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step42289 : Forces 15 137 18 [1,3,0,11,12,9,0,6,10,14,17,8,5,2] [] Required := by
  refine collision 3 6 10 14 32 ?_
  decide +kernel

theorem step41248 : Forces 15 137 17 [1,3,0,11,12,9,0,6,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step42286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39511 : Forces 15 137 16 [1,3,0,11,12,9,0,6,10,14,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step41248
  decide +kernel

theorem step36928 : Forces 15 137 15 [1,3,0,11,12,9,0,6,10,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39511
  decide +kernel

theorem step36929 : Forces 15 137 15 [1,3,0,11,12,9,0,6,10,0,14,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9ca48c520a92730939441c834618830c2),(833,p 0x2e529229482641cc24418820c2),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step31990 : Forces 15 137 14 [1,3,0,11,12,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36927⟩, True.intro⟩, True.intro⟩, step36928⟩, step36929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23618 : Forces 15 137 13 [1,3,0,11,12,9,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31990
  decide +kernel

theorem step23619 : Forces 15 137 13 [1,3,0,11,0,9,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae529229481e314824418820c2),(1666,p 0x5ca528294a)] ?_
  decide +kernel

theorem step23620 : Forces 15 137 13 [1,3,0,11,0,9,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x3a72d439691ab41528e626414834618830c2),(1000,p 0xe96b51320e61a314824418820c2),(667,p 0x739c294a),(333,p 0x294a)] ?_
  decide +kernel

theorem step23621 : Forces 15 137 13 [1,3,0,11,0,9,0,6,10,0,12,8,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1d39491ca41728e626414834618830c2),(333,p 0x192d4914a41320e61e314824418820c2),(667,p 0x172d4914a41320e61e314824418820c2),(333,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step13111 : Forces 15 137 12 [1,3,0,11,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23617⟩, True.intro⟩, step23618⟩, True.intro⟩, step23619⟩, True.intro⟩, True.intro⟩, step23620⟩, step23621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23622 : Forces 15 137 13 [1,3,0,0,11,9,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23623 : Forces 15 137 13 [1,3,12,0,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36930 : Forces 15 137 15 [1,3,0,12,11,9,0,6,10,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36931 : Forces 15 137 15 [1,3,14,12,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c8),(2,p 0x1d5cb52452904c839839ca),(2,p 0x5d529492239cc)] ?_
  decide +kernel

theorem step36932 : Forces 15 137 15 [1,3,0,12,11,9,14,6,10,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step42290 : Forces 15 137 18 [1,3,0,12,11,9,0,6,10,14,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step42291 : Forces 15 137 18 [1,3,17,12,11,9,0,6,10,14,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step42292 : Forces 15 137 18 [1,3,0,12,11,9,17,6,10,14,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step42293 : Forces 15 137 18 [1,3,0,12,11,9,0,6,10,14,17,8,5,2] [] Required := by
  refine collision 3 6 10 14 32 ?_
  decide +kernel

theorem step41249 : Forces 15 137 17 [1,3,0,12,11,9,0,6,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step42290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39512 : Forces 15 137 16 [1,3,0,12,11,9,0,6,10,14,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step41249
  decide +kernel

theorem step36933 : Forces 15 137 15 [1,3,0,12,11,9,0,6,10,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39512
  decide +kernel

theorem step36934 : Forces 15 137 15 [1,3,0,12,11,9,0,6,10,0,14,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9ca48c520a92730939441c834618830c2),(833,p 0x2e529229482641cc24418820c2),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step31991 : Forces 15 137 14 [1,3,0,12,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36932⟩, True.intro⟩, True.intro⟩, step36933⟩, step36934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23624 : Forces 15 137 13 [1,3,0,12,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31991
  decide +kernel

theorem step23625 : Forces 15 137 13 [1,3,0,0,11,9,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(228,p 0x3ae9ca48e5205a8e294614a29334618830c2),(868,p 0x757294914a40d24418820c2),(137,p 0x757294914a40b1c318818c2),(548,p 0x655294914a40b1c318818c2)] ?_
  decide +kernel

theorem step23626 : Forces 15 137 13 [1,3,0,0,11,9,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41528e612729134618830c2),(2,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step23627 : Forces 15 137 13 [1,3,0,0,11,9,0,6,10,0,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step13112 : Forces 15 137 12 [1,3,0,0,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23623⟩, step23624⟩, True.intro⟩, True.intro⟩, step23625⟩, True.intro⟩, True.intro⟩, step23626⟩, step23627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13113 : Forces 15 137 12 [1,3,0,0,0,9,11,6,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(294,p 0x3ac96a48a520528e44d24418820c2),(882,p 0x1d5cb52452903cd24418820c2),(295,p 0x1d5ca52452903cd24318818c2),(588,p 0x1954a524529034b1c318818c2),(588,p 0x294a162108)] ?_
  decide +kernel

theorem step23628 : Forces 15 137 13 [1,3,0,0,0,9,0,6,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23629 : Forces 15 137 13 [1,3,12,0,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36935 : Forces 15 137 15 [1,3,0,12,0,9,0,6,10,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36936 : Forces 15 137 15 [1,3,14,12,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step42294 : Forces 15 137 18 [1,3,0,12,14,9,0,6,10,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step42295 : Forces 15 137 18 [1,3,17,12,14,9,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42296 : Forces 15 137 18 [1,3,0,12,14,9,17,6,10,11,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step42297 : Forces 15 137 18 [1,3,0,12,14,9,0,6,10,11,17,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0xa94730939441c834618830c2),(1333,p 0x739c18c6)] ?_
  decide +kernel

theorem step41250 : Forces 15 137 17 [1,3,0,12,14,9,0,6,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39513 : Forces 15 137 16 [1,3,0,12,14,9,0,6,10,11,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step41250
  decide +kernel

theorem step36937 : Forces 15 137 15 [1,3,0,12,14,9,0,6,10,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39513
  decide +kernel

theorem step36938 : Forces 15 137 15 [1,3,0,12,0,9,14,6,10,11,0,8,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0xb5ac294a1c318818c2),(2667,p 0x294a)] ?_
  decide +kernel

theorem step36939 : Forces 15 137 15 [1,3,0,12,0,9,0,6,10,11,14,8,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step31992 : Forces 15 137 14 [1,3,0,12,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36936⟩, True.intro⟩, step36937⟩, True.intro⟩, step36938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23630 : Forces 15 137 13 [1,3,0,12,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31992
  decide +kernel

theorem step23631 : Forces 15 137 13 [1,3,0,0,12,9,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step23632 : Forces 15 137 13 [1,3,0,0,0,9,12,6,10,11,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step23633 : Forces 15 137 13 [1,3,0,0,0,9,0,6,10,11,12,8,5,2] [] Required := by
  refine collision 7 10 10 14 27 ?_
  decide +kernel

theorem step13114 : Forces 15 137 12 [1,3,0,0,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step23628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23629⟩, step23630⟩, step23631⟩, True.intro⟩, step23632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13115 : Forces 15 137 12 [1,3,0,0,0,9,0,6,10,0,11,8,5,2] [] Required := by
  refine priced 4998 [(128,p 0x3a729239482e51cc4d134618830c2),(513,p 0x2e5a9229482641cc3cd24418820c2),(128,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step5719 : Forces 15 137 11 [1,3,0,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13110⟩, step13111⟩, step13112⟩, True.intro⟩, step13113⟩, True.intro⟩, True.intro⟩, step13114⟩, step13115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
