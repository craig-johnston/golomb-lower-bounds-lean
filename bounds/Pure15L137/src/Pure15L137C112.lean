import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5050 : Forces 15 137 11 [1,3,0,0,0,6,0,9,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a49cc44f34518828c2),(2,p 0x3aeae5a9229482641cc3cd24418820c2),(2,p 0x1d5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step11345 : Forces 15 137 12 [1,3,10,0,0,6,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e62278c41852082902),(2,p 0x1d7572d4914a41320e61e68841842082102),(2,p 0xeaea94a4911ce61a2108)] ?_
  decide +kernel

theorem step11346 : Forces 15 137 12 [1,3,10,11,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x3aeae5a9229482641cc3c62902946),(416,p 0x3aeae5a9229482641cc3462902946),(417,p 0x3acae5a9229482641cc3462902946),(417,p 0x1d6572d4914a41320e61a3148),(416,p 0x1d657294914a4111ce61a3148)] ?_
  decide +kernel

theorem step11347 : Forces 15 137 12 [1,3,10,0,11,6,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step11348 : Forces 15 137 12 [1,3,10,0,0,6,11,9,8,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step21066 : Forces 15 137 13 [1,3,10,0,0,6,0,9,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e62278c41852082902),(2,p 0x75d2d6a16b49320e61e68841842082102),(2,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step21067 : Forces 15 137 13 [1,3,10,12,0,6,0,9,8,11,0,0,5,2] [] Required := by
  refine priced 10000 [(588,p 0x75d2d6a16b49320e61e3148),(588,p 0x7592d6a16b49320e61a3148),(589,p 0x3ac96b5111ce61a3148),(588,p 0x3ab96b5111ce61a3148)] ?_
  decide +kernel

theorem step21068 : Forces 15 137 13 [1,3,10,0,12,6,0,9,8,11,0,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x75d396a18b48b5a0a94730839478c41862083102),(689,p 0xeae5ad44473982108),(345,p 0x3ab96b50739c2108),(345,p 0x5ad6)] ?_
  decide +kernel

theorem step21069 : Forces 15 137 13 [1,3,10,0,0,6,12,9,8,11,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xeb25ad42d691e58841842082102),(833,p 0x7572d6a1a2108),(833,p 0x192d6b1a2108)] ?_
  decide +kernel

theorem step21070 : Forces 15 137 13 [1,3,10,0,0,6,0,9,8,11,12,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21071 : Forces 15 137 13 [1,3,10,0,0,6,0,9,8,11,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11349 : Forces 15 137 12 [1,3,10,0,0,6,0,9,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step21066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21067⟩, step21068⟩, True.intro⟩, step21069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21070⟩, step21071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21072 : Forces 15 137 13 [1,3,10,0,0,6,0,9,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step21073 : Forces 15 137 13 [1,3,10,12,0,6,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 10001 [(286,p 0x74e62ce96a48b520a92731118a40c51862883142),(857,p 0xe9cc5972d4914a41320e61e3148),(571,p 0xe98c5972d4914a41120e61a3148)] ?_
  decide +kernel

theorem step21074 : Forces 15 137 13 [1,3,10,0,12,6,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a50739c2108)] ?_
  decide +kernel

theorem step21075 : Forces 15 137 13 [1,3,10,0,0,6,12,9,8,0,11,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x63182d4a1a2108)] ?_
  decide +kernel

theorem step21076 : Forces 15 137 13 [1,3,10,0,0,6,0,9,8,12,11,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21077 : Forces 15 137 13 [1,3,10,0,0,6,0,9,8,0,11,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step11350 : Forces 15 137 12 [1,3,10,0,0,6,0,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step21072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21073⟩, step21074⟩, True.intro⟩, step21075⟩, True.intro⟩, True.intro⟩, step21076⟩, True.intro⟩, step21077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11351 : Forces 15 137 12 [1,3,10,0,0,6,0,9,8,0,0,11,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x7572d4914a41320e61e68841842082102),(476,p 0x2ea94a4911ce61a2108),(952,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step5051 : Forces 15 137 11 [1,3,10,0,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11346⟩, step11347⟩, True.intro⟩, step11348⟩, True.intro⟩, True.intro⟩, step11349⟩, step11350⟩, step11351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11352 : Forces 15 137 12 [1,3,0,10,0,6,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step11353 : Forces 15 137 12 [1,3,11,10,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x3aeae5a9229482641cc3c62902946),(416,p 0x3aeae5a9229482641cc3462902946),(417,p 0x3acae5a9229482641cc3462902946),(417,p 0x1d6572d4914a41320e61a3148),(416,p 0x1d657294914a4111ce61a3148)] ?_
  decide +kernel

theorem step11354 : Forces 15 137 12 [1,3,0,10,11,6,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step11355 : Forces 15 137 12 [1,3,0,10,0,6,11,9,8,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step21078 : Forces 15 137 13 [1,3,0,10,0,6,0,9,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step21079 : Forces 15 137 13 [1,3,12,10,0,6,0,9,8,11,0,0,5,2] [] Required := by
  refine priced 10000 [(588,p 0x75d2d6a16b49320e61e3148),(588,p 0x7592d6a16b49320e61a3148),(589,p 0x3ac96b5111ce61a3148),(588,p 0x3ab96b5111ce61a3148)] ?_
  decide +kernel

theorem step21080 : Forces 15 137 13 [1,3,0,10,12,6,0,9,8,11,0,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step21081 : Forces 15 137 13 [1,3,0,10,0,6,12,9,8,11,0,0,5,2] [] Required := by
  refine priced 9999 [(217,p 0x1d74e5a862d22d6826414834618830c2),(218,p 0x1d74e5a862d22d6822394834518828c2),(869,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step21082 : Forces 15 137 13 [1,3,0,10,0,6,0,9,8,11,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step21083 : Forces 15 137 13 [1,3,0,10,0,6,0,9,8,11,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11356 : Forces 15 137 12 [1,3,0,10,0,6,0,9,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step21078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21079⟩, True.intro⟩, step21080⟩, True.intro⟩, step21081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21082⟩, step21083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11357 : Forces 15 137 12 [1,3,0,10,0,6,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39491aa41728e626414834618830c2),(209,p 0xe9cc59d314916a41524e622394834618830c2),(833,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step21084 : Forces 15 137 13 [1,3,0,10,0,6,0,9,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step21085 : Forces 15 137 13 [1,3,12,10,0,6,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step21086 : Forces 15 137 13 [1,3,0,10,12,6,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step21087 : Forces 15 137 13 [1,3,0,10,0,6,12,9,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step30665 : Forces 15 137 14 [1,3,0,10,0,6,0,9,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30666 : Forces 15 137 14 [1,3,13,10,0,6,0,9,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30667 : Forces 15 137 14 [1,3,0,10,13,6,0,9,8,12,0,11,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step30668 : Forces 15 137 14 [1,3,0,10,0,6,13,9,8,12,0,11,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e5a86ad22d6826414834618830c2),(625,p 0x3a62d42d691e394824418820c2),(625,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30669 : Forces 15 137 14 [1,3,0,10,0,6,0,9,8,12,13,11,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step21088 : Forces 15 137 13 [1,3,0,10,0,6,0,9,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step30665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30666⟩, True.intro⟩, step30667⟩, True.intro⟩, step30668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21089 : Forces 15 137 13 [1,3,0,10,0,6,0,9,8,0,12,11,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1d394918a41528e626414834618830c2),(218,p 0x1d314916a41324e622394834518828c2),(217,p 0x192d4914a41320e61e314824418820c2),(652,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11358 : Forces 15 137 12 [1,3,0,10,0,6,0,9,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step21084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21085⟩, True.intro⟩, step21086⟩, True.intro⟩, step21087⟩, True.intro⟩, True.intro⟩, step21088⟩, step21089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5052 : Forces 15 137 11 [1,3,0,10,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11353⟩, True.intro⟩, step11354⟩, True.intro⟩, step11355⟩, True.intro⟩, True.intro⟩, step11356⟩, step11357⟩, step11358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11359 : Forces 15 137 12 [1,3,0,0,10,6,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step11360 : Forces 15 137 12 [1,3,11,0,10,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xebae98a48b520a92730939478c41862083102),(370,p 0x3ab94a50739c2108),(1482,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step11361 : Forces 15 137 12 [1,3,0,11,10,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xebae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step11362 : Forces 15 137 12 [1,3,0,0,10,6,11,9,8,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step11363 : Forces 15 137 12 [1,3,0,0,10,6,0,9,8,11,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0xeba72d4396918b41728e612728f34618830c2),(371,p 0xeba72d4316916b41524e612728f34618830c2),(370,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step21090 : Forces 15 137 13 [1,3,0,0,10,6,0,9,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step21091 : Forces 15 137 13 [1,3,12,0,10,6,0,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step21092 : Forces 15 137 13 [1,3,0,12,10,6,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step21093 : Forces 15 137 13 [1,3,0,0,10,6,12,9,8,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step21094 : Forces 15 137 13 [1,3,0,0,10,6,0,9,8,12,11,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step21095 : Forces 15 137 13 [1,3,0,0,10,6,0,9,8,0,11,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step11364 : Forces 15 137 12 [1,3,0,0,10,6,0,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step21090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21091⟩, step21092⟩, True.intro⟩, True.intro⟩, step21093⟩, True.intro⟩, True.intro⟩, step21094⟩, True.intro⟩, step21095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11365 : Forces 15 137 12 [1,3,0,0,10,6,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step5053 : Forces 15 137 11 [1,3,0,0,10,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11360⟩, step11361⟩, True.intro⟩, True.intro⟩, step11362⟩, True.intro⟩, True.intro⟩, step11363⟩, step11364⟩, step11365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5054 : Forces 15 137 11 [1,3,0,0,0,6,10,9,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(952,p 0xebab96a48a520528e44f24418820c2),(477,p 0x75d5cb52452903cd24418820c2),(476,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step11366 : Forces 15 137 12 [1,3,0,0,0,6,0,9,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step11367 : Forces 15 137 12 [1,3,11,0,0,6,0,9,8,10,0,0,5,2] [] Required := by
  refine priced 9998 [(286,p 0xeba72d4396918b41528e62678c41862083102),(285,p 0xeba72d4396916b41528e62678c41862083102),(286,p 0x7592d6a16b49320e61a58841842082102),(572,p 0xeae5ad44473986922106)] ?_
  decide +kernel

theorem step21096 : Forces 15 137 13 [1,3,0,11,0,6,0,9,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step21097 : Forces 15 137 13 [1,3,12,11,0,6,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step21098 : Forces 15 137 13 [1,3,0,11,12,6,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step21099 : Forces 15 137 13 [1,3,0,11,0,6,12,9,8,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step21100 : Forces 15 137 13 [1,3,0,11,0,6,0,9,8,10,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step21101 : Forces 15 137 13 [1,3,0,11,0,6,0,9,8,10,0,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step11368 : Forces 15 137 12 [1,3,0,11,0,6,0,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step21096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21097⟩, True.intro⟩, step21098⟩, True.intro⟩, step21099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21100⟩, step21101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11369 : Forces 15 137 12 [1,3,0,0,11,6,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step11370 : Forces 15 137 12 [1,3,0,0,0,6,11,9,8,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step11371 : Forces 15 137 12 [1,3,0,0,0,6,0,9,8,10,11,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628731231882e51cc4cf34618830c2),(1,p 0x3a7316318a2649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step11372 : Forces 15 137 12 [1,3,0,0,0,6,0,9,8,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5055 : Forces 15 137 11 [1,3,0,0,0,6,0,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step11366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11367⟩, step11368⟩, step11369⟩, True.intro⟩, step11370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11371⟩, step11372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11373 : Forces 15 137 12 [1,3,0,0,0,6,0,9,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step21102 : Forces 15 137 13 [1,3,11,0,0,6,0,9,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step21103 : Forces 15 137 13 [1,3,11,12,0,6,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 10001 [(286,p 0x74e62ce96a48b520a92731118a40c51862883142),(857,p 0xe9cc5972d4914a41320e61e3148),(571,p 0xe98c5972d4914a41120e61a3148)] ?_
  decide +kernel

theorem step30670 : Forces 15 137 14 [1,3,11,0,12,6,0,9,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step30671 : Forces 15 137 14 [1,3,11,13,12,6,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step30672 : Forces 15 137 14 [1,3,11,0,12,6,13,9,8,0,10,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1d398b3a6a922d4816a38a51878c41862083102),(967,p 0x74e62cb96a48a52068841842082102),(645,p 0xc6305294)] ?_
  decide +kernel

theorem step30673 : Forces 15 137 14 [1,3,11,0,12,6,0,9,8,13,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step30674 : Forces 15 137 14 [1,3,11,0,12,6,0,9,8,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step21104 : Forces 15 137 13 [1,3,11,0,12,6,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step30670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30671⟩, True.intro⟩, True.intro⟩, step30672⟩, True.intro⟩, True.intro⟩, step30673⟩, True.intro⟩, step30674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21105 : Forces 15 137 13 [1,3,11,0,0,6,12,9,8,0,10,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x63182d4a1a2108)] ?_
  decide +kernel

theorem step21106 : Forces 15 137 13 [1,3,11,0,0,6,0,9,8,12,10,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21107 : Forces 15 137 13 [1,3,11,0,0,6,0,9,8,0,10,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step11374 : Forces 15 137 12 [1,3,11,0,0,6,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step21102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21103⟩, step21104⟩, True.intro⟩, step21105⟩, True.intro⟩, True.intro⟩, step21106⟩, True.intro⟩, step21107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11375 : Forces 15 137 12 [1,3,0,11,0,6,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39491aa41728e626414834618830c2),(209,p 0xe9cc59d314916a41524e622394834618830c2),(833,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11376 : Forces 15 137 12 [1,3,0,0,11,6,0,9,8,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step11377 : Forces 15 137 12 [1,3,0,0,0,6,11,9,8,0,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step11378 : Forces 15 137 12 [1,3,0,0,0,6,0,9,8,11,10,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628731231882e51cc4cf34618830c2),(1,p 0x3a7316318a2649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step11379 : Forces 15 137 12 [1,3,0,0,0,6,0,9,8,0,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x325a9229482641cc3cd24418820c2)] ?_
  decide +kernel

theorem step5056 : Forces 15 137 11 [1,3,0,0,0,6,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step11373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11374⟩, step11375⟩, step11376⟩, True.intro⟩, step11377⟩, True.intro⟩, True.intro⟩, step11378⟩, True.intro⟩, step11379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5057 : Forces 15 137 11 [1,3,0,0,0,6,0,9,8,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step2342 : Forces 15 137 10 [1,3,0,0,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5051⟩, step5052⟩, step5053⟩, True.intro⟩, step5054⟩, True.intro⟩, True.intro⟩, step5055⟩, step5056⟩, step5057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5058 : Forces 15 137 11 [1,3,0,0,0,6,0,0,8,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa49cc44f34518828c2),(2,p 0x3ae96b50b5a4aa641cc3cd24418820c2),(2,p 0x74b5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5059 : Forces 15 137 11 [1,3,10,0,0,6,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 10000 [(303,p 0x1d74e5a872d25d728e62678c41862083102),(303,p 0x1d74e5a872d25d528e62278c41862083102),(152,p 0xeae5ad44d11ce61a48841842082102),(757,p 0x3ab96b5134473986922106)] ?_
  decide +kernel

theorem step11380 : Forces 15 137 12 [1,3,0,10,0,6,0,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step11381 : Forces 15 137 12 [1,3,11,10,0,6,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0xeba72d439692ea9473111ca40c51862883142),(527,p 0x1d64b5a85ad255320e61a3148),(526,p 0x3ab96b5133c7398314a)] ?_
  decide +kernel

theorem step11382 : Forces 15 137 12 [1,3,0,10,11,6,0,0,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step11383 : Forces 15 137 12 [1,3,0,10,0,6,11,0,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step21108 : Forces 15 137 13 [1,3,0,10,0,6,0,11,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step21109 : Forces 15 137 13 [1,3,12,10,0,6,0,11,8,9,0,0,5,2] [] Required := by
  refine priced 10003 [(472,p 0x75d396a1ab48b5a0b9473111ca40c51862883142),(94,p 0x7592d6a16b49320e61e3148),(189,p 0x7592d6a16b49320e61a2948),(849,p 0x3ac96b5111ce61a2948),(94,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step21110 : Forces 15 137 13 [1,3,0,10,12,6,0,11,8,9,0,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step21111 : Forces 15 137 13 [1,3,0,10,0,6,12,11,8,9,0,0,5,2] [] Required := by
  refine priced 9999 [(217,p 0x1d74e5a862d22d6826414834618830c2),(218,p 0x1d74e5a862d22d6822394834518828c2),(869,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step21112 : Forces 15 137 13 [1,3,0,10,0,6,0,11,8,9,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step21113 : Forces 15 137 13 [1,3,0,10,0,6,0,11,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11384 : Forces 15 137 12 [1,3,0,10,0,6,0,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step21108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21109⟩, True.intro⟩, step21110⟩, True.intro⟩, step21111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21112⟩, step21113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11385 : Forces 15 137 12 [1,3,0,10,0,6,0,0,8,9,11,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0xe9cc58e62873125d528e622394834618830c2),(555,p 0x3a731655320e61e314824418820c2)] ?_
  decide +kernel

theorem step21114 : Forces 15 137 13 [1,3,0,10,0,6,0,0,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21115 : Forces 15 137 13 [1,3,12,10,0,6,0,0,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step21116 : Forces 15 137 13 [1,3,0,10,12,6,0,0,8,9,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step21117 : Forces 15 137 13 [1,3,0,10,0,6,12,0,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step30675 : Forces 15 137 14 [1,3,0,10,0,6,0,12,8,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30676 : Forces 15 137 14 [1,3,13,10,0,6,0,12,8,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30677 : Forces 15 137 14 [1,3,0,10,13,6,0,12,8,9,0,11,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step36206 : Forces 15 137 15 [1,3,0,10,0,6,13,12,8,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36207 : Forces 15 137 15 [1,3,14,10,0,6,13,12,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step36208 : Forces 15 137 15 [1,3,0,10,14,6,13,12,8,9,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step36209 : Forces 15 137 15 [1,3,0,10,0,6,13,12,8,9,14,11,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step30678 : Forces 15 137 14 [1,3,0,10,0,6,13,12,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step36206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36207⟩, True.intro⟩, step36208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30679 : Forces 15 137 14 [1,3,0,10,0,6,0,12,8,9,13,11,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step21118 : Forces 15 137 13 [1,3,0,10,0,6,0,12,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step30675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30676⟩, True.intro⟩, step30677⟩, True.intro⟩, step30678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21119 : Forces 15 137 13 [1,3,0,10,0,6,0,0,8,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step11386 : Forces 15 137 12 [1,3,0,10,0,6,0,0,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step21114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21115⟩, True.intro⟩, step21116⟩, True.intro⟩, step21117⟩, step21118⟩, True.intro⟩, True.intro⟩, step21119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5060 : Forces 15 137 11 [1,3,0,10,0,6,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11381⟩, True.intro⟩, step11382⟩, True.intro⟩, step11383⟩, step11384⟩, True.intro⟩, True.intro⟩, step11385⟩, step11386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5061 : Forces 15 137 11 [1,3,0,0,10,6,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 10006 [(240,p 0x1d74e5a872d25d528e614729134618830c2),(479,p 0x1d74e5a872d25d524e612728f34618830c2),(119,p 0xeb25ad44d11ce60e72891c318818c2),(300,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step11387 : Forces 15 137 12 [1,3,0,0,0,6,10,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step11388 : Forces 15 137 12 [1,3,11,0,0,6,10,0,8,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step21120 : Forces 15 137 13 [1,3,0,11,0,6,10,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21121 : Forces 15 137 13 [1,3,12,11,0,6,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step21122 : Forces 15 137 13 [1,3,0,11,12,6,10,0,8,9,0,0,5,2] [] Required := by
  refine priced 10005 [(333,p 0x75d396a1cb4992d0716830a4144a083c718838c2),(334,p 0x75d396a1cb495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step21123 : Forces 15 137 13 [1,3,0,11,0,6,10,12,8,9,0,0,5,2] [] Required := by
  refine priced 9999 [(217,p 0x1d74e5a862d22d6826414834618830c2),(218,p 0x1d74e5a862d22d6822394834518828c2),(869,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step21124 : Forces 15 137 13 [1,3,0,11,0,6,10,0,8,9,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step21125 : Forces 15 137 13 [1,3,0,11,0,6,10,0,8,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step11389 : Forces 15 137 12 [1,3,0,11,0,6,10,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step21120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21121⟩, True.intro⟩, step21122⟩, True.intro⟩, True.intro⟩, step21123⟩, True.intro⟩, True.intro⟩, step21124⟩, step21125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11390 : Forces 15 137 12 [1,3,0,0,11,6,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step11391 : Forces 15 137 12 [1,3,0,0,0,6,10,11,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step11392 : Forces 15 137 12 [1,3,0,0,0,6,10,0,8,9,11,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11393 : Forces 15 137 12 [1,3,0,0,0,6,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5062 : Forces 15 137 11 [1,3,0,0,0,6,10,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11388⟩, step11389⟩, step11390⟩, True.intro⟩, True.intro⟩, step11391⟩, True.intro⟩, True.intro⟩, step11392⟩, step11393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11394 : Forces 15 137 12 [1,3,0,0,0,6,0,10,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step11395 : Forces 15 137 12 [1,3,11,0,0,6,0,10,8,9,0,0,5,2] [] Required := by
  refine priced 9998 [(286,p 0xeba72d4396918b41528e62678c41862083102),(285,p 0xeba72d4396916b41528e62678c41862083102),(286,p 0x7592d6a16b49320e61a58841842082102),(572,p 0xeae5ad44473986922106)] ?_
  decide +kernel

theorem step21126 : Forces 15 137 13 [1,3,0,11,0,6,0,10,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step21127 : Forces 15 137 13 [1,3,12,11,0,6,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step21128 : Forces 15 137 13 [1,3,0,11,12,6,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step21129 : Forces 15 137 13 [1,3,0,11,0,6,12,10,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step21130 : Forces 15 137 13 [1,3,0,11,0,6,0,10,8,9,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step21131 : Forces 15 137 13 [1,3,0,11,0,6,0,10,8,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step11396 : Forces 15 137 12 [1,3,0,11,0,6,0,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step21126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21127⟩, True.intro⟩, step21128⟩, True.intro⟩, step21129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21130⟩, step21131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11397 : Forces 15 137 12 [1,3,0,0,11,6,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step11398 : Forces 15 137 12 [1,3,0,0,0,6,11,10,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step11399 : Forces 15 137 12 [1,3,0,0,0,6,0,10,8,9,11,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628731231882e51cc4cf34618830c2),(1,p 0x3a7316318a2649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step11400 : Forces 15 137 12 [1,3,0,0,0,6,0,10,8,9,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step5063 : Forces 15 137 11 [1,3,0,0,0,6,0,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11395⟩, step11396⟩, step11397⟩, True.intro⟩, step11398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11399⟩, step11400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5064 : Forces 15 137 11 [1,3,0,0,0,6,0,0,8,9,10,0,5,2] [] Required := by
  refine priced 9997 [(395,p 0x1d398b1cc50e624cae59cc4cf34618830c2),(131,p 0x1d398b1cc50e624baa49cc44f34518828c2),(132,p 0x1d398b1cc50e624baa49cc3cf34518828c2),(131,p 0x1d398b1cc50c624baa49cc3cf34518828c2),(395,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5065 : Forces 15 137 11 [1,3,0,0,0,6,0,0,8,9,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step2343 : Forces 15 137 10 [1,3,0,0,0,6,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step5058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5059⟩, step5060⟩, step5061⟩, True.intro⟩, step5062⟩, step5063⟩, True.intro⟩, True.intro⟩, step5064⟩, step5065⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
