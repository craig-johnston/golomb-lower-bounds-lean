import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4986 : Forces 15 137 11 [1,3,0,0,0,6,0,8,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a49cc44f34518828c2),(2,p 0x3aeae5a9229482641cc3cd24418820c2),(2,p 0x1d5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step11121 : Forces 15 137 12 [1,3,10,0,0,6,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e62278c41852082902),(2,p 0x1d7572d4914a41320e61e68841842082102),(2,p 0xeaea94a4911ce61a2108)] ?_
  decide +kernel

theorem step11122 : Forces 15 137 12 [1,3,10,11,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x3aeae5a9229482641cc3c62902946),(416,p 0x3aeae5a9229482641cc3462902946),(417,p 0x3acae5a9229482641cc3462902946),(417,p 0x1d6572d4914a41320e61a3148),(416,p 0x1d657294914a4111ce61a3148)] ?_
  decide +kernel

theorem step11123 : Forces 15 137 12 [1,3,10,0,11,6,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step11124 : Forces 15 137 12 [1,3,10,0,0,6,11,8,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step20716 : Forces 15 137 13 [1,3,10,0,0,6,0,8,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e62278c41852082902),(2,p 0x75d2d6a16b49320e61e68841842082102),(2,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step20717 : Forces 15 137 13 [1,3,10,12,0,6,0,8,9,11,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step20718 : Forces 15 137 13 [1,3,10,0,12,6,0,8,9,11,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b58739c2108)] ?_
  decide +kernel

theorem step20719 : Forces 15 137 13 [1,3,10,0,0,6,12,8,9,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step20720 : Forces 15 137 13 [1,3,10,0,0,6,0,8,9,11,12,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step20721 : Forces 15 137 13 [1,3,10,0,0,6,0,8,9,11,0,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step11125 : Forces 15 137 12 [1,3,10,0,0,6,0,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20717⟩, step20718⟩, True.intro⟩, step20719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20720⟩, step20721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20722 : Forces 15 137 13 [1,3,10,0,0,6,0,8,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step20723 : Forces 15 137 13 [1,3,10,12,0,6,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 10001 [(286,p 0x74e62ce96a48b520a92731118a40c51862883142),(857,p 0xe9cc5972d4914a41320e61e3148),(571,p 0xe98c5972d4914a41120e61a3148)] ?_
  decide +kernel

theorem step20724 : Forces 15 137 13 [1,3,10,0,12,6,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a50739c2108)] ?_
  decide +kernel

theorem step20725 : Forces 15 137 13 [1,3,10,0,0,6,12,8,9,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b2e5a9229481e68841842082102)] ?_
  decide +kernel

theorem step20726 : Forces 15 137 13 [1,3,10,0,0,6,0,8,9,12,11,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step20727 : Forces 15 137 13 [1,3,10,0,0,6,0,8,9,0,11,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step11126 : Forces 15 137 12 [1,3,10,0,0,6,0,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step20722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20723⟩, step20724⟩, True.intro⟩, step20725⟩, True.intro⟩, True.intro⟩, step20726⟩, True.intro⟩, step20727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11127 : Forces 15 137 12 [1,3,10,0,0,6,0,8,9,0,0,11,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x7572d4914a41320e61e68841842082102),(476,p 0x2ea94a4911ce61a2108),(952,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step4987 : Forces 15 137 11 [1,3,10,0,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11122⟩, step11123⟩, True.intro⟩, step11124⟩, True.intro⟩, True.intro⟩, step11125⟩, step11126⟩, step11127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11128 : Forces 15 137 12 [1,3,0,10,0,6,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step11129 : Forces 15 137 12 [1,3,11,10,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x3aeae5a9229482641cc3c62902946),(416,p 0x3aeae5a9229482641cc3462902946),(417,p 0x3acae5a9229482641cc3462902946),(417,p 0x1d6572d4914a41320e61a3148),(416,p 0x1d657294914a4111ce61a3148)] ?_
  decide +kernel

theorem step11130 : Forces 15 137 12 [1,3,0,10,11,6,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step11131 : Forces 15 137 12 [1,3,0,10,0,6,11,8,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step20728 : Forces 15 137 13 [1,3,0,10,0,6,0,8,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step20729 : Forces 15 137 13 [1,3,12,10,0,6,0,8,9,11,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step20730 : Forces 15 137 13 [1,3,0,10,12,6,0,8,9,11,0,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step20731 : Forces 15 137 13 [1,3,0,10,0,6,12,8,9,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step20732 : Forces 15 137 13 [1,3,0,10,0,6,0,8,9,11,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step20733 : Forces 15 137 13 [1,3,0,10,0,6,0,8,9,11,0,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step11132 : Forces 15 137 12 [1,3,0,10,0,6,0,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20729⟩, True.intro⟩, step20730⟩, True.intro⟩, step20731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20732⟩, step20733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11133 : Forces 15 137 12 [1,3,0,10,0,6,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39491aa41728e626414834618830c2),(209,p 0xe9cc59d314916a41524e622394834618830c2),(833,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11134 : Forces 15 137 12 [1,3,0,10,0,6,0,8,9,0,0,11,5,2] [] Required := by
  refine priced 10004 [(455,p 0x75d394918a41528e626414834618830c2),(151,p 0x757294914a41324e61e314824418820c2),(455,p 0x757294914a41320e61a314824418820c2),(151,p 0x6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step4988 : Forces 15 137 11 [1,3,0,10,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11129⟩, True.intro⟩, step11130⟩, True.intro⟩, step11131⟩, True.intro⟩, True.intro⟩, step11132⟩, step11133⟩, step11134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11135 : Forces 15 137 12 [1,3,0,0,10,6,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step11136 : Forces 15 137 12 [1,3,11,0,10,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xebae98a48b520a92730939478c41862083102),(370,p 0x3ab94a50739c2108),(1482,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step11137 : Forces 15 137 12 [1,3,0,11,10,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xebae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step11138 : Forces 15 137 12 [1,3,0,0,10,6,11,8,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step11139 : Forces 15 137 12 [1,3,0,0,10,6,0,8,9,11,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step20734 : Forces 15 137 13 [1,3,0,0,10,6,0,8,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step20735 : Forces 15 137 13 [1,3,12,0,10,6,0,8,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step20736 : Forces 15 137 13 [1,3,0,12,10,6,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 10000 [(341,p 0x74e62ce98a48b520a94730939441c834618830c2),(114,p 0x74e62ce98a48b520a92730839439c834618830c2),(340,p 0x74e62ce98a48b520a92730839439c834518828c2),(114,p 0x74e62cd96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step20737 : Forces 15 137 13 [1,3,0,0,10,6,12,8,9,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step20738 : Forces 15 137 13 [1,3,0,0,10,6,0,8,9,12,11,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20739 : Forces 15 137 13 [1,3,0,0,10,6,0,8,9,0,11,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step11140 : Forces 15 137 12 [1,3,0,0,10,6,0,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step20734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20735⟩, step20736⟩, True.intro⟩, True.intro⟩, step20737⟩, True.intro⟩, True.intro⟩, step20738⟩, True.intro⟩, step20739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11141 : Forces 15 137 12 [1,3,0,0,10,6,0,8,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step4989 : Forces 15 137 11 [1,3,0,0,10,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11136⟩, step11137⟩, True.intro⟩, True.intro⟩, step11138⟩, True.intro⟩, True.intro⟩, step11139⟩, step11140⟩, step11141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4990 : Forces 15 137 11 [1,3,0,0,0,6,10,8,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(952,p 0xebab96a48a520528e44f24418820c2),(477,p 0x75d5cb52452903cd24418820c2),(476,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step11142 : Forces 15 137 12 [1,3,0,0,0,6,0,8,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step20740 : Forces 15 137 13 [1,3,11,0,0,6,0,8,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e62278c41852082902),(2,p 0x75d2d6a16b49320e61e68841842082102),(2,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step20741 : Forces 15 137 13 [1,3,11,12,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step20742 : Forces 15 137 13 [1,3,11,0,12,6,0,8,9,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b58739c2108)] ?_
  decide +kernel

theorem step20743 : Forces 15 137 13 [1,3,11,0,0,6,12,8,9,10,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xeb25ad42d691e58841842082102),(833,p 0x7572d6a1a2108),(833,p 0x192d6b1a2108)] ?_
  decide +kernel

theorem step20744 : Forces 15 137 13 [1,3,11,0,0,6,0,8,9,10,12,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step20745 : Forces 15 137 13 [1,3,11,0,0,6,0,8,9,10,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11143 : Forces 15 137 12 [1,3,11,0,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20741⟩, step20742⟩, True.intro⟩, step20743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20744⟩, step20745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20746 : Forces 15 137 13 [1,3,0,11,0,6,0,8,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step20747 : Forces 15 137 13 [1,3,12,11,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step20748 : Forces 15 137 13 [1,3,0,11,12,6,0,8,9,10,0,0,5,2] [] Required := by
  refine priced 9996 [(130,p 0x75d396a1cb48e5a0b96730a39449c834618830c2),(26,p 0x75d396a18b48b5a0a94730939441c834618830c2),(651,p 0x75d396a18b48b5a0a94730839439c834618830c2),(26,p 0x75d316a16b48b5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step20749 : Forces 15 137 13 [1,3,0,11,0,6,12,8,9,10,0,0,5,2] [] Required := by
  refine priced 84 [(4,p 0x3ae9cb50e5a462d02d6726414834618830c2),(3,p 0xeb65ad42d691a314824418820c2),(3,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step20750 : Forces 15 137 13 [1,3,0,11,0,6,0,8,9,10,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step20751 : Forces 15 137 13 [1,3,0,11,0,6,0,8,9,10,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11144 : Forces 15 137 12 [1,3,0,11,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20747⟩, True.intro⟩, step20748⟩, True.intro⟩, step20749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20750⟩, step20751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11145 : Forces 15 137 12 [1,3,0,0,11,6,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step11146 : Forces 15 137 12 [1,3,0,0,0,6,11,8,9,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step11147 : Forces 15 137 12 [1,3,0,0,0,6,0,8,9,10,11,0,5,2] [] Required := by
  refine priced 100 [(1,p 0xe9cc58e628731239882e59cc4d13c618830c2),(5,p 0xe9cc58e628731239882e59cc4cf34618830c2),(1,p 0x74e62c731431892e59cc4cf34618830c2)] ?_
  decide +kernel

theorem step20752 : Forces 15 137 13 [1,3,0,0,0,6,0,8,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step20753 : Forces 15 137 13 [1,3,12,0,0,6,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step30512 : Forces 15 137 14 [1,3,0,12,0,6,0,8,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30513 : Forces 15 137 14 [1,3,13,12,0,6,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30514 : Forces 15 137 14 [1,3,0,12,13,6,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30515 : Forces 15 137 14 [1,3,0,12,0,6,13,8,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step30516 : Forces 15 137 14 [1,3,0,12,0,6,0,8,9,10,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step20754 : Forces 15 137 13 [1,3,0,12,0,6,0,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step30512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30513⟩, True.intro⟩, step30514⟩, True.intro⟩, step30515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20755 : Forces 15 137 13 [1,3,0,0,12,6,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20756 : Forces 15 137 13 [1,3,0,0,0,6,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step20757 : Forces 15 137 13 [1,3,0,0,0,6,0,8,9,10,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step11148 : Forces 15 137 12 [1,3,0,0,0,6,0,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step20752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20753⟩, step20754⟩, step20755⟩, True.intro⟩, step20756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4991 : Forces 15 137 11 [1,3,0,0,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step11142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11143⟩, step11144⟩, step11145⟩, True.intro⟩, step11146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11147⟩, step11148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11149 : Forces 15 137 12 [1,3,0,0,0,6,0,8,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step20758 : Forces 15 137 13 [1,3,11,0,0,6,0,8,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step20759 : Forces 15 137 13 [1,3,11,12,0,6,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 10001 [(286,p 0x74e62ce96a48b520a92731118a40c51862883142),(857,p 0xe9cc5972d4914a41320e61e3148),(571,p 0xe98c5972d4914a41120e61a3148)] ?_
  decide +kernel

theorem step30517 : Forces 15 137 14 [1,3,11,0,12,6,0,8,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step30518 : Forces 15 137 14 [1,3,11,13,12,6,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step30519 : Forces 15 137 14 [1,3,11,0,12,6,13,8,9,0,10,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x1d398b3a7292314816a38a51878c41862083102),(967,p 0x74e62cb96a48a52068841842082102)] ?_
  decide +kernel

theorem step30520 : Forces 15 137 14 [1,3,11,0,12,6,0,8,9,13,10,0,5,2] [] Required := by
  refine priced 10000 [(462,p 0x3a7316398a1cc48e620b94730939478c41862083102),(307,p 0x1d398b1cc50c624b94730939478c41862083102)] ?_
  decide +kernel

theorem step30521 : Forces 15 137 14 [1,3,11,0,12,6,0,8,9,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step20760 : Forces 15 137 13 [1,3,11,0,12,6,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step30517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30518⟩, True.intro⟩, True.intro⟩, step30519⟩, True.intro⟩, True.intro⟩, step30520⟩, True.intro⟩, step30521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20761 : Forces 15 137 13 [1,3,11,0,0,6,12,8,9,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b2e5a9229481e68841842082102)] ?_
  decide +kernel

theorem step20762 : Forces 15 137 13 [1,3,11,0,0,6,0,8,9,12,10,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step20763 : Forces 15 137 13 [1,3,11,0,0,6,0,8,9,0,10,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step11150 : Forces 15 137 12 [1,3,11,0,0,6,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step20758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20759⟩, step20760⟩, True.intro⟩, step20761⟩, True.intro⟩, True.intro⟩, step20762⟩, True.intro⟩, step20763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11151 : Forces 15 137 12 [1,3,0,11,0,6,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39491aa41728e626414834618830c2),(209,p 0xe9cc59d314916a41524e622394834618830c2),(833,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11152 : Forces 15 137 12 [1,3,0,0,11,6,0,8,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step11153 : Forces 15 137 12 [1,3,0,0,0,6,11,8,9,0,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step11154 : Forces 15 137 12 [1,3,0,0,0,6,0,8,9,11,10,0,5,2] [] Required := by
  refine priced 100 [(1,p 0xe9cc58e628731239882e59cc4d13c618830c2),(5,p 0xe9cc58e628731239882e59cc4cf34618830c2),(1,p 0x74e62c731431892e59cc4cf34618830c2)] ?_
  decide +kernel

theorem step11155 : Forces 15 137 12 [1,3,0,0,0,6,0,8,9,0,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x325a9229482641cc3cd24418820c2)] ?_
  decide +kernel

theorem step4992 : Forces 15 137 11 [1,3,0,0,0,6,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step11149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11150⟩, step11151⟩, step11152⟩, True.intro⟩, step11153⟩, True.intro⟩, True.intro⟩, step11154⟩, True.intro⟩, step11155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4993 : Forces 15 137 11 [1,3,0,0,0,6,0,8,9,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step2333 : Forces 15 137 10 [1,3,0,0,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4987⟩, step4988⟩, step4989⟩, True.intro⟩, step4990⟩, True.intro⟩, True.intro⟩, step4991⟩, step4992⟩, step4993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4994 : Forces 15 137 11 [1,3,0,0,0,6,0,8,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step11156 : Forces 15 137 12 [1,3,10,0,0,6,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step11157 : Forces 15 137 12 [1,3,10,11,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(513,p 0xeba72d464b4a0a9473111ca40c51862883142),(256,p 0x1d74c5a8b94941120e61a3148),(769,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step11158 : Forces 15 137 12 [1,3,10,0,11,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(370,p 0xeba72d464b4a0a92730839478c41862083102),(371,p 0xeba72d45cb4a0a92730839468c41862083102),(740,p 0x7572d6a2a4a504473982108),(741,p 0xc96b5894a439ce)] ?_
  decide +kernel

theorem step11159 : Forces 15 137 12 [1,3,10,0,0,6,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(526,p 0xeba72d45cb4a0524e29262278c41862083102),(527,p 0xeb25ad45494a06922106),(1052,p 0xeae5ad45494a06922106)] ?_
  decide +kernel

theorem step20764 : Forces 15 137 13 [1,3,10,0,0,6,0,8,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e62278c41852082902),(2,p 0x75d2d6a16b49320e61e68841842082102),(2,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step20765 : Forces 15 137 13 [1,3,10,12,0,6,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step20766 : Forces 15 137 13 [1,3,10,0,12,6,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x75d396a18b48b5a0a94730839478c41862083102),(689,p 0xeae5ad44473982108),(345,p 0x3ab96b50739c2108),(345,p 0x5ad6)] ?_
  decide +kernel

theorem step20767 : Forces 15 137 13 [1,3,10,0,0,6,12,8,11,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step20768 : Forces 15 137 13 [1,3,10,0,0,6,0,8,11,9,12,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step20769 : Forces 15 137 13 [1,3,10,0,0,6,0,8,11,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11160 : Forces 15 137 12 [1,3,10,0,0,6,0,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20765⟩, step20766⟩, True.intro⟩, step20767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20768⟩, step20769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20770 : Forces 15 137 13 [1,3,10,0,0,6,0,8,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step20771 : Forces 15 137 13 [1,3,10,12,0,6,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x74e62c73145cb4a0a9473111ca40c51862883142),(435,p 0x74e62cb94941120e61a3148),(869,p 0x74c62ca94941120e61a2948)] ?_
  decide +kernel

theorem step38951 : Forces 15 137 16 [1,3,10,0,12,6,0,8,0,9,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step38952 : Forces 15 137 16 [1,3,10,15,12,6,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step40750 : Forces 15 137 17 [1,3,10,0,12,6,15,8,0,9,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d2814938949878c41852082902),(2,p 0x74e62cb94940949c68841842082102),(2,p 0x73185494a02108)] ?_
  decide +kernel

theorem step40751 : Forces 15 137 17 [1,3,10,16,12,6,15,8,0,9,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step40752 : Forces 15 137 17 [1,3,10,0,12,6,15,8,16,9,11,0,5,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step40753 : Forces 15 137 17 [1,3,10,0,12,6,15,8,0,9,11,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step38953 : Forces 15 137 16 [1,3,10,0,12,6,15,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step40750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40752⟩, True.intro⟩, True.intro⟩, step40753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40754 : Forces 15 137 17 [1,3,10,0,12,6,0,8,15,9,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40755 : Forces 15 137 17 [1,3,10,16,12,6,0,8,15,9,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839439c8),(2,p 0x3a73164c839839ca),(2,p 0x398c2239cc)] ?_
  decide +kernel

theorem step40756 : Forces 15 137 17 [1,3,10,0,12,6,16,8,15,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step40757 : Forces 15 137 17 [1,3,10,0,12,6,0,8,15,9,11,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step38954 : Forces 15 137 16 [1,3,10,0,12,6,0,8,15,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step40754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40755⟩, True.intro⟩, True.intro⟩, step40756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38955 : Forces 15 137 16 [1,3,10,0,12,6,0,8,0,9,11,15,5,2] [] Required := by
  refine collision 9 11 11 13 20 ?_
  decide +kernel

theorem step36179 : Forces 15 137 15 [1,3,10,0,12,6,0,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step38951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38952⟩, True.intro⟩, True.intro⟩, step38953⟩, True.intro⟩, step38954⟩, True.intro⟩, True.intro⟩, step38955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30522 : Forces 15 137 14 [1,3,10,0,12,6,0,8,0,9,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36179
  decide +kernel

theorem step20772 : Forces 15 137 13 [1,3,10,0,12,6,0,8,0,9,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30522
  decide +kernel

theorem step20773 : Forces 15 137 13 [1,3,10,0,0,6,12,8,0,9,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step20774 : Forces 15 137 13 [1,3,10,0,0,6,0,8,12,9,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20775 : Forces 15 137 13 [1,3,10,0,0,6,0,8,0,9,11,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step11161 : Forces 15 137 12 [1,3,10,0,0,6,0,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step20770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20771⟩, step20772⟩, True.intro⟩, step20773⟩, True.intro⟩, step20774⟩, True.intro⟩, True.intro⟩, step20775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11162 : Forces 15 137 12 [1,3,10,0,0,6,0,8,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step4995 : Forces 15 137 11 [1,3,10,0,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11157⟩, step11158⟩, True.intro⟩, step11159⟩, True.intro⟩, step11160⟩, True.intro⟩, step11161⟩, step11162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11163 : Forces 15 137 12 [1,3,0,10,0,6,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11164 : Forces 15 137 12 [1,3,11,10,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(513,p 0xeba72d464b4a0a9473111ca40c51862883142),(256,p 0x1d74c5a8b94941120e61a3148),(769,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step11165 : Forces 15 137 12 [1,3,0,10,11,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step20776 : Forces 15 137 13 [1,3,0,10,0,6,11,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step20777 : Forces 15 137 13 [1,3,12,10,0,6,11,8,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step20778 : Forces 15 137 13 [1,3,0,10,12,6,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(81,p 0x3ae9cb51d312814938a4984a4a34618830c2),(244,p 0x3ae9cb51b312814938a4984a4a34618830c2),(163,p 0x3ae9cb5192d2814938a4984a4a34618830c2),(122,p 0x1d74e5a8b96940949c4a4c34418820c2),(122,p 0x1d74c5a8a94940949c4a4c24418820c2),(244,p 0x75d2d6a2a525024418820c2),(244,p 0x7592d6a2a4a5024318818c2)] ?_
  decide +kernel

theorem step20779 : Forces 15 137 13 [1,3,0,10,0,6,11,8,12,9,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(1000,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step20780 : Forces 15 137 13 [1,3,0,10,0,6,11,8,0,9,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step20781 : Forces 15 137 13 [1,3,0,10,0,6,11,8,0,9,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step11166 : Forces 15 137 12 [1,3,0,10,0,6,11,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20777⟩, True.intro⟩, step20778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20779⟩, True.intro⟩, step20780⟩, step20781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20782 : Forces 15 137 13 [1,3,0,10,0,6,0,8,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step20783 : Forces 15 137 13 [1,3,12,10,0,6,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step20784 : Forces 15 137 13 [1,3,0,10,12,6,0,8,11,9,0,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step20785 : Forces 15 137 13 [1,3,0,10,0,6,12,8,11,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step20786 : Forces 15 137 13 [1,3,0,10,0,6,0,8,11,9,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step20787 : Forces 15 137 13 [1,3,0,10,0,6,0,8,11,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11167 : Forces 15 137 12 [1,3,0,10,0,6,0,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20783⟩, True.intro⟩, step20784⟩, True.intro⟩, step20785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20786⟩, step20787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11168 : Forces 15 137 12 [1,3,0,10,0,6,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc58e628c96941528e622394834618828c2),(1,p 0xe9cc58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step20788 : Forces 15 137 13 [1,3,0,10,0,6,0,8,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step20789 : Forces 15 137 13 [1,3,12,10,0,6,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20790 : Forces 15 137 13 [1,3,0,10,12,6,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20791 : Forces 15 137 13 [1,3,0,10,0,6,12,8,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step30523 : Forces 15 137 14 [1,3,0,10,0,6,0,8,12,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30524 : Forces 15 137 14 [1,3,13,10,0,6,0,8,12,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30525 : Forces 15 137 14 [1,3,0,10,13,6,0,8,12,9,0,11,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step30526 : Forces 15 137 14 [1,3,0,10,0,6,13,8,12,9,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30527 : Forces 15 137 14 [1,3,0,10,0,6,0,8,12,9,13,11,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step20792 : Forces 15 137 13 [1,3,0,10,0,6,0,8,12,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step30523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30524⟩, True.intro⟩, step30525⟩, True.intro⟩, step30526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20793 : Forces 15 137 13 [1,3,0,10,0,6,0,8,0,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11169 : Forces 15 137 12 [1,3,0,10,0,6,0,8,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step20788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20789⟩, True.intro⟩, step20790⟩, True.intro⟩, step20791⟩, True.intro⟩, step20792⟩, True.intro⟩, step20793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4996 : Forces 15 137 11 [1,3,0,10,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11164⟩, True.intro⟩, step11165⟩, True.intro⟩, step11166⟩, True.intro⟩, step11167⟩, True.intro⟩, step11168⟩, step11169⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
