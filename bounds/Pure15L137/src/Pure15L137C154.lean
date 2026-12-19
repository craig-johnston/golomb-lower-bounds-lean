import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5570 : Forces 15 137 11 [1,3,0,0,0,8,0,6,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a49cc44f34518828c2),(2,p 0x3aeae5a9229482641cc3cd24418820c2),(2,p 0x1d5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step5571 : Forces 15 137 11 [1,3,10,0,0,8,0,6,9,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xcae52941ce7162108)] ?_
  decide +kernel

theorem step12689 : Forces 15 137 12 [1,3,0,10,0,8,0,6,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step12690 : Forces 15 137 12 [1,3,11,10,0,8,0,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step12691 : Forces 15 137 12 [1,3,0,10,11,8,0,6,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xebae98a48b520a92730939441c834618830c2),(454,p 0xebae98a48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12692 : Forces 15 137 12 [1,3,0,10,0,8,11,6,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step12693 : Forces 15 137 12 [1,3,0,10,0,8,0,6,9,11,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xeba72d4396918b41728e626414834618830c2),(1,p 0xeba72d4396918b41528e626414834618830c2),(1,p 0x3ae96b51320e61a314824418820c2),(2,p 0x3ad96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step12694 : Forces 15 137 12 [1,3,0,10,0,8,0,6,9,0,11,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step12695 : Forces 15 137 12 [1,3,0,10,0,8,0,6,9,0,0,11,5,2] [] Required := by
  refine priced 10004 [(455,p 0x75d394918a41528e626414834618830c2),(151,p 0x757294914a41324e61e314824418820c2),(530,p 0x757294914a41320e61a314824418820c2),(76,p 0x657294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step5572 : Forces 15 137 11 [1,3,0,10,0,8,0,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12690⟩, True.intro⟩, step12691⟩, True.intro⟩, step12692⟩, True.intro⟩, True.intro⟩, step12693⟩, step12694⟩, step12695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12696 : Forces 15 137 12 [1,3,0,0,10,8,0,6,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step12697 : Forces 15 137 12 [1,3,11,0,10,8,0,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step12698 : Forces 15 137 12 [1,3,0,11,10,8,0,6,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xebae98a48b520a92730939441c834618830c2),(454,p 0xebae98a48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12699 : Forces 15 137 12 [1,3,0,0,10,8,11,6,9,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step12700 : Forces 15 137 12 [1,3,0,0,10,8,0,6,9,11,0,0,5,2] [] Required := by
  refine priced 9999 [(344,p 0xeba72d439691ab41728e614729134618830c2),(137,p 0xeba72d4396918b41528e612729134618830c2),(69,p 0xeba72d42d6916b41528e612729134618830c2),(137,p 0xeba72d42d6916b41528e612728f34618830c2),(516,p 0x1d2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step22962 : Forces 15 137 13 [1,3,0,0,10,8,0,6,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step22963 : Forces 15 137 13 [1,3,12,0,10,8,0,6,9,0,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step22964 : Forces 15 137 13 [1,3,0,12,10,8,0,6,9,0,11,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step22965 : Forces 15 137 13 [1,3,0,0,10,8,12,6,9,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step22966 : Forces 15 137 13 [1,3,0,0,10,8,0,6,9,12,11,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step31592 : Forces 15 137 14 [1,3,0,0,10,8,0,6,9,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31593 : Forces 15 137 14 [1,3,13,0,10,8,0,6,9,0,11,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step31594 : Forces 15 137 14 [1,3,0,13,10,8,0,6,9,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step31595 : Forces 15 137 14 [1,3,0,0,10,8,13,6,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step31596 : Forces 15 137 14 [1,3,0,0,10,8,0,6,9,13,11,12,5,2] [] Required := by
  refine collision 7 10 10 13 28 ?_
  decide +kernel

theorem step22967 : Forces 15 137 13 [1,3,0,0,10,8,0,6,9,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step31592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31593⟩, step31594⟩, True.intro⟩, True.intro⟩, step31595⟩, True.intro⟩, True.intro⟩, step31596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12701 : Forces 15 137 12 [1,3,0,0,10,8,0,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22963⟩, step22964⟩, True.intro⟩, True.intro⟩, step22965⟩, True.intro⟩, True.intro⟩, step22966⟩, True.intro⟩, step22967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12702 : Forces 15 137 12 [1,3,0,0,10,8,0,6,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step5573 : Forces 15 137 11 [1,3,0,0,10,8,0,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12697⟩, step12698⟩, True.intro⟩, True.intro⟩, step12699⟩, True.intro⟩, True.intro⟩, step12700⟩, step12701⟩, step12702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5574 : Forces 15 137 11 [1,3,0,0,0,8,10,6,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(952,p 0xebab96a48a520528e44f24418820c2),(477,p 0x75d5cb52452903cd24418820c2),(476,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step12703 : Forces 15 137 12 [1,3,0,0,0,8,0,6,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step12704 : Forces 15 137 12 [1,3,11,0,0,8,0,6,9,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step12705 : Forces 15 137 12 [1,3,0,11,0,8,0,6,9,10,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xeba72d439691cb41728e626414834618830c2),(1,p 0xeba72d4396918b41528e626414834618830c2),(2,p 0x3ad96b51320e61a314824418820c2),(1,p 0x3ac96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step12706 : Forces 15 137 12 [1,3,0,0,11,8,0,6,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step12707 : Forces 15 137 12 [1,3,0,0,0,8,11,6,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step12708 : Forces 15 137 12 [1,3,0,0,0,8,0,6,9,10,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step22968 : Forces 15 137 13 [1,3,0,0,0,8,0,6,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step22969 : Forces 15 137 13 [1,3,12,0,0,8,0,6,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step31597 : Forces 15 137 14 [1,3,0,12,0,8,0,6,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31598 : Forces 15 137 14 [1,3,13,12,0,8,0,6,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step31599 : Forces 15 137 14 [1,3,0,12,13,8,0,6,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step31600 : Forces 15 137 14 [1,3,0,12,0,8,13,6,9,10,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31601 : Forces 15 137 14 [1,3,0,12,0,8,0,6,9,10,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step22970 : Forces 15 137 13 [1,3,0,12,0,8,0,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step31597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31598⟩, True.intro⟩, step31599⟩, True.intro⟩, step31600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22971 : Forces 15 137 13 [1,3,0,0,12,8,0,6,9,10,0,11,5,2] [] Required := by
  refine priced 10004 [(290,p 0x3a72d439691cb41728e614729134618830c2),(145,p 0x3a72d4396918b41528e612729134618830c2),(145,p 0x3a72d4396918b41528e612728f34618830c2),(1014,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step22972 : Forces 15 137 13 [1,3,0,0,0,8,12,6,9,10,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22973 : Forces 15 137 13 [1,3,0,0,0,8,0,6,9,10,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step12709 : Forces 15 137 12 [1,3,0,0,0,8,0,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step22968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22969⟩, step22970⟩, step22971⟩, True.intro⟩, step22972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5575 : Forces 15 137 11 [1,3,0,0,0,8,0,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step12703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12704⟩, step12705⟩, step12706⟩, True.intro⟩, step12707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12708⟩, step12709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12710 : Forces 15 137 12 [1,3,0,0,0,8,0,6,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step12711 : Forces 15 137 12 [1,3,11,0,0,8,0,6,9,0,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step12712 : Forces 15 137 12 [1,3,0,11,0,8,0,6,9,0,10,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step22974 : Forces 15 137 13 [1,3,0,0,11,8,0,6,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step22975 : Forces 15 137 13 [1,3,12,0,11,8,0,6,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step22976 : Forces 15 137 13 [1,3,0,12,11,8,0,6,9,0,10,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step22977 : Forces 15 137 13 [1,3,0,0,11,8,12,6,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(789,p 0x1d398b3a5a922d4814a38f2c518828c2),(264,p 0xe9cc5972d4914a40d24418820c2),(263,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step22978 : Forces 15 137 13 [1,3,0,0,11,8,0,6,9,12,10,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step22979 : Forces 15 137 13 [1,3,0,0,11,8,0,6,9,0,10,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12713 : Forces 15 137 12 [1,3,0,0,11,8,0,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step22974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22975⟩, step22976⟩, True.intro⟩, True.intro⟩, step22977⟩, True.intro⟩, True.intro⟩, step22978⟩, True.intro⟩, step22979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12714 : Forces 15 137 12 [1,3,0,0,0,8,11,6,9,0,10,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step12715 : Forces 15 137 12 [1,3,0,0,0,8,0,6,9,11,10,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step12716 : Forces 15 137 12 [1,3,0,0,0,8,0,6,9,0,10,11,5,2] [] Required := by
  refine priced 4998 [(128,p 0x3a729239482e51cc4d134618830c2),(513,p 0x2e5a9229482641cc3cd24418820c2),(128,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step5576 : Forces 15 137 11 [1,3,0,0,0,8,0,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step12710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12711⟩, step12712⟩, step12713⟩, True.intro⟩, step12714⟩, True.intro⟩, True.intro⟩, step12715⟩, True.intro⟩, step12716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5577 : Forces 15 137 11 [1,3,0,0,0,8,0,6,9,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 13 15 ?_
  decide +kernel

theorem step2459 : Forces 15 137 10 [1,3,0,0,0,8,0,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5571⟩, step5572⟩, step5573⟩, True.intro⟩, step5574⟩, True.intro⟩, True.intro⟩, step5575⟩, step5576⟩, step5577⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
