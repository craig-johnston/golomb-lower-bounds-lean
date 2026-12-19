import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5610 : Forces 15 137 11 [1,3,0,0,9,0,0,6,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a990628f34518828c2),(2,p 0x3aeae5a9229482688e628d24418820c2),(2,p 0x1d5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step5611 : Forces 15 137 11 [1,3,10,0,9,0,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step12815 : Forces 15 137 12 [1,3,0,10,9,0,0,6,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c8314398834518828c2),(2,p 0x1d7572d4914a413447314318824418820c2),(2,p 0x75754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step12816 : Forces 15 137 12 [1,3,11,10,9,0,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step12817 : Forces 15 137 12 [1,3,0,10,9,11,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xebae98a48b520a92730939441c834618830c2),(454,p 0xebae98a48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12818 : Forces 15 137 12 [1,3,0,10,9,0,11,6,8,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebad96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step12819 : Forces 15 137 12 [1,3,0,10,9,0,0,6,8,11,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step12820 : Forces 15 137 12 [1,3,0,10,9,0,0,6,8,0,11,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0xe9cc59d394918a4154c9314418834618830c2),(303,p 0xe9cc59d314916a4154c831439882c518828c2),(303,p 0xe9cc59b2d4916a4134c831439882c518828c2),(303,p 0xe9cc5992d4916a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step23136 : Forces 15 137 13 [1,3,0,10,9,0,0,6,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step23137 : Forces 15 137 13 [1,3,12,10,9,0,0,6,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23138 : Forces 15 137 13 [1,3,0,10,9,12,0,6,8,0,0,11,5,2] [] Required := by
  refine priced 12 [(1,p 0x3ae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step23139 : Forces 15 137 13 [1,3,0,10,9,0,12,6,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step23140 : Forces 15 137 13 [1,3,0,10,9,0,0,6,8,12,0,11,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d439691ab417549314418834618830c2),(1,p 0x3a72d4396918b415549314418834618830c2),(3,p 0x2d6b22318c1c318818c2)] ?_
  decide +kernel

theorem step31679 : Forces 15 137 14 [1,3,0,10,9,0,0,6,8,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a4154c8314398834518828c2),(2,p 0x172d4914a413447314318824418820c2),(2,p 0x54a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step31680 : Forces 15 137 14 [1,3,13,10,9,0,0,6,8,0,12,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step31681 : Forces 15 137 14 [1,3,0,10,9,13,0,6,8,0,12,11,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step31682 : Forces 15 137 14 [1,3,0,10,9,0,13,6,8,0,12,11,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step31683 : Forces 15 137 14 [1,3,0,10,9,0,0,6,8,13,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step23141 : Forces 15 137 13 [1,3,0,10,9,0,0,6,8,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step31679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31680⟩, True.intro⟩, True.intro⟩, step31681⟩, step31682⟩, True.intro⟩, True.intro⟩, step31683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12821 : Forces 15 137 12 [1,3,0,10,9,0,0,6,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step23136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23137⟩, True.intro⟩, True.intro⟩, step23138⟩, step23139⟩, True.intro⟩, True.intro⟩, step23140⟩, step23141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5612 : Forces 15 137 11 [1,3,0,10,9,0,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12816⟩, True.intro⟩, True.intro⟩, step12817⟩, step12818⟩, True.intro⟩, True.intro⟩, step12819⟩, step12820⟩, step12821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12822 : Forces 15 137 12 [1,3,0,0,9,10,0,6,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step12823 : Forces 15 137 12 [1,3,11,0,9,10,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step12824 : Forces 15 137 12 [1,3,0,11,9,10,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xebae98a48b520a92730939441c834618830c2),(454,p 0xebae98a48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12825 : Forces 15 137 12 [1,3,0,0,9,10,11,6,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step12826 : Forces 15 137 12 [1,3,0,0,9,10,0,6,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step23142 : Forces 15 137 13 [1,3,0,0,9,10,0,6,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31684 : Forces 15 137 14 [1,3,12,0,9,10,0,6,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31685 : Forces 15 137 14 [1,3,12,13,9,10,0,6,8,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31686 : Forces 15 137 14 [1,3,12,0,9,10,13,6,8,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step31687 : Forces 15 137 14 [1,3,12,0,9,10,0,6,8,13,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31688 : Forces 15 137 14 [1,3,12,0,9,10,0,6,8,0,11,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step23143 : Forces 15 137 13 [1,3,12,0,9,10,0,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step31684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31685⟩, True.intro⟩, True.intro⟩, step31686⟩, True.intro⟩, True.intro⟩, step31687⟩, True.intro⟩, step31688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23144 : Forces 15 137 13 [1,3,0,12,9,10,0,6,8,0,11,0,5,2] [] Required := by
  refine priced 9997 [(278,p 0x74e62ce9ca48c520a92730939441c834618830c2),(555,p 0x74e62ce98a48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step23145 : Forces 15 137 13 [1,3,0,0,9,10,12,6,8,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step23146 : Forces 15 137 13 [1,3,0,0,9,10,0,6,8,12,11,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step23147 : Forces 15 137 13 [1,3,0,0,9,10,0,6,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12827 : Forces 15 137 12 [1,3,0,0,9,10,0,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step23142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23143⟩, step23144⟩, True.intro⟩, True.intro⟩, step23145⟩, True.intro⟩, True.intro⟩, step23146⟩, True.intro⟩, step23147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23148 : Forces 15 137 13 [1,3,0,0,9,10,0,6,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23149 : Forces 15 137 13 [1,3,12,0,9,10,0,6,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23150 : Forces 15 137 13 [1,3,0,12,9,10,0,6,8,0,0,11,5,2] [] Required := by
  refine priced 12 [(1,p 0x3ae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step23151 : Forces 15 137 13 [1,3,0,0,9,10,12,6,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step23152 : Forces 15 137 13 [1,3,0,0,9,10,0,6,8,12,0,11,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(333,p 0xb5ac88e73091c318818c2),(333,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step31689 : Forces 15 137 14 [1,3,0,0,9,10,0,6,8,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31690 : Forces 15 137 14 [1,3,13,0,9,10,0,6,8,0,12,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step31691 : Forces 15 137 14 [1,3,0,13,9,10,0,6,8,0,12,11,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step31692 : Forces 15 137 14 [1,3,0,0,9,10,13,6,8,0,12,11,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step31693 : Forces 15 137 14 [1,3,0,0,9,10,0,6,8,13,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step23153 : Forces 15 137 13 [1,3,0,0,9,10,0,6,8,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step31689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31690⟩, step31691⟩, True.intro⟩, True.intro⟩, step31692⟩, True.intro⟩, True.intro⟩, step31693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12828 : Forces 15 137 12 [1,3,0,0,9,10,0,6,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step23148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23149⟩, step23150⟩, True.intro⟩, True.intro⟩, step23151⟩, True.intro⟩, True.intro⟩, step23152⟩, step23153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5613 : Forces 15 137 11 [1,3,0,0,9,10,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12823⟩, step12824⟩, True.intro⟩, True.intro⟩, step12825⟩, True.intro⟩, True.intro⟩, step12826⟩, step12827⟩, step12828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5614 : Forces 15 137 11 [1,3,0,0,9,0,10,6,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d75d2d4916a40a51c992628f2c518828c2),(476,p 0x1d75b2d4916a40a51c990628d2c518828c2),(477,p 0x75954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step5615 : Forces 15 137 11 [1,3,0,0,9,0,0,6,8,10,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x1d74e5a872d231682ea94629134618830c2),(166,p 0x1d74e5a86ad22d682aa92628f34618830c2),(500,p 0x1d74e5a85ad22d682a990628d2c518828c2),(500,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step12829 : Forces 15 137 12 [1,3,0,0,9,0,0,6,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step12830 : Forces 15 137 12 [1,3,11,0,9,0,0,6,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step12831 : Forces 15 137 12 [1,3,0,11,9,0,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0xe9cc59d394918a4154c9314418834618830c2),(303,p 0xe9cc59d314916a4154c831439882c518828c2),(303,p 0xe9cc59b2d4916a4134c831439882c518828c2),(303,p 0xe9cc5992d4916a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step23154 : Forces 15 137 13 [1,3,0,0,9,11,0,6,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31694 : Forces 15 137 14 [1,3,12,0,9,11,0,6,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31695 : Forces 15 137 14 [1,3,12,13,9,11,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31696 : Forces 15 137 14 [1,3,12,0,9,11,13,6,8,0,10,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xe9cc59b2d4916a40a51c68a41852082902),(526,p 0x1cc60a5282108)] ?_
  decide +kernel

theorem step31697 : Forces 15 137 14 [1,3,12,0,9,11,0,6,8,13,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31698 : Forces 15 137 14 [1,3,12,0,9,11,0,6,8,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step23155 : Forces 15 137 13 [1,3,12,0,9,11,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step31694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31695⟩, True.intro⟩, True.intro⟩, step31696⟩, True.intro⟩, True.intro⟩, step31697⟩, True.intro⟩, step31698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23156 : Forces 15 137 13 [1,3,0,12,9,11,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 9997 [(278,p 0x74e62ce9ca48c520a92730939441c834618830c2),(555,p 0x74e62ce98a48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step23157 : Forces 15 137 13 [1,3,0,0,9,11,12,6,8,0,10,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3a731674e5245a902d4714a30f34618830c2),(322,p 0xe9cc5992d4914a40d24418820c2),(645,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step23158 : Forces 15 137 13 [1,3,0,0,9,11,0,6,8,12,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step31699 : Forces 15 137 14 [1,3,0,0,9,11,0,6,8,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31700 : Forces 15 137 14 [1,3,13,0,9,11,0,6,8,0,10,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step31701 : Forces 15 137 14 [1,3,0,13,9,11,0,6,8,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step31702 : Forces 15 137 14 [1,3,0,0,9,11,13,6,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step31703 : Forces 15 137 14 [1,3,0,0,9,11,0,6,8,13,10,12,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step23159 : Forces 15 137 13 [1,3,0,0,9,11,0,6,8,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step31699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31700⟩, step31701⟩, True.intro⟩, True.intro⟩, step31702⟩, True.intro⟩, True.intro⟩, step31703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12832 : Forces 15 137 12 [1,3,0,0,9,11,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step23154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23155⟩, step23156⟩, True.intro⟩, True.intro⟩, step23157⟩, True.intro⟩, True.intro⟩, step23158⟩, True.intro⟩, step23159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12833 : Forces 15 137 12 [1,3,0,0,9,0,11,6,8,0,10,0,5,2] [] Required := by
  refine priced 10000 [(421,p 0xe9cc59d314916a40a51c992628f2c518828c2),(105,p 0xe9cc59d314916a40a51c992628d2c518828c2),(211,p 0xe9cc5992d4916a40a51c992628d2c518828c2),(105,p 0xe9cc5992d4916a40a51c990628d2c518828c2),(369,p 0x74e62cb94a48a52088e628b24418820c2),(52,p 0x74e62cb94a48a52088e628b24318818c2)] ?_
  decide +kernel

theorem step12834 : Forces 15 137 12 [1,3,0,0,9,0,0,6,8,11,10,0,5,2] [] Required := by
  refine priced 10000 [(197,p 0xe9cc58e628731239882eb94629134618830c2),(42,p 0xe9cc58e628731239882ea92628f34518828c2),(15,p 0xe9cc58e628731239882e990628f34518828c2),(42,p 0x74e62c731431892e990628f34518828c2),(479,p 0x74e62c731431892a990628f34518828c2),(98,p 0x74e62c731431892a990628d2c518828c2)] ?_
  decide +kernel

theorem step23160 : Forces 15 137 13 [1,3,0,0,9,0,0,6,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x3a62922d482a990628f34518828c2),(2,p 0x2e5a9229482688e628d24418820c2),(2,p 0x1529492278c62891c318818c2)] ?_
  decide +kernel

theorem step23161 : Forces 15 137 13 [1,3,12,0,9,0,0,6,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23162 : Forces 15 137 13 [1,3,0,12,9,0,0,6,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step23163 : Forces 15 137 13 [1,3,0,0,9,12,0,6,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step23164 : Forces 15 137 13 [1,3,0,0,9,0,12,6,8,0,10,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step23165 : Forces 15 137 13 [1,3,0,0,9,0,0,6,8,12,10,11,5,2] [] Required := by
  refine collision 7 10 10 13 26 ?_
  decide +kernel

theorem step12835 : Forces 15 137 12 [1,3,0,0,9,0,0,6,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step23160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23161⟩, step23162⟩, True.intro⟩, step23163⟩, step23164⟩, True.intro⟩, True.intro⟩, step23165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5616 : Forces 15 137 11 [1,3,0,0,9,0,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step12829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12830⟩, step12831⟩, True.intro⟩, step12832⟩, step12833⟩, True.intro⟩, True.intro⟩, step12834⟩, True.intro⟩, step12835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12836 : Forces 15 137 12 [1,3,0,0,9,0,0,6,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a990628f34518828c2),(2,p 0xeae5a9229482688e628d24418820c2),(2,p 0x5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step12837 : Forces 15 137 12 [1,3,11,0,9,0,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step23166 : Forces 15 137 13 [1,3,0,11,9,0,0,6,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step23167 : Forces 15 137 13 [1,3,12,11,9,0,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step31704 : Forces 15 137 14 [1,3,0,11,9,12,0,6,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step31705 : Forces 15 137 14 [1,3,13,11,9,12,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31706 : Forces 15 137 14 [1,3,0,11,9,12,13,6,8,0,0,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step31707 : Forces 15 137 14 [1,3,0,11,9,12,0,6,8,13,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31708 : Forces 15 137 14 [1,3,0,11,9,12,0,6,8,0,13,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23168 : Forces 15 137 13 [1,3,0,11,9,12,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step31704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31706⟩, True.intro⟩, True.intro⟩, step31707⟩, step31708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31709 : Forces 15 137 14 [1,3,0,11,9,0,12,6,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step31710 : Forces 15 137 14 [1,3,13,11,9,0,12,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31711 : Forces 15 137 14 [1,3,0,11,9,13,12,6,8,0,0,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step31712 : Forces 15 137 14 [1,3,0,11,9,0,12,6,8,13,0,10,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50b5a45ad04c831439882c518828c2),(477,p 0xb5ac318c1c318818c2),(952,p 0x318c)] ?_
  decide +kernel

theorem step31713 : Forces 15 137 14 [1,3,0,11,9,0,12,6,8,0,13,10,5,2] [] Required := by
  refine priced 10001 [(741,p 0xe98a48b520528e4c931439882c518828c2),(370,p 0x5ca5245290447314318824418820c2),(370,p 0xa528318c1c318818c2)] ?_
  decide +kernel

theorem step23169 : Forces 15 137 13 [1,3,0,11,9,0,12,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step31709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31710⟩, True.intro⟩, True.intro⟩, step31711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31712⟩, step31713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23170 : Forces 15 137 13 [1,3,0,11,9,0,0,6,8,12,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step31714 : Forces 15 137 14 [1,3,0,11,9,0,0,6,8,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a4154c8314398834518828c2),(2,p 0x172d4914a413447314318824418820c2),(2,p 0x54a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step31715 : Forces 15 137 14 [1,3,13,11,9,0,0,6,8,0,12,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31716 : Forces 15 137 14 [1,3,0,11,9,13,0,6,8,0,12,10,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step31717 : Forces 15 137 14 [1,3,0,11,9,0,13,6,8,0,12,10,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step31718 : Forces 15 137 14 [1,3,0,11,9,0,0,6,8,13,12,10,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step23171 : Forces 15 137 13 [1,3,0,11,9,0,0,6,8,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step31714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31715⟩, True.intro⟩, True.intro⟩, step31716⟩, step31717⟩, True.intro⟩, True.intro⟩, step31718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12838 : Forces 15 137 12 [1,3,0,11,9,0,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step23166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23167⟩, True.intro⟩, True.intro⟩, step23168⟩, step23169⟩, True.intro⟩, True.intro⟩, step23170⟩, step23171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23172 : Forces 15 137 13 [1,3,0,0,9,11,0,6,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23173 : Forces 15 137 13 [1,3,12,0,9,11,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step31719 : Forces 15 137 14 [1,3,0,12,9,11,0,6,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step31720 : Forces 15 137 14 [1,3,13,12,9,11,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31721 : Forces 15 137 14 [1,3,0,12,9,11,13,6,8,0,0,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step31722 : Forces 15 137 14 [1,3,0,12,9,11,0,6,8,13,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step31723 : Forces 15 137 14 [1,3,0,12,9,11,0,6,8,0,13,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23174 : Forces 15 137 13 [1,3,0,12,9,11,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step31719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31721⟩, True.intro⟩, True.intro⟩, step31722⟩, step31723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23175 : Forces 15 137 13 [1,3,0,0,9,11,12,6,8,0,0,10,5,2] [] Required := by
  refine priced 9999 [(228,p 0x3ae9ca48e5205a8e294614a29334618830c2),(868,p 0x757294914a40d24418820c2),(137,p 0x757294914a40b1c318818c2),(548,p 0x655294914a40b1c318818c2)] ?_
  decide +kernel

theorem step23176 : Forces 15 137 13 [1,3,0,0,9,11,0,6,8,12,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step31724 : Forces 15 137 14 [1,3,0,0,9,11,0,6,8,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31725 : Forces 15 137 14 [1,3,13,0,9,11,0,6,8,0,12,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31726 : Forces 15 137 14 [1,3,0,13,9,11,0,6,8,0,12,10,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step31727 : Forces 15 137 14 [1,3,0,0,9,11,13,6,8,0,12,10,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step31728 : Forces 15 137 14 [1,3,0,0,9,11,0,6,8,13,12,10,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step23177 : Forces 15 137 13 [1,3,0,0,9,11,0,6,8,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step31724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31725⟩, step31726⟩, True.intro⟩, True.intro⟩, step31727⟩, True.intro⟩, True.intro⟩, step31728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12839 : Forces 15 137 12 [1,3,0,0,9,11,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step23172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23173⟩, step23174⟩, True.intro⟩, True.intro⟩, step23175⟩, True.intro⟩, True.intro⟩, step23176⟩, step23177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12840 : Forces 15 137 12 [1,3,0,0,9,0,11,6,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step12841 : Forces 15 137 12 [1,3,0,0,9,0,0,6,8,11,0,10,5,2] [] Required := by
  refine priced 10005 [(253,p 0x74e5a872d239682ea94629334618830c2),(50,p 0x74e5a872d235682aa92629134618830c2),(354,p 0x74e5a862d22d682a990628d2c518828c2),(1060,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step23178 : Forces 15 137 13 [1,3,0,0,9,0,0,6,8,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x3a62922d482a990628f34518828c2),(2,p 0x2e5a9229482688e628d24418820c2),(2,p 0x1529492278c62891c318818c2)] ?_
  decide +kernel

theorem step23179 : Forces 15 137 13 [1,3,12,0,9,0,0,6,8,0,11,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23180 : Forces 15 137 13 [1,3,0,12,9,0,0,6,8,0,11,10,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step23181 : Forces 15 137 13 [1,3,0,0,9,12,0,6,8,0,11,10,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step23182 : Forces 15 137 13 [1,3,0,0,9,0,12,6,8,0,11,10,5,2] [] Required := by
  refine collision 6 9 10 13 26 ?_
  decide +kernel

theorem step23183 : Forces 15 137 13 [1,3,0,0,9,0,0,6,8,12,11,10,5,2] [] Required := by
  refine collision 7 10 10 13 26 ?_
  decide +kernel

theorem step12842 : Forces 15 137 12 [1,3,0,0,9,0,0,6,8,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step23178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23179⟩, step23180⟩, True.intro⟩, step23181⟩, step23182⟩, True.intro⟩, True.intro⟩, step23183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5617 : Forces 15 137 11 [1,3,0,0,9,0,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step12836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12837⟩, step12838⟩, True.intro⟩, step12839⟩, step12840⟩, True.intro⟩, True.intro⟩, step12841⟩, step12842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2466 : Forces 15 137 10 [1,3,0,0,9,0,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5611⟩, step5612⟩, True.intro⟩, step5613⟩, step5614⟩, True.intro⟩, True.intro⟩, step5615⟩, step5616⟩, step5617⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
