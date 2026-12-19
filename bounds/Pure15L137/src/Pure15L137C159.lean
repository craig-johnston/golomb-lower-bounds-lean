import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5618 : Forces 15 137 11 [1,3,0,0,0,9,0,6,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a49cc44f34518828c2),(2,p 0x3aeae5a9229482641cc3cd24418820c2),(2,p 0x1d5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step5619 : Forces 15 137 11 [1,3,10,0,0,9,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step12843 : Forces 15 137 12 [1,3,0,10,0,9,0,6,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step12844 : Forces 15 137 12 [1,3,11,10,0,9,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step12845 : Forces 15 137 12 [1,3,0,10,11,9,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step12846 : Forces 15 137 12 [1,3,0,10,0,9,11,6,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step12847 : Forces 15 137 12 [1,3,0,10,0,9,0,6,8,11,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xeba72d439691cb41728e626414834618830c2),(1,p 0xeba72d4396918b41528e626414834618830c2),(2,p 0x3ad96b51320e61a314824418820c2),(1,p 0x3ac96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step12848 : Forces 15 137 12 [1,3,0,10,0,9,0,6,8,0,11,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step12849 : Forces 15 137 12 [1,3,0,10,0,9,0,6,8,0,0,11,5,2] [] Required := by
  refine priced 10004 [(455,p 0x75d394918a41528e626414834618830c2),(151,p 0x757294914a41324e61e314824418820c2),(530,p 0x757294914a41320e61a314824418820c2),(76,p 0x657294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step5620 : Forces 15 137 11 [1,3,0,10,0,9,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12844⟩, True.intro⟩, step12845⟩, True.intro⟩, step12846⟩, True.intro⟩, True.intro⟩, step12847⟩, step12848⟩, step12849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12850 : Forces 15 137 12 [1,3,0,0,10,9,0,6,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step12851 : Forces 15 137 12 [1,3,11,0,10,9,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step12852 : Forces 15 137 12 [1,3,0,11,10,9,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step12853 : Forces 15 137 12 [1,3,0,0,10,9,11,6,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step12854 : Forces 15 137 12 [1,3,0,0,10,9,0,6,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step23184 : Forces 15 137 13 [1,3,0,0,10,9,0,6,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31729 : Forces 15 137 14 [1,3,12,0,10,9,0,6,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31730 : Forces 15 137 14 [1,3,12,13,10,9,0,6,8,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31731 : Forces 15 137 14 [1,3,12,0,10,9,13,6,8,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step31732 : Forces 15 137 14 [1,3,12,0,10,9,0,6,8,13,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31733 : Forces 15 137 14 [1,3,12,0,10,9,0,6,8,0,11,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step23185 : Forces 15 137 13 [1,3,12,0,10,9,0,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step31729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31730⟩, True.intro⟩, True.intro⟩, step31731⟩, True.intro⟩, True.intro⟩, step31732⟩, True.intro⟩, step31733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23186 : Forces 15 137 13 [1,3,0,12,10,9,0,6,8,0,11,0,5,2] [] Required := by
  refine priced 9997 [(278,p 0x74e62ce9ca48c520a92730939441c834618830c2),(555,p 0x74e62ce98a48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step23187 : Forces 15 137 13 [1,3,0,0,10,9,12,6,8,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step23188 : Forces 15 137 13 [1,3,0,0,10,9,0,6,8,12,11,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step23189 : Forces 15 137 13 [1,3,0,0,10,9,0,6,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12855 : Forces 15 137 12 [1,3,0,0,10,9,0,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step23184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23185⟩, step23186⟩, True.intro⟩, True.intro⟩, step23187⟩, True.intro⟩, True.intro⟩, step23188⟩, True.intro⟩, step23189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23190 : Forces 15 137 13 [1,3,0,0,10,9,0,6,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23191 : Forces 15 137 13 [1,3,12,0,10,9,0,6,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23192 : Forces 15 137 13 [1,3,0,12,10,9,0,6,8,0,0,11,5,2] [] Required := by
  refine priced 10003 [(513,p 0x3ae9ca48c520a94730939441c834618830c2),(513,p 0x1d5ca52452904c839839ca24418820c2),(256,p 0x5ca52839ce1c318818c2)] ?_
  decide +kernel

theorem step23193 : Forces 15 137 13 [1,3,0,0,10,9,12,6,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step23194 : Forces 15 137 13 [1,3,0,0,10,9,0,6,8,12,0,11,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(333,p 0xb5ac88e73091c318818c2),(333,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step31734 : Forces 15 137 14 [1,3,0,0,10,9,0,6,8,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31735 : Forces 15 137 14 [1,3,13,0,10,9,0,6,8,0,12,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step31736 : Forces 15 137 14 [1,3,0,13,10,9,0,6,8,0,12,11,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step31737 : Forces 15 137 14 [1,3,0,0,10,9,13,6,8,0,12,11,5,2] [] Required := by
  refine collision 5 8 10 13 28 ?_
  decide +kernel

theorem step31738 : Forces 15 137 14 [1,3,0,0,10,9,0,6,8,13,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step23195 : Forces 15 137 13 [1,3,0,0,10,9,0,6,8,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step31734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31735⟩, step31736⟩, True.intro⟩, True.intro⟩, step31737⟩, True.intro⟩, True.intro⟩, step31738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12856 : Forces 15 137 12 [1,3,0,0,10,9,0,6,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step23190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23191⟩, step23192⟩, True.intro⟩, True.intro⟩, step23193⟩, True.intro⟩, True.intro⟩, step23194⟩, step23195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5621 : Forces 15 137 11 [1,3,0,0,10,9,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12851⟩, step12852⟩, True.intro⟩, True.intro⟩, step12853⟩, True.intro⟩, True.intro⟩, step12854⟩, step12855⟩, step12856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5622 : Forces 15 137 11 [1,3,0,0,0,9,10,6,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(952,p 0xebab96a48a520528e44f24418820c2),(477,p 0x75d5cb52452903cd24418820c2),(476,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step5623 : Forces 15 137 11 [1,3,0,0,0,9,0,6,8,10,0,0,5,2] [] Required := by
  refine priced 9998 [(364,p 0x1d74e5a872d235682e51cc4d134618830c2),(181,p 0x1d74e5a872d231682a51cc4cf34618830c2),(364,p 0x7592d6a2641cc34b24418820c2),(182,p 0x7572d6a2239cc34b24318818c2),(182,p 0x74b5ac41ce3491c318818c2)] ?_
  decide +kernel

theorem step12857 : Forces 15 137 12 [1,3,0,0,0,9,0,6,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step12858 : Forces 15 137 12 [1,3,11,0,0,9,0,6,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step12859 : Forces 15 137 12 [1,3,0,11,0,9,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23196 : Forces 15 137 13 [1,3,0,0,11,9,0,6,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31739 : Forces 15 137 14 [1,3,12,0,11,9,0,6,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31740 : Forces 15 137 14 [1,3,12,13,11,9,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31741 : Forces 15 137 14 [1,3,12,0,11,9,13,6,8,0,10,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xe9cc59b2d4916a40a51c68a41852082902),(526,p 0x1cc60a5282108)] ?_
  decide +kernel

theorem step31742 : Forces 15 137 14 [1,3,12,0,11,9,0,6,8,13,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31743 : Forces 15 137 14 [1,3,12,0,11,9,0,6,8,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step23197 : Forces 15 137 13 [1,3,12,0,11,9,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step31739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31740⟩, True.intro⟩, True.intro⟩, step31741⟩, True.intro⟩, True.intro⟩, step31742⟩, True.intro⟩, step31743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23198 : Forces 15 137 13 [1,3,0,12,11,9,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23199 : Forces 15 137 13 [1,3,0,0,11,9,12,6,8,0,10,0,5,2] [] Required := by
  refine priced 10000 [(789,p 0x1d398b3a5a922d4814a38f2c518828c2),(264,p 0xe9cc5972d4914a40d24418820c2),(263,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step23200 : Forces 15 137 13 [1,3,0,0,11,9,0,6,8,12,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step31744 : Forces 15 137 14 [1,3,0,0,11,9,0,6,8,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31745 : Forces 15 137 14 [1,3,13,0,11,9,0,6,8,0,10,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step31746 : Forces 15 137 14 [1,3,0,13,11,9,0,6,8,0,10,12,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step31747 : Forces 15 137 14 [1,3,0,0,11,9,13,6,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step31748 : Forces 15 137 14 [1,3,0,0,11,9,0,6,8,13,10,12,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step23201 : Forces 15 137 13 [1,3,0,0,11,9,0,6,8,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step31744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31745⟩, step31746⟩, True.intro⟩, True.intro⟩, step31747⟩, True.intro⟩, True.intro⟩, step31748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12860 : Forces 15 137 12 [1,3,0,0,11,9,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step23196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23197⟩, step23198⟩, True.intro⟩, True.intro⟩, step23199⟩, True.intro⟩, True.intro⟩, step23200⟩, True.intro⟩, step23201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12861 : Forces 15 137 12 [1,3,0,0,0,9,11,6,8,0,10,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step12862 : Forces 15 137 12 [1,3,0,0,0,9,0,6,8,11,10,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step12863 : Forces 15 137 12 [1,3,0,0,0,9,0,6,8,0,10,11,5,2] [] Required := by
  refine priced 4998 [(128,p 0x3a729239482e51cc4d134618830c2),(513,p 0x2e5a9229482641cc3cd24418820c2),(128,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step5624 : Forces 15 137 11 [1,3,0,0,0,9,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step12857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12858⟩, step12859⟩, step12860⟩, True.intro⟩, step12861⟩, True.intro⟩, True.intro⟩, step12862⟩, True.intro⟩, step12863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12864 : Forces 15 137 12 [1,3,0,0,0,9,0,6,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a49cc44f34518828c2),(2,p 0xeae5a9229482641cc3cd24418820c2),(2,p 0x5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step12865 : Forces 15 137 12 [1,3,11,0,0,9,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step23202 : Forces 15 137 13 [1,3,0,11,0,9,0,6,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step23203 : Forces 15 137 13 [1,3,12,11,0,9,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23204 : Forces 15 137 13 [1,3,0,11,12,9,0,6,8,0,0,10,5,2] [] Required := by
  refine priced 84 [(4,p 0x3ae9ca48c520a94730939441c834618830c2),(1,p 0x1d5ca52452904c939839ca24418820c2),(3,p 0xeae529229482641cc24418820c2),(2,p 0xdae529229482641cc24418820c2)] ?_
  decide +kernel

theorem step23205 : Forces 15 137 13 [1,3,0,11,0,9,12,6,8,0,0,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae529229481e314824418820c2),(1666,p 0x5ca528294a)] ?_
  decide +kernel

theorem step31749 : Forces 15 137 14 [1,3,0,11,0,9,0,6,8,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31750 : Forces 15 137 14 [1,3,13,11,0,9,0,6,8,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31751 : Forces 15 137 14 [1,3,0,11,13,9,0,6,8,12,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step31752 : Forces 15 137 14 [1,3,0,11,0,9,13,6,8,12,0,10,5,2] [] Required := by
  refine priced 10004 [(385,p 0x74e5a872d22d6826414834618830c2),(641,p 0x3a62d42d691e314824418820c2),(512,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step31753 : Forces 15 137 14 [1,3,0,11,0,9,0,6,8,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step23206 : Forces 15 137 13 [1,3,0,11,0,9,0,6,8,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step31749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31750⟩, True.intro⟩, step31751⟩, True.intro⟩, step31752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23207 : Forces 15 137 13 [1,3,0,11,0,9,0,6,8,0,12,10,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1d39491ca41728e626414834618830c2),(333,p 0x192d4914a41320e61e314824418820c2),(667,p 0x172d4914a41320e61e314824418820c2),(333,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step12866 : Forces 15 137 12 [1,3,0,11,0,9,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step23202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23203⟩, True.intro⟩, step23204⟩, True.intro⟩, step23205⟩, True.intro⟩, True.intro⟩, step23206⟩, step23207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23208 : Forces 15 137 13 [1,3,0,0,11,9,0,6,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23209 : Forces 15 137 13 [1,3,12,0,11,9,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step31754 : Forces 15 137 14 [1,3,0,12,11,9,0,6,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step31755 : Forces 15 137 14 [1,3,13,12,11,9,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31756 : Forces 15 137 14 [1,3,0,12,11,9,13,6,8,0,0,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step31757 : Forces 15 137 14 [1,3,0,12,11,9,0,6,8,13,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step31758 : Forces 15 137 14 [1,3,0,12,11,9,0,6,8,0,13,10,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step23210 : Forces 15 137 13 [1,3,0,12,11,9,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step31754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31756⟩, True.intro⟩, True.intro⟩, step31757⟩, step31758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23211 : Forces 15 137 13 [1,3,0,0,11,9,12,6,8,0,0,10,5,2] [] Required := by
  refine priced 9999 [(228,p 0x3ae9ca48e5205a8e294614a29334618830c2),(868,p 0x757294914a40d24418820c2),(137,p 0x757294914a40b1c318818c2),(548,p 0x655294914a40b1c318818c2)] ?_
  decide +kernel

theorem step23212 : Forces 15 137 13 [1,3,0,0,11,9,0,6,8,12,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step31759 : Forces 15 137 14 [1,3,0,0,11,9,0,6,8,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31760 : Forces 15 137 14 [1,3,13,0,11,9,0,6,8,0,12,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31761 : Forces 15 137 14 [1,3,0,13,11,9,0,6,8,0,12,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step31762 : Forces 15 137 14 [1,3,0,0,11,9,13,6,8,0,12,10,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step31763 : Forces 15 137 14 [1,3,0,0,11,9,0,6,8,13,12,10,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step23213 : Forces 15 137 13 [1,3,0,0,11,9,0,6,8,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step31759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31760⟩, step31761⟩, True.intro⟩, True.intro⟩, step31762⟩, True.intro⟩, True.intro⟩, step31763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12867 : Forces 15 137 12 [1,3,0,0,11,9,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step23208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23209⟩, step23210⟩, True.intro⟩, True.intro⟩, step23211⟩, True.intro⟩, True.intro⟩, step23212⟩, step23213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12868 : Forces 15 137 12 [1,3,0,0,0,9,11,6,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step12869 : Forces 15 137 12 [1,3,0,0,0,9,0,6,8,11,0,10,5,2] [] Required := by
  refine priced 10003 [(513,p 0x74e5a872d239682e51cc4d134618830c2),(256,p 0x2d6b2239cc34b1c318818c2),(513,p 0x2d6b2239cc3491c318818c2),(513,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step12870 : Forces 15 137 12 [1,3,0,0,0,9,0,6,8,0,11,10,5,2] [] Required := by
  refine priced 4998 [(128,p 0x3a729239482e51cc4d134618830c2),(513,p 0x2e5a9229482641cc3cd24418820c2),(128,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step5625 : Forces 15 137 11 [1,3,0,0,0,9,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step12864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12865⟩, step12866⟩, step12867⟩, True.intro⟩, step12868⟩, True.intro⟩, True.intro⟩, step12869⟩, step12870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2467 : Forces 15 137 10 [1,3,0,0,0,9,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5619⟩, step5620⟩, step5621⟩, True.intro⟩, step5622⟩, True.intro⟩, True.intro⟩, step5623⟩, step5624⟩, step5625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2468 : Forces 15 137 10 [1,3,0,0,0,0,9,6,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(464,p 0x3aeba62922d4814a3934cf2c518828c2),(28,p 0x3aeba62922d4814a39344f2c518828c2),(82,p 0x3aeb25a922d4814a39344f2c518828c2),(82,p 0x3aeb25a92294814a39344f2c518828c2),(82,p 0x3aeb25a92294814a39344d2c518828c2),(273,p 0x3aeae5a92294814a3933cb24418820c2),(191,p 0x1d757294914a4113cb24418820c2),(191,p 0xeaea94a48f2cb1c318818c2)] ?_
  decide +kernel

theorem step2469 : Forces 15 137 10 [1,3,0,0,0,0,0,6,8,9,0,0,5,2] [] Required := by
  refine priced 10004 [(345,p 0x3ae9cb50e5a472d05d555134618830c2),(115,p 0x3ae9cb50e5a46ad05554cf34618830c2),(115,p 0x3ae9cb50c5a45ad055344d2c518828c2),(488,p 0xeae5ad44cf34b24418820c2),(29,p 0x3a5ad644f34b1c318818c2),(115,p 0x3a5ad644f3491c318818c2),(29,p 0x3a5ad63cd3491c318818c2)] ?_
  decide +kernel

theorem step5626 : Forces 15 137 11 [1,3,0,0,0,0,0,6,8,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c5245a9055344f34518828c2),(2,p 0x3a73165cb52452904d13cd24418820c2),(2,p 0x398c2a529244f3491c318818c2)] ?_
  decide +kernel

theorem step5627 : Forces 15 137 11 [1,3,10,0,0,0,0,6,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step5628 : Forces 15 137 11 [1,3,0,10,0,0,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 9996 [(111,p 0x1d398b3a729239482eaa6414834618830c2),(111,p 0x1d398b3a729231482eaa6414834618830c2),(222,p 0x1d398b325a922d482a9a231482c518828c2),(445,p 0x1d398b2e5a9229482689e314824418820c2),(444,p 0x1d398b2e5a9229482689a314824418820c2)] ?_
  decide +kernel

theorem step12871 : Forces 15 137 12 [1,3,0,0,10,0,0,6,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step12872 : Forces 15 137 12 [1,3,11,0,10,0,0,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step12873 : Forces 15 137 12 [1,3,0,11,10,0,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step23214 : Forces 15 137 13 [1,3,0,0,10,11,0,6,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31764 : Forces 15 137 14 [1,3,12,0,10,11,0,6,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31765 : Forces 15 137 14 [1,3,12,13,10,11,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31766 : Forces 15 137 14 [1,3,12,0,10,11,13,6,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xe9cc59b2d4916a40a51c68a41852082902),(526,p 0x1cc60a5282108)] ?_
  decide +kernel

theorem step31767 : Forces 15 137 14 [1,3,12,0,10,11,0,6,8,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31768 : Forces 15 137 14 [1,3,12,0,10,11,0,6,8,0,9,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step23215 : Forces 15 137 13 [1,3,12,0,10,11,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31765⟩, True.intro⟩, True.intro⟩, step31766⟩, True.intro⟩, True.intro⟩, step31767⟩, True.intro⟩, step31768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23216 : Forces 15 137 13 [1,3,0,12,10,11,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23217 : Forces 15 137 13 [1,3,0,0,10,11,12,6,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3a731674e5245a902d4714a30f34618830c2),(322,p 0xe9cc5992d4914a40d24418820c2),(645,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step23218 : Forces 15 137 13 [1,3,0,0,10,11,0,6,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step23219 : Forces 15 137 13 [1,3,0,0,10,11,0,6,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step12874 : Forces 15 137 12 [1,3,0,0,10,11,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step23214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23215⟩, step23216⟩, True.intro⟩, True.intro⟩, step23217⟩, True.intro⟩, True.intro⟩, step23218⟩, True.intro⟩, step23219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12875 : Forces 15 137 12 [1,3,0,0,10,0,11,6,8,0,9,0,5,2] [] Required := by
  refine priced 10000 [(421,p 0xe9cc59d314916a40a51c992628f2c518828c2),(105,p 0xe9cc59d314916a40a51c992628d2c518828c2),(211,p 0xe9cc5992d4916a40a51c992628d2c518828c2),(105,p 0xe9cc5992d4916a40a51c990628d2c518828c2),(369,p 0x74e62cb94a48a52088e628b24418820c2),(52,p 0x74e62cb94a48a52088e628b24318818c2)] ?_
  decide +kernel

theorem step12876 : Forces 15 137 12 [1,3,0,0,10,0,0,6,8,11,9,0,5,2] [] Required := by
  refine priced 10000 [(197,p 0xe9cc58e628731239882eb94629134618830c2),(42,p 0xe9cc58e628731239882ea92628f34518828c2),(15,p 0xe9cc58e628731239882e990628f34518828c2),(42,p 0x74e62c731431892e990628f34518828c2),(479,p 0x74e62c731431892a990628f34518828c2),(98,p 0x74e62c731431892a990628d2c518828c2)] ?_
  decide +kernel

theorem step12877 : Forces 15 137 12 [1,3,0,0,10,0,0,6,8,0,9,11,5,2] [] Required := by
  refine priced 10001 [(116,p 0x3a729239482ea92629134618830c2),(233,p 0x3a62922d4826990628d2c518828c2),(930,p 0x2e5a9229482688e628d24418820c2),(233,p 0x2e529229482678c628b24318818c2)] ?_
  decide +kernel

theorem step5629 : Forces 15 137 11 [1,3,0,0,10,0,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12872⟩, step12873⟩, True.intro⟩, step12874⟩, step12875⟩, True.intro⟩, True.intro⟩, step12876⟩, True.intro⟩, step12877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12878 : Forces 15 137 12 [1,3,0,0,0,10,0,6,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step12879 : Forces 15 137 12 [1,3,11,0,0,10,0,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step12880 : Forces 15 137 12 [1,3,0,11,0,10,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23220 : Forces 15 137 13 [1,3,0,0,11,10,0,6,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31769 : Forces 15 137 14 [1,3,12,0,11,10,0,6,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31770 : Forces 15 137 14 [1,3,12,13,11,10,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31771 : Forces 15 137 14 [1,3,12,0,11,10,13,6,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xe9cc59b2d4916a40a51c68a41852082902),(526,p 0x1cc60a5282108)] ?_
  decide +kernel

theorem step31772 : Forces 15 137 14 [1,3,12,0,11,10,0,6,8,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31773 : Forces 15 137 14 [1,3,12,0,11,10,0,6,8,0,9,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step23221 : Forces 15 137 13 [1,3,12,0,11,10,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31770⟩, True.intro⟩, True.intro⟩, step31771⟩, True.intro⟩, True.intro⟩, step31772⟩, True.intro⟩, step31773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23222 : Forces 15 137 13 [1,3,0,12,11,10,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23223 : Forces 15 137 13 [1,3,0,0,11,10,12,6,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3a731674e5245a902d4714a30f34618830c2),(322,p 0xe9cc5992d4914a40d24418820c2),(645,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step23224 : Forces 15 137 13 [1,3,0,0,11,10,0,6,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step23225 : Forces 15 137 13 [1,3,0,0,11,10,0,6,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step12881 : Forces 15 137 12 [1,3,0,0,11,10,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step23220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23221⟩, step23222⟩, True.intro⟩, True.intro⟩, step23223⟩, True.intro⟩, True.intro⟩, step23224⟩, True.intro⟩, step23225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12882 : Forces 15 137 12 [1,3,0,0,0,10,11,6,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step12883 : Forces 15 137 12 [1,3,0,0,0,10,0,6,8,11,9,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step12884 : Forces 15 137 12 [1,3,0,0,0,10,0,6,8,0,9,11,5,2] [] Required := by
  refine priced 4998 [(128,p 0x3a729239482e51cc4d134618830c2),(513,p 0x2e5a9229482641cc3cd24418820c2),(128,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step5630 : Forces 15 137 11 [1,3,0,0,0,10,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12879⟩, step12880⟩, step12881⟩, True.intro⟩, step12882⟩, True.intro⟩, True.intro⟩, step12883⟩, True.intro⟩, step12884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5631 : Forces 15 137 11 [1,3,0,0,0,0,10,6,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b3a62922d4816a3934cf2c518828c2),(175,p 0x1d398b325a922d4814a39344d2c518828c2),(527,p 0xe9cc5972d4914a4113cd24418820c2),(351,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step5632 : Forces 15 137 11 [1,3,0,0,0,0,0,6,8,10,9,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0xe9cc58e62873125d54cf34618830c2),(91,p 0xe9cc58e62863125d34cf34618830c2),(91,p 0xe9cc58e628631255344f34518828c2),(363,p 0x74e62c73144d344d2c518828c2),(91,p 0x3a73164d13cd24418820c2),(273,p 0x3a73164d13cb24418820c2),(91,p 0x3a73164d13cb24318818c2),(91,p 0x318c)] ?_
  decide +kernel

theorem step5633 : Forces 15 137 11 [1,3,0,0,0,0,0,6,8,0,9,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x64b52452904d13cd24418820c2)] ?_
  decide +kernel

theorem step2470 : Forces 15 137 10 [1,3,0,0,0,0,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step5626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5627⟩, step5628⟩, step5629⟩, step5630⟩, step5631⟩, True.intro⟩, True.intro⟩, step5632⟩, True.intro⟩, step5633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2471 : Forces 15 137 10 [1,3,0,0,0,0,0,6,8,0,0,9,5,2] [] Required := by
  refine collision 7 9 11 13 14 ?_
  decide +kernel

theorem step2472 : Forces 15 137 10 [1,3,0,0,0,0,0,6,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a325a5055344f34518828c2),(2,p 0x75d2d6a2e52504d13cd24418820c2),(2,p 0x1d2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step2473 : Forces 15 137 10 [1,3,9,0,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(811,p 0x3ae9cb5172d282a9a268c41852082902),(270,p 0x3ac96b51529282289a58841842082102),(541,p 0x3ab96b51525282279a2108)] ?_
  decide +kernel

end Pure15L137
