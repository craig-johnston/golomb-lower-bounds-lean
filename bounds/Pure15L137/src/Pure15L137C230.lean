import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6434 : Forces 15 137 11 [1,3,0,0,8,0,0,9,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a990628f34518828c2),(2,p 0x3a73165d729282688e628d24418820c2),(2,p 0x731855525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6435 : Forces 15 137 11 [1,3,10,0,8,0,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 73 [(3,p 0x1d398b3ab9694154c831468a41852082902),(5,p 0x1d398b36b9694134c831468a41852082902),(1,p 0x1d398b2ea9294113c63142108),(3,p 0x25291e318c)] ?_
  decide +kernel

theorem step6436 : Forces 15 137 11 [1,3,0,10,8,0,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3ac9694154c8314398834518828c2),(1,p 0x1d398b2eb949413447314318824418820c2)] ?_
  decide +kernel

theorem step15034 : Forces 15 137 12 [1,3,0,0,8,10,0,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step15035 : Forces 15 137 12 [1,3,11,0,8,10,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc59d5cb4a0992730839468a41852082902),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step15036 : Forces 15 137 12 [1,3,0,11,8,10,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d64b4a0a92730839439c834518828c2),(1,p 0x74e62cbae52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step26724 : Forces 15 137 13 [1,3,0,0,8,10,11,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e62ceb25a50292712930f34518828c2),(2,p 0x3a73165d7292812938d24418820c2),(2,p 0x398c2aa9294091c318818c2)] ?_
  decide +kernel

theorem step34082 : Forces 15 137 14 [1,3,12,0,8,10,11,9,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34083 : Forces 15 137 14 [1,3,12,13,8,10,11,9,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step38045 : Forces 15 137 15 [1,3,12,0,8,10,11,9,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38046 : Forces 15 137 15 [1,3,12,14,8,10,11,9,13,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step38047 : Forces 15 137 15 [1,3,12,0,8,10,11,9,13,14,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step38048 : Forces 15 137 15 [1,3,12,0,8,10,11,9,13,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step34084 : Forces 15 137 14 [1,3,12,0,8,10,11,9,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38047⟩, True.intro⟩, step38048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34085 : Forces 15 137 14 [1,3,12,0,8,10,11,9,0,13,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d2814938949868a41852082902)] ?_
  decide +kernel

theorem step34086 : Forces 15 137 14 [1,3,12,0,8,10,11,9,0,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step26725 : Forces 15 137 13 [1,3,12,0,8,10,11,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34084⟩, step34085⟩, True.intro⟩, step34086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26726 : Forces 15 137 13 [1,3,0,12,8,10,11,9,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step26727 : Forces 15 137 13 [1,3,0,0,8,10,11,9,12,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step26728 : Forces 15 137 13 [1,3,0,0,8,10,11,9,0,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26729 : Forces 15 137 13 [1,3,0,0,8,10,11,9,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step15037 : Forces 15 137 12 [1,3,0,0,8,10,11,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26725⟩, step26726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26727⟩, step26728⟩, True.intro⟩, step26729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26730 : Forces 15 137 13 [1,3,0,0,8,10,0,9,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34087 : Forces 15 137 14 [1,3,12,0,8,10,0,9,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34088 : Forces 15 137 14 [1,3,12,13,8,10,0,9,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step38049 : Forces 15 137 15 [1,3,12,0,8,10,13,9,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38050 : Forces 15 137 15 [1,3,12,14,8,10,13,9,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step38051 : Forces 15 137 15 [1,3,12,0,8,10,13,9,11,14,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step38052 : Forces 15 137 15 [1,3,12,0,8,10,13,9,11,0,6,14,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step34089 : Forces 15 137 14 [1,3,12,0,8,10,13,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38051⟩, True.intro⟩, step38052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34090 : Forces 15 137 14 [1,3,12,0,8,10,0,9,11,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34091 : Forces 15 137 14 [1,3,12,0,8,10,0,9,11,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step26731 : Forces 15 137 13 [1,3,12,0,8,10,0,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34088⟩, True.intro⟩, True.intro⟩, step34089⟩, True.intro⟩, True.intro⟩, step34090⟩, True.intro⟩, step34091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26732 : Forces 15 137 13 [1,3,0,12,8,10,0,9,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step34092 : Forces 15 137 14 [1,3,0,0,8,10,12,9,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38053 : Forces 15 137 15 [1,3,13,0,8,10,12,9,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38054 : Forces 15 137 15 [1,3,13,14,8,10,12,9,11,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step38055 : Forces 15 137 15 [1,3,13,0,8,10,12,9,11,14,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step38056 : Forces 15 137 15 [1,3,13,0,8,10,12,9,11,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34093 : Forces 15 137 14 [1,3,13,0,8,10,12,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38055⟩, True.intro⟩, step38056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34094 : Forces 15 137 14 [1,3,0,13,8,10,12,9,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step34095 : Forces 15 137 14 [1,3,0,0,8,10,12,9,11,13,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step34096 : Forces 15 137 14 [1,3,0,0,8,10,12,9,11,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step26733 : Forces 15 137 13 [1,3,0,0,8,10,12,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34093⟩, step34094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34095⟩, True.intro⟩, step34096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26734 : Forces 15 137 13 [1,3,0,0,8,10,0,9,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26735 : Forces 15 137 13 [1,3,0,0,8,10,0,9,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step15038 : Forces 15 137 12 [1,3,0,0,8,10,0,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26731⟩, step26732⟩, True.intro⟩, True.intro⟩, step26733⟩, True.intro⟩, True.intro⟩, step26734⟩, True.intro⟩, step26735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15039 : Forces 15 137 12 [1,3,0,0,8,10,0,9,0,11,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628c96941524e610728f34518828c2),(1,p 0xe9cc58e628c96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step15040 : Forces 15 137 12 [1,3,0,0,8,10,0,9,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step6437 : Forces 15 137 11 [1,3,0,0,8,10,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15035⟩, step15036⟩, True.intro⟩, True.intro⟩, step15037⟩, True.intro⟩, step15038⟩, step15039⟩, True.intro⟩, step15040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15041 : Forces 15 137 12 [1,3,0,0,8,0,10,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c990628f34518828c2),(2,p 0x1d398b2eb94940949c88e628d24418820c2),(2,p 0x1cc6155494a078c62891c318818c2)] ?_
  decide +kernel

theorem step15042 : Forces 15 137 12 [1,3,11,0,8,0,10,9,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc59d5cb4a04a4e4c831468a41852082902),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step15043 : Forces 15 137 12 [1,3,0,11,8,0,10,9,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step15044 : Forces 15 137 12 [1,3,0,0,8,11,10,9,0,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step26736 : Forces 15 137 13 [1,3,0,0,8,0,10,9,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step26737 : Forces 15 137 13 [1,3,12,0,8,0,10,9,11,0,6,0,5,2] [] Required := by
  refine priced 10002 [(526,p 0x74e62ce96a48b520528e4c831468a41852082902),(527,p 0x3a73166cb5245a904c831468a41852082902),(175,p 0x74e62cb94a4911cc5162106)] ?_
  decide +kernel

theorem step26738 : Forces 15 137 13 [1,3,0,12,8,0,10,9,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step26739 : Forces 15 137 13 [1,3,0,0,8,12,10,9,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step26740 : Forces 15 137 13 [1,3,0,0,8,0,10,9,11,12,6,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step26741 : Forces 15 137 13 [1,3,0,0,8,0,10,9,11,0,6,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step15045 : Forces 15 137 12 [1,3,0,0,8,0,10,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26737⟩, step26738⟩, True.intro⟩, step26739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26740⟩, True.intro⟩, step26741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15046 : Forces 15 137 12 [1,3,0,0,8,0,10,9,0,11,6,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0xe9cc58e628c96940a49c990628f34518828c2),(172,p 0xe9cc58e628b96940a49c990628d2c418820c2)] ?_
  decide +kernel

theorem step15047 : Forces 15 137 12 [1,3,0,0,8,0,10,9,0,0,6,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ac96940949c990628f2c518828c2),(834,p 0x174c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step6438 : Forces 15 137 11 [1,3,0,0,8,0,10,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15042⟩, step15043⟩, True.intro⟩, step15044⟩, True.intro⟩, True.intro⟩, step15045⟩, step15046⟩, True.intro⟩, step15047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15048 : Forces 15 137 12 [1,3,0,0,8,0,0,9,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step15049 : Forces 15 137 12 [1,3,11,0,8,0,0,9,10,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc59d2d4916a4134c831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step15050 : Forces 15 137 12 [1,3,0,11,8,0,0,9,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step15051 : Forces 15 137 12 [1,3,0,0,8,11,0,9,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step26742 : Forces 15 137 13 [1,3,0,0,8,0,11,9,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step34097 : Forces 15 137 14 [1,3,12,0,8,0,11,9,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34098 : Forces 15 137 14 [1,3,12,13,8,0,11,9,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step38057 : Forces 15 137 15 [1,3,12,0,8,13,11,9,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38058 : Forces 15 137 15 [1,3,12,14,8,13,11,9,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step38059 : Forces 15 137 15 [1,3,12,0,8,13,11,9,10,14,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step38060 : Forces 15 137 15 [1,3,12,0,8,13,11,9,10,0,6,14,5,2] [] Required := by
  refine collision 4 6 11 14 21 ?_
  decide +kernel

theorem step34099 : Forces 15 137 14 [1,3,12,0,8,13,11,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38059⟩, True.intro⟩, step38060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34100 : Forces 15 137 14 [1,3,12,0,8,0,11,9,10,13,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step34101 : Forces 15 137 14 [1,3,12,0,8,0,11,9,10,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step26743 : Forces 15 137 13 [1,3,12,0,8,0,11,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34098⟩, True.intro⟩, step34099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34100⟩, True.intro⟩, step34101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26744 : Forces 15 137 13 [1,3,0,12,8,0,11,9,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step26745 : Forces 15 137 13 [1,3,0,0,8,12,11,9,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step26746 : Forces 15 137 13 [1,3,0,0,8,0,11,9,10,12,6,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step26747 : Forces 15 137 13 [1,3,0,0,8,0,11,9,10,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step15052 : Forces 15 137 12 [1,3,0,0,8,0,11,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26743⟩, step26744⟩, True.intro⟩, step26745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26746⟩, True.intro⟩, step26747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15053 : Forces 15 137 12 [1,3,0,0,8,0,0,9,10,11,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62c731439892ea92628f34618830c2),(91,p 0x74e62c731431892e992628f34618830c2),(91,p 0x74e62c731431892a990628f34518828c2),(363,p 0x3a7316398a26990628d2c518828c2),(91,p 0x1d398b2688e628d24418820c2),(273,p 0x1d398b2688e628b24418820c2),(91,p 0x1d398b2688e628b24318818c2),(91,p 0x318c)] ?_
  decide +kernel

theorem step15054 : Forces 15 137 12 [1,3,0,0,8,0,0,9,10,0,6,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3a62922d4826990628f2c518828c2),(834,p 0x2d4a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step6439 : Forces 15 137 11 [1,3,0,0,8,0,0,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15049⟩, step15050⟩, True.intro⟩, step15051⟩, step15052⟩, True.intro⟩, True.intro⟩, step15053⟩, True.intro⟩, step15054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6440 : Forces 15 137 11 [1,3,0,0,8,0,0,9,0,10,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1d398b1cc5192d282a990628f34518828c2),(1,p 0x1d398b1cc5192d282a990628d2c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step6441 : Forces 15 137 11 [1,3,0,0,8,0,0,9,0,0,6,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7592d2826990628f2c518828c2),(834,p 0x5d325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step2639 : Forces 15 137 10 [1,3,0,0,8,0,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6435⟩, step6436⟩, True.intro⟩, step6437⟩, step6438⟩, True.intro⟩, step6439⟩, step6440⟩, True.intro⟩, step6441⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
