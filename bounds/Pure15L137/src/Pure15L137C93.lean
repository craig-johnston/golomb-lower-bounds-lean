import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4810 : Forces 15 137 11 [1,3,0,0,6,0,0,9,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a990628f34518828c2),(2,p 0x3a73165d729282688e628d24418820c2),(2,p 0x731855525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4811 : Forces 15 137 11 [1,3,10,0,6,0,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b3ab9694134c831468a41852082902),(1,p 0x25291e318c)] ?_
  decide +kernel

theorem step4812 : Forces 15 137 11 [1,3,0,10,6,0,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 3334 [(285,p 0x1d398b3ac9694154c8314398834518828c2),(11,p 0x1d398b2ea92941344831439882c518828c2),(44,p 0x1d398b2ea92941344831439882c418820c2),(11,p 0x1d398b2ea9294133c631431882c418820c2)] ?_
  decide +kernel

theorem step10694 : Forces 15 137 12 [1,3,0,0,6,10,0,9,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10695 : Forces 15 137 12 [1,3,11,0,6,10,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 9997 [(612,p 0xe9cc59d64b4a0a92730939478c41862083102),(204,p 0xe9cc59b5ca4a0992730839468a41852082902),(204,p 0x1d318b2e992940739c2108),(1429,p 0x63185494a439ce)] ?_
  decide +kernel

theorem step10696 : Forces 15 137 12 [1,3,0,11,6,10,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc59d64b4a0a92730939441c834618830c2),(454,p 0xe9cc59d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10697 : Forces 15 137 12 [1,3,0,0,6,10,11,9,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0xe9cc59d64b4a0524e252612928f34518828c2),(563,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(141,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(423,p 0x1d358b2ea92940b1c318818c2),(140,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step20128 : Forces 15 137 13 [1,3,0,0,6,10,0,9,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step20129 : Forces 15 137 13 [1,3,12,0,6,10,0,9,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step20130 : Forces 15 137 13 [1,3,0,12,6,10,0,9,11,0,8,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step30125 : Forces 15 137 14 [1,3,0,0,6,10,12,9,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step30126 : Forces 15 137 14 [1,3,13,0,6,10,12,9,11,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step30127 : Forces 15 137 14 [1,3,0,13,6,10,12,9,11,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e34518828c2),(2,p 0x3a73165cb524529024418820c2),(2,p 0x398c2a52921c318818c2)] ?_
  decide +kernel

theorem step30128 : Forces 15 137 14 [1,3,0,0,6,10,12,9,11,13,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30129 : Forces 15 137 14 [1,3,0,0,6,10,12,9,11,0,8,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step20131 : Forces 15 137 13 [1,3,0,0,6,10,12,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30126⟩, step30127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30128⟩, True.intro⟩, step30129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20132 : Forces 15 137 13 [1,3,0,0,6,10,0,9,11,12,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20133 : Forces 15 137 13 [1,3,0,0,6,10,0,9,11,0,8,12,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step10698 : Forces 15 137 12 [1,3,0,0,6,10,0,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20129⟩, step20130⟩, True.intro⟩, True.intro⟩, step20131⟩, True.intro⟩, True.intro⟩, step20132⟩, True.intro⟩, step20133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10699 : Forces 15 137 12 [1,3,0,0,6,10,0,9,0,11,8,0,5,2] [] Required := by
  refine priced 10001 [(265,p 0xe9cc58e628e96941728e612728f34618830c2),(720,p 0xe9cc58e628b96941324e610728d2c518828c2),(76,p 0x74c62ca9294111ce60e72891c318818c2),(37,p 0x18c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step10700 : Forces 15 137 12 [1,3,0,0,6,10,0,9,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step4813 : Forces 15 137 11 [1,3,0,0,6,10,0,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10695⟩, step10696⟩, True.intro⟩, True.intro⟩, step10697⟩, True.intro⟩, step10698⟩, step10699⟩, True.intro⟩, step10700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10701 : Forces 15 137 12 [1,3,0,0,6,0,10,9,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c990628f34518828c2),(2,p 0x1d398b2eb94940949c88e628d24418820c2),(2,p 0x1cc6155494a078c62891c318818c2)] ?_
  decide +kernel

theorem step20134 : Forces 15 137 13 [1,3,11,0,6,0,10,9,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e4c831478c41852082902),(2,p 0xe9cc5975ca4a04a4e44731468841842082102),(2,p 0xe630aaa4a503c63142108)] ?_
  decide +kernel

theorem step20135 : Forces 15 137 13 [1,3,11,12,6,0,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c99062873103186),(2,p 0xe9cc5975ca4a04a4e4473143188),(2,p 0x731855525281e318a)] ?_
  decide +kernel

theorem step30130 : Forces 15 137 14 [1,3,11,0,6,12,10,9,0,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step30131 : Forces 15 137 14 [1,3,11,13,6,12,10,9,0,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step30132 : Forces 15 137 14 [1,3,11,0,6,12,10,9,13,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step30133 : Forces 15 137 14 [1,3,11,0,6,12,10,9,0,13,8,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b1cc5172d2814938949878a41852082902),(351,p 0x1d398b1cc5172d2814938949868a41852082902),(351,p 0x1d398b1cc517292814938949868a41852082902),(175,p 0x1cc6094a42108),(702,p 0x4a52)] ?_
  decide +kernel

theorem step30134 : Forces 15 137 14 [1,3,11,0,6,12,10,9,0,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step20136 : Forces 15 137 13 [1,3,11,0,6,12,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30132⟩, step30133⟩, True.intro⟩, step30134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30135 : Forces 15 137 14 [1,3,11,0,6,0,10,9,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30136 : Forces 15 137 14 [1,3,11,13,6,0,10,9,12,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step30137 : Forces 15 137 14 [1,3,11,0,6,13,10,9,12,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step30138 : Forces 15 137 14 [1,3,11,0,6,0,10,9,12,13,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step30139 : Forces 15 137 14 [1,3,11,0,6,0,10,9,12,0,8,13,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step20137 : Forces 15 137 13 [1,3,11,0,6,0,10,9,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30136⟩, True.intro⟩, step30137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30138⟩, True.intro⟩, step30139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20138 : Forces 15 137 13 [1,3,11,0,6,0,10,9,0,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step20139 : Forces 15 137 13 [1,3,11,0,6,0,10,9,0,0,8,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10702 : Forces 15 137 12 [1,3,11,0,6,0,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20135⟩, True.intro⟩, step20136⟩, True.intro⟩, True.intro⟩, step20137⟩, step20138⟩, True.intro⟩, step20139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10703 : Forces 15 137 12 [1,3,0,11,6,0,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d64b4a0524e4c8314398834518828c2),(257,p 0xe9cc5995ca4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10704 : Forces 15 137 12 [1,3,0,0,6,11,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0xe9cc59d64b4a0524e252612928f34518828c2),(563,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(141,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(423,p 0x1d358b2ea92940b1c318818c2),(140,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step20140 : Forces 15 137 13 [1,3,0,0,6,0,10,9,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step30140 : Forces 15 137 14 [1,3,12,0,6,0,10,9,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30141 : Forces 15 137 14 [1,3,12,13,6,0,10,9,11,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step30142 : Forces 15 137 14 [1,3,12,0,6,13,10,9,11,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step30143 : Forces 15 137 14 [1,3,12,0,6,0,10,9,11,13,8,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0xe9cc58e628731254931478e41862083102),(667,p 0xe9cc58e62863124c831478a41852082902),(222,p 0x73183c63142108)] ?_
  decide +kernel

theorem step30144 : Forces 15 137 14 [1,3,12,0,6,0,10,9,11,0,8,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step20141 : Forces 15 137 13 [1,3,12,0,6,0,10,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30141⟩, True.intro⟩, step30142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30143⟩, True.intro⟩, step30144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20142 : Forces 15 137 13 [1,3,0,12,6,0,10,9,11,0,8,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step20143 : Forces 15 137 13 [1,3,0,0,6,12,10,9,11,0,8,0,5,2] [] Required := by
  refine priced 10003 [(807,p 0x1d398b3a62922d4814a38f34518828c2),(63,p 0xe9cc5992d4914a40f2c518828c2),(248,p 0x74e62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step20144 : Forces 15 137 13 [1,3,0,0,6,0,10,9,11,12,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20145 : Forces 15 137 13 [1,3,0,0,6,0,10,9,11,0,8,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10705 : Forces 15 137 12 [1,3,0,0,6,0,10,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20141⟩, step20142⟩, True.intro⟩, step20143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20144⟩, True.intro⟩, step20145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10706 : Forces 15 137 12 [1,3,0,0,6,0,10,9,0,11,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step10707 : Forces 15 137 12 [1,3,0,0,6,0,10,9,0,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step4814 : Forces 15 137 11 [1,3,0,0,6,0,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10702⟩, step10703⟩, True.intro⟩, step10704⟩, True.intro⟩, True.intro⟩, step10705⟩, step10706⟩, True.intro⟩, step10707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10708 : Forces 15 137 12 [1,3,0,0,6,0,0,9,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step20146 : Forces 15 137 13 [1,3,11,0,6,0,0,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step20147 : Forces 15 137 13 [1,3,11,12,6,0,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step30145 : Forces 15 137 14 [1,3,11,0,6,12,0,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step30146 : Forces 15 137 14 [1,3,11,13,6,12,0,9,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step40690 : Forces 15 137 17 [1,3,11,0,6,12,13,9,10,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40691 : Forces 15 137 17 [1,3,11,16,6,12,13,9,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step40692 : Forces 15 137 17 [1,3,11,0,6,12,13,9,10,16,8,0,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step40693 : Forces 15 137 17 [1,3,11,0,6,12,13,9,10,0,8,16,5,2] [] Required := by
  refine collision 4 7 10 14 31 ?_
  decide +kernel

theorem step38849 : Forces 15 137 16 [1,3,11,0,6,12,13,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step40690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40692⟩, True.intro⟩, step40693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36034 : Forces 15 137 15 [1,3,11,0,6,12,13,9,10,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38849
  decide +kernel

theorem step30147 : Forces 15 137 14 [1,3,11,0,6,12,13,9,10,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36034
  decide +kernel

theorem step30148 : Forces 15 137 14 [1,3,11,0,6,12,0,9,10,13,8,0,5,2] [] Required := by
  refine priced 23 [(1,p 0x3a7316398a1cc48c620b94730939488c41862083102),(1,p 0x1d398b1cc50c624a92730839468a41852082902)] ?_
  decide +kernel

theorem step30149 : Forces 15 137 14 [1,3,11,0,6,12,0,9,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step20148 : Forces 15 137 13 [1,3,11,0,6,12,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30146⟩, True.intro⟩, True.intro⟩, step30147⟩, True.intro⟩, True.intro⟩, step30148⟩, True.intro⟩, step30149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30150 : Forces 15 137 14 [1,3,11,0,6,0,12,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30151 : Forces 15 137 14 [1,3,11,13,6,0,12,9,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step30152 : Forces 15 137 14 [1,3,11,0,6,13,12,9,10,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step30153 : Forces 15 137 14 [1,3,11,0,6,0,12,9,10,13,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30154 : Forces 15 137 14 [1,3,11,0,6,0,12,9,10,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step20149 : Forces 15 137 13 [1,3,11,0,6,0,12,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30151⟩, True.intro⟩, step30152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30153⟩, True.intro⟩, step30154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20150 : Forces 15 137 13 [1,3,11,0,6,0,0,9,10,12,8,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x74e62c7314398918c41754931478c41862083102),(1,p 0x3a7316398a18c4954c931478c41852082902),(1,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step20151 : Forces 15 137 13 [1,3,11,0,6,0,0,9,10,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10709 : Forces 15 137 12 [1,3,11,0,6,0,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20147⟩, True.intro⟩, step20148⟩, step20149⟩, True.intro⟩, True.intro⟩, step20150⟩, True.intro⟩, step20151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10710 : Forces 15 137 12 [1,3,0,11,6,0,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d314916a4154c8314398834518828c2),(257,p 0xe9cc5992d4914a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step20152 : Forces 15 137 13 [1,3,0,0,6,11,0,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step30155 : Forces 15 137 14 [1,3,12,0,6,11,0,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step30156 : Forces 15 137 14 [1,3,12,13,6,11,0,9,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step36035 : Forces 15 137 15 [1,3,12,0,6,11,13,9,10,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36036 : Forces 15 137 15 [1,3,12,14,6,11,13,9,10,0,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step36037 : Forces 15 137 15 [1,3,12,0,6,11,13,9,10,14,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step36038 : Forces 15 137 15 [1,3,12,0,6,11,13,9,10,0,8,14,5,2] [] Required := by
  refine collision 7 9 11 13 19 ?_
  decide +kernel

theorem step30157 : Forces 15 137 14 [1,3,12,0,6,11,13,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step36035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36037⟩, True.intro⟩, step36038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30158 : Forces 15 137 14 [1,3,12,0,6,11,0,9,10,13,8,0,5,2] [] Required := by
  refine priced 23 [(1,p 0x3a7316398a1cc48c620b94730939488c41862083102),(1,p 0x1d398b1cc50c624a92730839468a41852082902)] ?_
  decide +kernel

theorem step30159 : Forces 15 137 14 [1,3,12,0,6,11,0,9,10,0,8,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step20153 : Forces 15 137 13 [1,3,12,0,6,11,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30156⟩, True.intro⟩, True.intro⟩, step30157⟩, True.intro⟩, True.intro⟩, step30158⟩, True.intro⟩, step30159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20154 : Forces 15 137 13 [1,3,0,12,6,11,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step30160 : Forces 15 137 14 [1,3,0,0,6,11,12,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step30161 : Forces 15 137 14 [1,3,13,0,6,11,12,9,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step30162 : Forces 15 137 14 [1,3,0,13,6,11,12,9,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step30163 : Forces 15 137 14 [1,3,0,0,6,11,12,9,10,13,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30164 : Forces 15 137 14 [1,3,0,0,6,11,12,9,10,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step20155 : Forces 15 137 13 [1,3,0,0,6,11,12,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30161⟩, step30162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30163⟩, True.intro⟩, step30164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20156 : Forces 15 137 13 [1,3,0,0,6,11,0,9,10,12,8,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20157 : Forces 15 137 13 [1,3,0,0,6,11,0,9,10,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10711 : Forces 15 137 12 [1,3,0,0,6,11,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20153⟩, step20154⟩, True.intro⟩, True.intro⟩, step20155⟩, True.intro⟩, True.intro⟩, step20156⟩, True.intro⟩, step20157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20158 : Forces 15 137 13 [1,3,0,0,6,0,11,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step30165 : Forces 15 137 14 [1,3,12,0,6,0,11,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30166 : Forces 15 137 14 [1,3,12,13,6,0,11,9,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step30167 : Forces 15 137 14 [1,3,12,0,6,13,11,9,10,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step30168 : Forces 15 137 14 [1,3,12,0,6,0,11,9,10,13,8,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0xe9cc58e628731254931478e41862083102),(667,p 0xe9cc58e62863124c831478a41852082902),(222,p 0x73183c63142108)] ?_
  decide +kernel

theorem step30169 : Forces 15 137 14 [1,3,12,0,6,0,11,9,10,0,8,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step20159 : Forces 15 137 13 [1,3,12,0,6,0,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30166⟩, True.intro⟩, step30167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30168⟩, True.intro⟩, step30169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20160 : Forces 15 137 13 [1,3,0,12,6,0,11,9,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step30170 : Forces 15 137 14 [1,3,0,0,6,12,11,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step36039 : Forces 15 137 15 [1,3,13,0,6,12,11,9,10,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36040 : Forces 15 137 15 [1,3,13,14,6,12,11,9,10,0,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step36041 : Forces 15 137 15 [1,3,13,0,6,12,11,9,10,14,8,0,5,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step36042 : Forces 15 137 15 [1,3,13,0,6,12,11,9,10,0,8,14,5,2] [] Required := by
  refine collision 7 9 11 13 19 ?_
  decide +kernel

theorem step30171 : Forces 15 137 14 [1,3,13,0,6,12,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step36039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36041⟩, True.intro⟩, step36042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30172 : Forces 15 137 14 [1,3,0,13,6,12,11,9,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step30173 : Forces 15 137 14 [1,3,0,0,6,12,11,9,10,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step30174 : Forces 15 137 14 [1,3,0,0,6,12,11,9,10,0,8,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step20161 : Forces 15 137 13 [1,3,0,0,6,12,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30171⟩, step30172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30173⟩, True.intro⟩, step30174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20162 : Forces 15 137 13 [1,3,0,0,6,0,11,9,10,12,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step20163 : Forces 15 137 13 [1,3,0,0,6,0,11,9,10,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10712 : Forces 15 137 12 [1,3,0,0,6,0,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20159⟩, step20160⟩, True.intro⟩, step20161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20162⟩, True.intro⟩, step20163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10713 : Forces 15 137 12 [1,3,0,0,6,0,0,9,10,11,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step10714 : Forces 15 137 12 [1,3,0,0,6,0,0,9,10,0,8,11,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step4815 : Forces 15 137 11 [1,3,0,0,6,0,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10709⟩, step10710⟩, True.intro⟩, step10711⟩, step10712⟩, True.intro⟩, True.intro⟩, step10713⟩, True.intro⟩, step10714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4816 : Forces 15 137 11 [1,3,0,0,6,0,0,9,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a990628d2c518828c2)] ?_
  decide +kernel

theorem step4817 : Forces 15 137 11 [1,3,0,0,6,0,0,9,0,0,8,10,5,2] [] Required := by
  refine priced 9998 [(156,p 0x7592d282a992628f34518828c2),(469,p 0x7592d282a990628f34518828c2),(156,p 0x7592d282a990628f2c518828c2),(313,p 0x5d525282278c628b1c318818c2),(156,p 0x55325282278c628b1c318818c2),(312,p 0x55325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step2288 : Forces 15 137 10 [1,3,0,0,6,0,0,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step4810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4811⟩, step4812⟩, True.intro⟩, step4813⟩, step4814⟩, True.intro⟩, step4815⟩, step4816⟩, True.intro⟩, step4817⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
