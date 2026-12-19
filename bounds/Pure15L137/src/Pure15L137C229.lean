import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6426 : Forces 15 137 11 [1,3,0,0,8,0,9,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c990628f34518828c2),(2,p 0x3a73165d754941c88e628d24418820c2),(2,p 0x73185554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step15006 : Forces 15 137 12 [1,3,10,0,8,0,9,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e4c831478c41852082902),(2,p 0x1d398b2ebaa4a0e44731468841842082102),(2,p 0x398c2aaa6420e3c63142108)] ?_
  decide +kernel

theorem step15007 : Forces 15 137 12 [1,3,10,11,8,0,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c99062873103186),(2,p 0x1d398b2ebaa4a0e4473143188),(2,p 0x1cc61555321071e318a)] ?_
  decide +kernel

theorem step26664 : Forces 15 137 13 [1,3,10,0,8,11,9,0,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d657290712830841478c41852082902),(2,p 0x74e62cbaea92838841868841842082102),(2,p 0x73185554c841c2108)] ?_
  decide +kernel

theorem step26665 : Forces 15 137 13 [1,3,10,12,8,11,9,0,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step26666 : Forces 15 137 13 [1,3,10,0,8,11,9,12,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b36b94940949c68a41852082902),(1,p 0x318c2a4a52),(1,p 0x2a4a52),(1,p 0x4a52)] ?_
  decide +kernel

theorem step40134 : Forces 15 137 16 [1,3,10,0,8,11,9,0,12,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step40135 : Forces 15 137 16 [1,3,10,15,8,11,9,0,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step41798 : Forces 15 137 17 [1,3,10,0,8,11,9,15,12,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41799 : Forces 15 137 17 [1,3,10,16,8,11,9,15,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step41800 : Forces 15 137 17 [1,3,10,0,8,11,9,15,12,16,6,0,5,2] [] Required := by
  refine collision 4 7 8 10 28 ?_
  decide +kernel

theorem step41801 : Forces 15 137 17 [1,3,10,0,8,11,9,15,12,0,6,16,5,2] [] Required := by
  refine collision 7 9 10 13 27 ?_
  decide +kernel

theorem step40136 : Forces 15 137 16 [1,3,10,0,8,11,9,15,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41800⟩, True.intro⟩, step41801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41802 : Forces 15 137 17 [1,3,10,0,8,11,9,0,12,15,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41803 : Forces 15 137 17 [1,3,10,16,8,11,9,0,12,15,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624b948389418420a),(2,p 0x3a731654941c420c),(2,p 0x398c26420e)] ?_
  decide +kernel

theorem step41804 : Forces 15 137 17 [1,3,10,0,8,11,9,16,12,15,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 28 ?_
  decide +kernel

theorem step41805 : Forces 15 137 17 [1,3,10,0,8,11,9,0,12,15,6,16,5,2] [] Required := by
  refine collision 9 11 11 13 21 ?_
  decide +kernel

theorem step40137 : Forces 15 137 16 [1,3,10,0,8,11,9,0,12,15,6,0,5,2] [] Required := by
  refine splitGap ?_ step41802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40138 : Forces 15 137 16 [1,3,10,0,8,11,9,0,12,0,6,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step38015 : Forces 15 137 15 [1,3,10,0,8,11,9,0,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step40134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40136⟩, True.intro⟩, step40137⟩, True.intro⟩, step40138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34015 : Forces 15 137 14 [1,3,10,0,8,11,9,0,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38015
  decide +kernel

theorem step26667 : Forces 15 137 13 [1,3,10,0,8,11,9,0,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step34015
  decide +kernel

theorem step26668 : Forces 15 137 13 [1,3,10,0,8,11,9,0,0,12,6,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c7314657290712830841478c41852082902),(1,p 0x318c264210)] ?_
  decide +kernel

theorem step26669 : Forces 15 137 13 [1,3,10,0,8,11,9,0,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15008 : Forces 15 137 12 [1,3,10,0,8,11,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26666⟩, step26667⟩, step26668⟩, True.intro⟩, step26669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15009 : Forces 15 137 12 [1,3,10,0,8,0,9,11,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc59d5cb4a04a4e4c831468a41852082902),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step26670 : Forces 15 137 13 [1,3,10,0,8,0,9,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step26671 : Forces 15 137 13 [1,3,10,12,8,0,9,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step40139 : Forces 15 137 16 [1,3,10,0,8,12,9,0,11,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step40140 : Forces 15 137 16 [1,3,10,15,8,12,9,0,11,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step41806 : Forces 15 137 17 [1,3,10,0,8,12,9,15,11,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41807 : Forces 15 137 17 [1,3,10,16,8,12,9,15,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step42421 : Forces 15 137 18 [1,3,10,0,8,12,9,15,11,16,6,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42422 : Forces 15 137 18 [1,3,10,17,8,12,9,15,11,16,6,0,5,2] [] Required := by
  refine collision 2 4 8 10 27 ?_
  decide +kernel

theorem step42423 : Forces 15 137 18 [1,3,10,0,8,12,9,15,11,16,6,17,5,2] [] Required := by
  refine collision 6 8 11 14 24 ?_
  decide +kernel

theorem step41808 : Forces 15 137 17 [1,3,10,0,8,12,9,15,11,16,6,0,5,2] [] Required := by
  refine splitGap ?_ step42421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41809 : Forces 15 137 17 [1,3,10,0,8,12,9,15,11,0,6,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step40141 : Forces 15 137 16 [1,3,10,0,8,12,9,15,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41808⟩, True.intro⟩, step41809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40142 : Forces 15 137 16 [1,3,10,0,8,12,9,0,11,15,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step40143 : Forces 15 137 16 [1,3,10,0,8,12,9,0,11,0,6,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step38016 : Forces 15 137 15 [1,3,10,0,8,12,9,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step40139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40141⟩, True.intro⟩, step40142⟩, True.intro⟩, step40143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34016 : Forces 15 137 14 [1,3,10,0,8,12,9,0,11,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38016
  decide +kernel

theorem step26672 : Forces 15 137 13 [1,3,10,0,8,12,9,0,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step34016
  decide +kernel

theorem step26673 : Forces 15 137 13 [1,3,10,0,8,0,9,12,11,0,6,0,5,2] [] Required := by
  refine priced 10002 [(781,p 0x74e62ce96a48b520528e4c831468a41852082902),(157,p 0x3a731664b524529044831468a41852082902),(312,p 0x1d398b2e5a9244731458841842082102),(1094,p 0x318c)] ?_
  decide +kernel

theorem step26674 : Forces 15 137 13 [1,3,10,0,8,0,9,0,11,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step26675 : Forces 15 137 13 [1,3,10,0,8,0,9,0,11,0,6,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step15010 : Forces 15 137 12 [1,3,10,0,8,0,9,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26671⟩, True.intro⟩, step26672⟩, True.intro⟩, step26673⟩, True.intro⟩, step26674⟩, True.intro⟩, step26675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15011 : Forces 15 137 12 [1,3,10,0,8,0,9,0,0,11,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0xe9cc58e628cae520e4c831468a41852082902)] ?_
  decide +kernel

theorem step15012 : Forces 15 137 12 [1,3,10,0,8,0,9,0,0,0,6,11,5,2] [] Required := by
  refine priced 10003 [(37,p 0x3acae520e4c831478c41862083102),(593,p 0x3acae520e4c831478c41852082902),(36,p 0x3acae520e4c831468c41852082902),(13,p 0x36bae520e4c831468c41852082902),(73,p 0x2ebaa4a0e44731468a41842082102),(131,p 0x2ebaa4a0e44731468841842082102),(74,p 0x2eba64a0e44731458841842082102),(122,p 0x2eaa6420e3c631448841842082102),(352,p 0x2aaa6420e3c63142108),(24,p 0x154c9420318c),(148,p 0x154c8420318c)] ?_
  decide +kernel

theorem step6427 : Forces 15 137 11 [1,3,10,0,8,0,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15007⟩, True.intro⟩, step15008⟩, True.intro⟩, step15009⟩, step15010⟩, step15011⟩, True.intro⟩, step15012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6428 : Forces 15 137 11 [1,3,0,10,8,0,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acae520e4c8314398834518828c2),(1,p 0x1d398b2ebaa4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step15013 : Forces 15 137 12 [1,3,0,0,8,10,9,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e250610828f34518828c2),(2,p 0xe9cc5975d5250710830d24418820c2),(2,p 0xe630aaa99083891c318818c2)] ?_
  decide +kernel

theorem step26676 : Forces 15 137 13 [1,3,11,0,8,10,9,0,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d657290712830841478c41852082902),(2,p 0x74e62cbaea92838841868841842082102),(2,p 0x73185554c841c2108)] ?_
  decide +kernel

theorem step26677 : Forces 15 137 13 [1,3,11,12,8,10,9,0,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step34017 : Forces 15 137 14 [1,3,11,0,8,10,9,12,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34018 : Forces 15 137 14 [1,3,11,13,8,10,9,12,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step41810 : Forces 15 137 17 [1,3,11,0,8,10,9,12,13,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41811 : Forces 15 137 17 [1,3,11,16,8,10,9,12,13,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step42424 : Forces 15 137 18 [1,3,11,0,8,10,9,12,13,16,6,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42425 : Forces 15 137 18 [1,3,11,17,8,10,9,12,13,16,6,0,5,2] [] Required := by
  refine collision 3 6 8 11 35 ?_
  decide +kernel

theorem step42426 : Forces 15 137 18 [1,3,11,0,8,10,9,12,13,16,6,17,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step41812 : Forces 15 137 17 [1,3,11,0,8,10,9,12,13,16,6,0,5,2] [] Required := by
  refine splitGap ?_ step42424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41813 : Forces 15 137 17 [1,3,11,0,8,10,9,12,13,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step40144 : Forces 15 137 16 [1,3,11,0,8,10,9,12,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41812⟩, True.intro⟩, step41813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38017 : Forces 15 137 15 [1,3,11,0,8,10,9,12,13,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40144
  decide +kernel

theorem step34019 : Forces 15 137 14 [1,3,11,0,8,10,9,12,13,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38017
  decide +kernel

theorem step34020 : Forces 15 137 14 [1,3,11,0,8,10,9,12,0,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34021 : Forces 15 137 14 [1,3,11,0,8,10,9,12,0,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26678 : Forces 15 137 13 [1,3,11,0,8,10,9,12,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34019⟩, step34020⟩, True.intro⟩, step34021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34022 : Forces 15 137 14 [1,3,11,0,8,10,9,0,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34023 : Forces 15 137 14 [1,3,11,13,8,10,9,0,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step41814 : Forces 15 137 17 [1,3,11,0,8,10,9,13,12,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41815 : Forces 15 137 17 [1,3,11,16,8,10,9,13,12,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step41816 : Forces 15 137 17 [1,3,11,0,8,10,9,13,12,16,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step41817 : Forces 15 137 17 [1,3,11,0,8,10,9,13,12,0,6,16,5,2] [] Required := by
  refine collision 4 7 10 13 27 ?_
  decide +kernel

theorem step40145 : Forces 15 137 16 [1,3,11,0,8,10,9,13,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41816⟩, True.intro⟩, step41817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38018 : Forces 15 137 15 [1,3,11,0,8,10,9,13,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40145
  decide +kernel

theorem step34024 : Forces 15 137 14 [1,3,11,0,8,10,9,13,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38018
  decide +kernel

theorem step34025 : Forces 15 137 14 [1,3,11,0,8,10,9,0,12,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34026 : Forces 15 137 14 [1,3,11,0,8,10,9,0,12,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26679 : Forces 15 137 13 [1,3,11,0,8,10,9,0,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34024⟩, True.intro⟩, step34025⟩, True.intro⟩, step34026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26680 : Forces 15 137 13 [1,3,11,0,8,10,9,0,0,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26681 : Forces 15 137 13 [1,3,11,0,8,10,9,0,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15014 : Forces 15 137 12 [1,3,11,0,8,10,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26678⟩, step26679⟩, step26680⟩, True.intro⟩, step26681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15015 : Forces 15 137 12 [1,3,0,11,8,10,9,0,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step26682 : Forces 15 137 13 [1,3,0,0,8,10,9,11,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e62ceb25a50292712930f34518828c2),(2,p 0x3a73165d7292812938d24418820c2),(2,p 0x398c2aa9294091c318818c2)] ?_
  decide +kernel

theorem step34027 : Forces 15 137 14 [1,3,12,0,8,10,9,11,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34028 : Forces 15 137 14 [1,3,12,13,8,10,9,11,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c4a4c),(2,p 0xe9cc5975ca4a04a4e),(2,p 0xe630aaa4a50)] ?_
  decide +kernel

theorem step38019 : Forces 15 137 15 [1,3,12,0,8,10,9,11,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38020 : Forces 15 137 15 [1,3,12,14,8,10,9,11,13,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step38021 : Forces 15 137 15 [1,3,12,0,8,10,9,11,13,14,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step38022 : Forces 15 137 15 [1,3,12,0,8,10,9,11,13,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step34029 : Forces 15 137 14 [1,3,12,0,8,10,9,11,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38021⟩, True.intro⟩, step38022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34030 : Forces 15 137 14 [1,3,12,0,8,10,9,11,0,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34031 : Forces 15 137 14 [1,3,12,0,8,10,9,11,0,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step26683 : Forces 15 137 13 [1,3,12,0,8,10,9,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34029⟩, step34030⟩, True.intro⟩, step34031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26684 : Forces 15 137 13 [1,3,0,12,8,10,9,11,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step34032 : Forces 15 137 14 [1,3,0,0,8,10,9,11,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38023 : Forces 15 137 15 [1,3,13,0,8,10,9,11,12,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38024 : Forces 15 137 15 [1,3,13,14,8,10,9,11,12,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step38025 : Forces 15 137 15 [1,3,13,0,8,10,9,11,12,14,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step38026 : Forces 15 137 15 [1,3,13,0,8,10,9,11,12,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step34033 : Forces 15 137 14 [1,3,13,0,8,10,9,11,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38025⟩, True.intro⟩, step38026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34034 : Forces 15 137 14 [1,3,0,13,8,10,9,11,12,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34035 : Forces 15 137 14 [1,3,0,0,8,10,9,11,12,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34036 : Forces 15 137 14 [1,3,0,0,8,10,9,11,12,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step26685 : Forces 15 137 13 [1,3,0,0,8,10,9,11,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34033⟩, step34034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34035⟩, True.intro⟩, step34036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26686 : Forces 15 137 13 [1,3,0,0,8,10,9,11,0,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26687 : Forces 15 137 13 [1,3,0,0,8,10,9,11,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15016 : Forces 15 137 12 [1,3,0,0,8,10,9,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26683⟩, step26684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26685⟩, step26686⟩, True.intro⟩, step26687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26688 : Forces 15 137 13 [1,3,0,0,8,10,9,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34037 : Forces 15 137 14 [1,3,12,0,8,10,9,0,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34038 : Forces 15 137 14 [1,3,12,13,8,10,9,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step38027 : Forces 15 137 15 [1,3,12,0,8,10,9,13,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38028 : Forces 15 137 15 [1,3,12,14,8,10,9,13,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step38029 : Forces 15 137 15 [1,3,12,0,8,10,9,13,11,14,6,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0x1d398b1cc50e62478c41862083102),(323,p 0xe9cc58c62858841842082102)] ?_
  decide +kernel

theorem step38030 : Forces 15 137 15 [1,3,12,0,8,10,9,13,11,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step34039 : Forces 15 137 14 [1,3,12,0,8,10,9,13,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38029⟩, True.intro⟩, step38030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34040 : Forces 15 137 14 [1,3,12,0,8,10,9,0,11,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34041 : Forces 15 137 14 [1,3,12,0,8,10,9,0,11,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26689 : Forces 15 137 13 [1,3,12,0,8,10,9,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34039⟩, True.intro⟩, step34040⟩, True.intro⟩, step34041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26690 : Forces 15 137 13 [1,3,0,12,8,10,9,0,11,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step34042 : Forces 15 137 14 [1,3,0,0,8,10,9,12,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38031 : Forces 15 137 15 [1,3,13,0,8,10,9,12,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38032 : Forces 15 137 15 [1,3,13,14,8,10,9,12,11,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step38033 : Forces 15 137 15 [1,3,13,0,8,10,9,12,11,14,6,0,5,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step38034 : Forces 15 137 15 [1,3,13,0,8,10,9,12,11,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34043 : Forces 15 137 14 [1,3,13,0,8,10,9,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38033⟩, True.intro⟩, step38034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34044 : Forces 15 137 14 [1,3,0,13,8,10,9,12,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step34045 : Forces 15 137 14 [1,3,0,0,8,10,9,12,11,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34046 : Forces 15 137 14 [1,3,0,0,8,10,9,12,11,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26691 : Forces 15 137 13 [1,3,0,0,8,10,9,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34043⟩, step34044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34045⟩, True.intro⟩, step34046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26692 : Forces 15 137 13 [1,3,0,0,8,10,9,0,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26693 : Forces 15 137 13 [1,3,0,0,8,10,9,0,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15017 : Forces 15 137 12 [1,3,0,0,8,10,9,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26689⟩, step26690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26691⟩, True.intro⟩, step26692⟩, True.intro⟩, step26693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15018 : Forces 15 137 12 [1,3,0,0,8,10,9,0,0,11,6,0,5,2] [] Required := by
  refine priced 10001 [(43,p 0xe9cc58e628eae5a0e290612828f34518828c2),(799,p 0xe9cc58e628cae520e250610828f34518828c2),(87,p 0xe9cc58e628bae520e250610828d2c418820c2),(129,p 0x1d318b2a99083891c318818c2),(195,p 0x318c2642101c318818c2)] ?_
  decide +kernel

theorem step15019 : Forces 15 137 12 [1,3,0,0,8,10,9,0,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step6429 : Forces 15 137 11 [1,3,0,0,8,10,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15014⟩, step15015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15016⟩, step15017⟩, step15018⟩, True.intro⟩, step15019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15020 : Forces 15 137 12 [1,3,0,0,8,0,9,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c990628f34518828c2),(2,p 0x1d398b2eb94940949c88e628d24418820c2),(2,p 0x1cc6155494a078c62891c318818c2)] ?_
  decide +kernel

theorem step26694 : Forces 15 137 13 [1,3,11,0,8,0,9,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e4c831478c41852082902),(2,p 0xe9cc5975ca4a04a4e44731468841842082102),(2,p 0xe630aaa4a503c63142108)] ?_
  decide +kernel

theorem step26695 : Forces 15 137 13 [1,3,11,12,8,0,9,10,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c99062873103186),(2,p 0xe9cc5975ca4a04a4e4473143188),(2,p 0x731855525281e318a)] ?_
  decide +kernel

theorem step34047 : Forces 15 137 14 [1,3,11,0,8,12,9,10,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34048 : Forces 15 137 14 [1,3,11,13,8,12,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step41818 : Forces 15 137 17 [1,3,11,0,8,12,9,10,13,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41819 : Forces 15 137 17 [1,3,11,16,8,12,9,10,13,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step41820 : Forces 15 137 17 [1,3,11,0,8,12,9,10,13,16,6,0,5,2] [] Required := by
  refine collision 4 7 8 10 29 ?_
  decide +kernel

theorem step41821 : Forces 15 137 17 [1,3,11,0,8,12,9,10,13,0,6,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step40146 : Forces 15 137 16 [1,3,11,0,8,12,9,10,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41820⟩, True.intro⟩, step41821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38035 : Forces 15 137 15 [1,3,11,0,8,12,9,10,13,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40146
  decide +kernel

theorem step34049 : Forces 15 137 14 [1,3,11,0,8,12,9,10,13,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38035
  decide +kernel

theorem step34050 : Forces 15 137 14 [1,3,11,0,8,12,9,10,0,13,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step34051 : Forces 15 137 14 [1,3,11,0,8,12,9,10,0,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step26696 : Forces 15 137 13 [1,3,11,0,8,12,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34049⟩, step34050⟩, True.intro⟩, step34051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26697 : Forces 15 137 13 [1,3,11,0,8,0,9,10,12,0,6,0,5,2] [] Required := by
  refine priced 10002 [(781,p 0x74e62ce96a48b520528e4c831468a41852082902),(157,p 0x3a731664b52452904c831468a41852082902),(312,p 0x1d398b2e5a9244731458841842082102)] ?_
  decide +kernel

theorem step26698 : Forces 15 137 13 [1,3,11,0,8,0,9,10,0,12,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step26699 : Forces 15 137 13 [1,3,11,0,8,0,9,10,0,0,6,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step15021 : Forces 15 137 12 [1,3,11,0,8,0,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26695⟩, True.intro⟩, step26696⟩, True.intro⟩, True.intro⟩, step26697⟩, step26698⟩, True.intro⟩, step26699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15022 : Forces 15 137 12 [1,3,0,11,8,0,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step15023 : Forces 15 137 12 [1,3,0,0,8,11,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step26700 : Forces 15 137 13 [1,3,0,0,8,0,9,10,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step34052 : Forces 15 137 14 [1,3,12,0,8,0,9,10,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34053 : Forces 15 137 14 [1,3,12,13,8,0,9,10,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step34054 : Forces 15 137 14 [1,3,12,0,8,13,9,10,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step34055 : Forces 15 137 14 [1,3,12,0,8,0,9,10,11,13,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step34056 : Forces 15 137 14 [1,3,12,0,8,0,9,10,11,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step26701 : Forces 15 137 13 [1,3,12,0,8,0,9,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34053⟩, True.intro⟩, step34054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34055⟩, True.intro⟩, step34056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26702 : Forces 15 137 13 [1,3,0,12,8,0,9,10,11,0,6,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x74e62ce98a48b520528e4c931439882c518828c2),(159,p 0x3a731664b52452904c831439882c518828c2),(238,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step26703 : Forces 15 137 13 [1,3,0,0,8,12,9,10,11,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step26704 : Forces 15 137 13 [1,3,0,0,8,0,9,10,11,12,6,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step26705 : Forces 15 137 13 [1,3,0,0,8,0,9,10,11,0,6,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step15024 : Forces 15 137 12 [1,3,0,0,8,0,9,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26701⟩, step26702⟩, True.intro⟩, step26703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26704⟩, True.intro⟩, step26705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15025 : Forces 15 137 12 [1,3,0,0,8,0,9,10,0,11,6,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0xe9cc58e628c96940a49c990628f34518828c2),(172,p 0xe9cc58e628b96940a49c990628d2c418820c2)] ?_
  decide +kernel

theorem step15026 : Forces 15 137 12 [1,3,0,0,8,0,9,10,0,0,6,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ac96940949c990628f2c518828c2),(834,p 0x174c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step6430 : Forces 15 137 11 [1,3,0,0,8,0,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15021⟩, step15022⟩, True.intro⟩, step15023⟩, True.intro⟩, True.intro⟩, step15024⟩, step15025⟩, True.intro⟩, step15026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15027 : Forces 15 137 12 [1,3,0,0,8,0,9,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step26706 : Forces 15 137 13 [1,3,11,0,8,0,9,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step26707 : Forces 15 137 13 [1,3,11,12,8,0,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step34057 : Forces 15 137 14 [1,3,11,0,8,12,9,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34058 : Forces 15 137 14 [1,3,11,13,8,12,9,0,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step41822 : Forces 15 137 17 [1,3,11,0,8,12,9,13,10,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41823 : Forces 15 137 17 [1,3,11,16,8,12,9,13,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e),(2,p 0x3a73165cb5245290),(2,p 0x398c2a5292)] ?_
  decide +kernel

theorem step41824 : Forces 15 137 17 [1,3,11,0,8,12,9,13,10,16,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step41825 : Forces 15 137 17 [1,3,11,0,8,12,9,13,10,0,6,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step40147 : Forces 15 137 16 [1,3,11,0,8,12,9,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41824⟩, True.intro⟩, step41825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38036 : Forces 15 137 15 [1,3,11,0,8,12,9,13,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40147
  decide +kernel

theorem step34059 : Forces 15 137 14 [1,3,11,0,8,12,9,13,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38036
  decide +kernel

theorem step34060 : Forces 15 137 14 [1,3,11,0,8,12,9,0,10,13,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step34061 : Forces 15 137 14 [1,3,11,0,8,12,9,0,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step26708 : Forces 15 137 13 [1,3,11,0,8,12,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34059⟩, True.intro⟩, step34060⟩, True.intro⟩, step34061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34062 : Forces 15 137 14 [1,3,11,0,8,0,9,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34063 : Forces 15 137 14 [1,3,11,13,8,0,9,12,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step34064 : Forces 15 137 14 [1,3,11,0,8,13,9,12,10,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step34065 : Forces 15 137 14 [1,3,11,0,8,0,9,12,10,13,6,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step34066 : Forces 15 137 14 [1,3,11,0,8,0,9,12,10,0,6,13,5,2] [] Required := by
  refine priced 9999 [(256,p 0x64b524529044831468a41852082902),(1026,p 0x64b524529044731458a41842082102),(769,p 0x2e52923c73142908)] ?_
  decide +kernel

theorem step26709 : Forces 15 137 13 [1,3,11,0,8,0,9,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34063⟩, True.intro⟩, step34064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34065⟩, True.intro⟩, step34066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26710 : Forces 15 137 13 [1,3,11,0,8,0,9,0,10,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step26711 : Forces 15 137 13 [1,3,11,0,8,0,9,0,10,0,6,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step15028 : Forces 15 137 12 [1,3,11,0,8,0,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26707⟩, True.intro⟩, step26708⟩, True.intro⟩, step26709⟩, True.intro⟩, step26710⟩, True.intro⟩, step26711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15029 : Forces 15 137 12 [1,3,0,11,8,0,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0xe9cc59d31492e520e4c9314398834518828c2),(232,p 0xe9cc59d31492e520e4c931439882c518828c2),(233,p 0xe9cc59d31492e520e4c831439882c518828c2),(232,p 0xe9cc5992d492a4a0e4c731439882c518828c2),(233,p 0xe9cc5972d49264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step26712 : Forces 15 137 13 [1,3,0,0,8,11,9,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34067 : Forces 15 137 14 [1,3,12,0,8,11,9,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34068 : Forces 15 137 14 [1,3,12,13,8,11,9,0,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step38037 : Forces 15 137 15 [1,3,12,0,8,11,9,13,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38038 : Forces 15 137 15 [1,3,12,14,8,11,9,13,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step38039 : Forces 15 137 15 [1,3,12,0,8,11,9,13,10,14,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step38040 : Forces 15 137 15 [1,3,12,0,8,11,9,13,10,0,6,14,5,2] [] Required := by
  refine collision 4 6 11 13 19 ?_
  decide +kernel

theorem step34069 : Forces 15 137 14 [1,3,12,0,8,11,9,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38039⟩, True.intro⟩, step38040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34070 : Forces 15 137 14 [1,3,12,0,8,11,9,0,10,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34071 : Forces 15 137 14 [1,3,12,0,8,11,9,0,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step26713 : Forces 15 137 13 [1,3,12,0,8,11,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34069⟩, True.intro⟩, step34070⟩, True.intro⟩, step34071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26714 : Forces 15 137 13 [1,3,0,12,8,11,9,0,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step34072 : Forces 15 137 14 [1,3,0,0,8,11,9,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38041 : Forces 15 137 15 [1,3,13,0,8,11,9,12,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38042 : Forces 15 137 15 [1,3,13,14,8,11,9,12,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step38043 : Forces 15 137 15 [1,3,13,0,8,11,9,12,10,14,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step38044 : Forces 15 137 15 [1,3,13,0,8,11,9,12,10,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34073 : Forces 15 137 14 [1,3,13,0,8,11,9,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38043⟩, True.intro⟩, step38044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34074 : Forces 15 137 14 [1,3,0,13,8,11,9,12,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step34075 : Forces 15 137 14 [1,3,0,0,8,11,9,12,10,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34076 : Forces 15 137 14 [1,3,0,0,8,11,9,12,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step26715 : Forces 15 137 13 [1,3,0,0,8,11,9,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34073⟩, step34074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34075⟩, True.intro⟩, step34076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26716 : Forces 15 137 13 [1,3,0,0,8,11,9,0,10,12,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step26717 : Forces 15 137 13 [1,3,0,0,8,11,9,0,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15030 : Forces 15 137 12 [1,3,0,0,8,11,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26713⟩, step26714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26715⟩, True.intro⟩, step26716⟩, True.intro⟩, step26717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26718 : Forces 15 137 13 [1,3,0,0,8,0,9,11,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step34077 : Forces 15 137 14 [1,3,12,0,8,0,9,11,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34078 : Forces 15 137 14 [1,3,12,13,8,0,9,11,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step34079 : Forces 15 137 14 [1,3,12,0,8,13,9,11,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step34080 : Forces 15 137 14 [1,3,12,0,8,0,9,11,10,13,6,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step34081 : Forces 15 137 14 [1,3,12,0,8,0,9,11,10,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step26719 : Forces 15 137 13 [1,3,12,0,8,0,9,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34078⟩, True.intro⟩, step34079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34080⟩, True.intro⟩, step34081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26720 : Forces 15 137 13 [1,3,0,12,8,0,9,11,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step26721 : Forces 15 137 13 [1,3,0,0,8,12,9,11,10,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step26722 : Forces 15 137 13 [1,3,0,0,8,0,9,11,10,12,6,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step26723 : Forces 15 137 13 [1,3,0,0,8,0,9,11,10,0,6,12,5,2] [] Required := by
  refine priced 10000 [(526,p 0x1d314916a40a51c992628f2c518828c2),(527,p 0xb96a48a52088e628d24418820c2),(526,p 0x5ca52478c628b24318818c2)] ?_
  decide +kernel

theorem step15031 : Forces 15 137 12 [1,3,0,0,8,0,9,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26719⟩, step26720⟩, True.intro⟩, step26721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26722⟩, True.intro⟩, step26723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15032 : Forces 15 137 12 [1,3,0,0,8,0,9,0,10,11,6,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(2,p 0xe9cc58e62863125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step15033 : Forces 15 137 12 [1,3,0,0,8,0,9,0,10,0,6,11,5,2] [] Required := by
  refine priced 10003 [(217,p 0x3a62925ca41c990628f34518828c2),(435,p 0x3a629254941c990628f2c518828c2),(218,p 0x3a5a9254941c88e628d2c518828c2),(652,p 0x2e52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step6431 : Forces 15 137 11 [1,3,0,0,8,0,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15028⟩, step15029⟩, True.intro⟩, step15030⟩, True.intro⟩, step15031⟩, True.intro⟩, step15032⟩, True.intro⟩, step15033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6432 : Forces 15 137 11 [1,3,0,0,8,0,9,0,0,10,6,0,5,2] [] Required := by
  refine priced 10004 [(138,p 0x1d398b1cc51d5cb41c992628f34518828c2),(759,p 0x1d398b1cc5195ca41c990628f34518828c2),(137,p 0xe98c59544841c78c62891c318818c2),(207,p 0x63184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step6433 : Forces 15 137 11 [1,3,0,0,8,0,9,0,0,0,6,10,5,2] [] Required := by
  refine priced 10001 [(811,p 0x7595ca41c990628f34518828c2),(270,p 0x5d54c841c78e628b24318818c2),(270,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step2638 : Forces 15 137 10 [1,3,0,0,8,0,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6427⟩, step6428⟩, True.intro⟩, step6429⟩, True.intro⟩, step6430⟩, step6431⟩, step6432⟩, True.intro⟩, step6433⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
