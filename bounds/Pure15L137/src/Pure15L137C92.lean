import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4802 : Forces 15 137 11 [1,3,0,0,6,0,9,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c990628f34518828c2),(2,p 0x3a73165d754941c88e628d24418820c2),(2,p 0x73185554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10666 : Forces 15 137 12 [1,3,10,0,6,0,9,0,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e4c831478c41852082902),(2,p 0x1d398b2ebaa4a0e44731468841842082102),(2,p 0x398c2aaa6420e3c63142108)] ?_
  decide +kernel

theorem step10667 : Forces 15 137 12 [1,3,10,11,6,0,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c99062873103186),(2,p 0x1d398b2ebaa4a0e4473143188),(2,p 0x1cc61555321071e318a)] ?_
  decide +kernel

theorem step10668 : Forces 15 137 12 [1,3,10,0,6,11,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xe9cc59d657290712830941478c41852082902),(238,p 0xe9cc59d5d7290712830841478c41852082902),(476,p 0xe9cc59d5d5250712830841478a41852082902),(1191,p 0xc630aa64210)] ?_
  decide +kernel

theorem step10669 : Forces 15 137 12 [1,3,10,0,6,0,9,11,0,0,8,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0xe9cc59d5cb4a0524e4c831468a41852082902),(741,p 0xe9cc5995ca4a04a4e44831468a41852082902),(1482,p 0x63185494a4318c),(370,p 0x5494a4318c)] ?_
  decide +kernel

theorem step20086 : Forces 15 137 13 [1,3,10,0,6,0,9,0,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step20087 : Forces 15 137 13 [1,3,10,12,6,0,9,0,11,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step20088 : Forces 15 137 13 [1,3,10,0,6,12,9,0,11,0,8,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x74e62ce98a497290712830941478c41862083102),(238,p 0x74e62cb94a4932107162106),(1429,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step20089 : Forces 15 137 13 [1,3,10,0,6,0,9,12,11,0,8,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0x74e62ce96a48b520528e4c831468a41852082902),(741,p 0x3a731664b524529044831468a41852082902),(1482,p 0x18c60a528318c),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step20090 : Forces 15 137 13 [1,3,10,0,6,0,9,0,11,12,8,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step20091 : Forces 15 137 13 [1,3,10,0,6,0,9,0,11,0,8,12,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d31492e520e4c831478c41852082902),(454,p 0x172d49264a0e3c731458841842082102),(455,p 0x5cb524992838f1cc5162106),(454,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10670 : Forces 15 137 12 [1,3,10,0,6,0,9,0,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20087⟩, True.intro⟩, step20088⟩, True.intro⟩, step20089⟩, True.intro⟩, step20090⟩, True.intro⟩, step20091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10671 : Forces 15 137 12 [1,3,10,0,6,0,9,0,0,11,8,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x63184c8420318c)] ?_
  decide +kernel

theorem step10672 : Forces 15 137 12 [1,3,10,0,6,0,9,0,0,0,8,11,5,2] [] Required := by
  refine priced 10000 [(714,p 0x32ba64a0e3c731458a41842082102),(1429,p 0xbaa990838f1cc5162106),(1428,p 0xaa689083863182108)] ?_
  decide +kernel

theorem step4803 : Forces 15 137 11 [1,3,10,0,6,0,9,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10667⟩, True.intro⟩, step10668⟩, True.intro⟩, step10669⟩, step10670⟩, step10671⟩, True.intro⟩, step10672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4804 : Forces 15 137 11 [1,3,0,10,6,0,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x1d398b3acae520e4c8314398834518828c2),(1,p 0x1d398b32ba64a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10673 : Forces 15 137 12 [1,3,0,0,6,10,9,0,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e250610828f34518828c2),(2,p 0xe9cc5975d5250710830d24418820c2),(2,p 0xe630aaa99083891c318818c2)] ?_
  decide +kernel

theorem step10674 : Forces 15 137 12 [1,3,11,0,6,10,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0xe9cc59d657290712830941478c41862083102),(454,p 0xe9cc59d5d5250712830841468a41852082902),(1364,p 0xc630aa64210)] ?_
  decide +kernel

theorem step10675 : Forces 15 137 12 [1,3,0,11,6,10,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x74e62cebab9483894184a0a34618830c2),(454,p 0x74e62ceb2b9483894184a0a34518828c2),(182,p 0x74e62ceb2a948389418420a2c518828c2),(182,p 0x74e62ccaea928388418420a2c518828c2),(182,p 0x1d318b2eaa6420e1c318818c2),(182,p 0x398c2aaa6420e1c318818c2)] ?_
  decide +kernel

theorem step10676 : Forces 15 137 12 [1,3,0,0,6,10,9,11,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0xe9cc59d64b4a0524e252612928f34518828c2),(563,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(141,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(423,p 0x1d358b2ea92940b1c318818c2),(140,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step20092 : Forces 15 137 13 [1,3,0,0,6,10,9,0,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step20093 : Forces 15 137 13 [1,3,12,0,6,10,9,0,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step20094 : Forces 15 137 13 [1,3,0,12,6,10,9,0,11,0,8,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x3a731674e524b9483894184a0a34618830c2),(454,p 0x3a731674c524b9483894184a0a34518828c2),(182,p 0x3a731674c524a948389418420a2c518828c2),(182,p 0x3a731664b524a928388418420a2c518828c2),(182,p 0xe98c597294926420e1c318818c2),(182,p 0x1cc615294926420e1c318818c2)] ?_
  decide +kernel

theorem step20095 : Forces 15 137 13 [1,3,0,0,6,10,9,12,11,0,8,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x1d398b3a62922d4814a38f34518828c2),(143,p 0x1d398b365a922d4814a38f34518828c2),(286,p 0x74e62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step20096 : Forces 15 137 13 [1,3,0,0,6,10,9,0,11,12,8,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e62c731439892e5a0e29061482913c618830c2),(625,p 0x74e62c731439892e520e250612828f34518828c2)] ?_
  decide +kernel

theorem step20097 : Forces 15 137 13 [1,3,0,0,6,10,9,0,11,0,8,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step10677 : Forces 15 137 12 [1,3,0,0,6,10,9,0,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20093⟩, step20094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20095⟩, True.intro⟩, step20096⟩, True.intro⟩, step20097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10678 : Forces 15 137 12 [1,3,0,0,6,10,9,0,0,11,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step10679 : Forces 15 137 12 [1,3,0,0,6,10,9,0,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step4805 : Forces 15 137 11 [1,3,0,0,6,10,9,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10674⟩, step10675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step10676⟩, step10677⟩, step10678⟩, True.intro⟩, step10679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10680 : Forces 15 137 12 [1,3,0,0,6,0,9,10,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c990628f34518828c2),(2,p 0x1d398b2eb94940949c88e628d24418820c2),(2,p 0x1cc6155494a078c62891c318818c2)] ?_
  decide +kernel

theorem step20098 : Forces 15 137 13 [1,3,11,0,6,0,9,10,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e4c831478c41852082902),(2,p 0xe9cc5975ca4a04a4e44731468841842082102),(2,p 0xe630aaa4a503c63142108)] ?_
  decide +kernel

theorem step20099 : Forces 15 137 13 [1,3,11,12,6,0,9,10,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c99062873103186),(2,p 0xe9cc5975ca4a04a4e4473143188),(2,p 0x731855525281e318a)] ?_
  decide +kernel

theorem step30090 : Forces 15 137 14 [1,3,11,0,6,12,9,10,0,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step30091 : Forces 15 137 14 [1,3,11,13,6,12,9,10,0,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step40682 : Forces 15 137 17 [1,3,11,0,6,12,9,10,13,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40683 : Forces 15 137 17 [1,3,11,16,6,12,9,10,13,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step40684 : Forces 15 137 17 [1,3,11,0,6,12,9,10,13,16,8,0,5,2] [] Required := by
  refine collision 4 8 8 11 37 ?_
  decide +kernel

theorem step40685 : Forces 15 137 17 [1,3,11,0,6,12,9,10,13,0,8,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step38847 : Forces 15 137 16 [1,3,11,0,6,12,9,10,13,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step40682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40684⟩, True.intro⟩, step40685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36024 : Forces 15 137 15 [1,3,11,0,6,12,9,10,13,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38847
  decide +kernel

theorem step30092 : Forces 15 137 14 [1,3,11,0,6,12,9,10,13,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36024
  decide +kernel

theorem step30093 : Forces 15 137 14 [1,3,11,0,6,12,9,10,0,13,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step30094 : Forces 15 137 14 [1,3,11,0,6,12,9,10,0,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step20100 : Forces 15 137 13 [1,3,11,0,6,12,9,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30092⟩, step30093⟩, True.intro⟩, step30094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30095 : Forces 15 137 14 [1,3,11,0,6,0,9,10,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30096 : Forces 15 137 14 [1,3,11,13,6,0,9,10,12,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step30097 : Forces 15 137 14 [1,3,11,0,6,13,9,10,12,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step30098 : Forces 15 137 14 [1,3,11,0,6,0,9,10,12,13,8,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x74e62c73144c831478a41852082902),(702,p 0x74e62c73144c831468a41852082902),(175,p 0x73183c63142108),(702,p 0x318c)] ?_
  decide +kernel

theorem step30099 : Forces 15 137 14 [1,3,11,0,6,0,9,10,12,0,8,13,5,2] [] Required := by
  refine priced 9999 [(256,p 0x64b524529044831468a41852082902),(1026,p 0x64b524529044731458a41842082102),(769,p 0x2e52923c73142908)] ?_
  decide +kernel

theorem step20101 : Forces 15 137 13 [1,3,11,0,6,0,9,10,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30096⟩, True.intro⟩, step30097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30098⟩, True.intro⟩, step30099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20102 : Forces 15 137 13 [1,3,11,0,6,0,9,10,0,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step20103 : Forces 15 137 13 [1,3,11,0,6,0,9,10,0,0,8,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10681 : Forces 15 137 12 [1,3,11,0,6,0,9,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20099⟩, True.intro⟩, step20100⟩, True.intro⟩, True.intro⟩, step20101⟩, step20102⟩, True.intro⟩, step20103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10682 : Forces 15 137 12 [1,3,0,11,6,0,9,10,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d64b4a0524e4c8314398834518828c2),(257,p 0xe9cc5995ca4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10683 : Forces 15 137 12 [1,3,0,0,6,11,9,10,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0xe9cc59d64b4a0524e252612928f34518828c2),(563,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(141,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(423,p 0x1d358b2ea92940b1c318818c2),(140,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step20104 : Forces 15 137 13 [1,3,0,0,6,0,9,10,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step30100 : Forces 15 137 14 [1,3,12,0,6,0,9,10,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30101 : Forces 15 137 14 [1,3,12,13,6,0,9,10,11,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step30102 : Forces 15 137 14 [1,3,12,0,6,13,9,10,11,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step30103 : Forces 15 137 14 [1,3,12,0,6,0,9,10,11,13,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step30104 : Forces 15 137 14 [1,3,12,0,6,0,9,10,11,0,8,13,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step20105 : Forces 15 137 13 [1,3,12,0,6,0,9,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30101⟩, True.intro⟩, step30102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30103⟩, True.intro⟩, step30104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20106 : Forces 15 137 13 [1,3,0,12,6,0,9,10,11,0,8,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step20107 : Forces 15 137 13 [1,3,0,0,6,12,9,10,11,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step20108 : Forces 15 137 13 [1,3,0,0,6,0,9,10,11,12,8,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step20109 : Forces 15 137 13 [1,3,0,0,6,0,9,10,11,0,8,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10684 : Forces 15 137 12 [1,3,0,0,6,0,9,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20105⟩, step20106⟩, True.intro⟩, step20107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20108⟩, True.intro⟩, step20109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10685 : Forces 15 137 12 [1,3,0,0,6,0,9,10,0,11,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step10686 : Forces 15 137 12 [1,3,0,0,6,0,9,10,0,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step4806 : Forces 15 137 11 [1,3,0,0,6,0,9,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10681⟩, step10682⟩, True.intro⟩, step10683⟩, True.intro⟩, True.intro⟩, step10684⟩, step10685⟩, True.intro⟩, step10686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10687 : Forces 15 137 12 [1,3,0,0,6,0,9,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step20110 : Forces 15 137 13 [1,3,11,0,6,0,9,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step20111 : Forces 15 137 13 [1,3,11,12,6,0,9,0,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step30105 : Forces 15 137 14 [1,3,11,0,6,12,9,0,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step30106 : Forces 15 137 14 [1,3,11,13,6,12,9,0,10,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step40686 : Forces 15 137 17 [1,3,11,0,6,12,9,13,10,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40687 : Forces 15 137 17 [1,3,11,16,6,12,9,13,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step40688 : Forces 15 137 17 [1,3,11,0,6,12,9,13,10,16,8,0,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step40689 : Forces 15 137 17 [1,3,11,0,6,12,9,13,10,0,8,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step38848 : Forces 15 137 16 [1,3,11,0,6,12,9,13,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step40686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40688⟩, True.intro⟩, step40689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36025 : Forces 15 137 15 [1,3,11,0,6,12,9,13,10,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38848
  decide +kernel

theorem step30107 : Forces 15 137 14 [1,3,11,0,6,12,9,13,10,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36025
  decide +kernel

theorem step30108 : Forces 15 137 14 [1,3,11,0,6,12,9,0,10,13,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step30109 : Forces 15 137 14 [1,3,11,0,6,12,9,0,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step20112 : Forces 15 137 13 [1,3,11,0,6,12,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30107⟩, True.intro⟩, step30108⟩, True.intro⟩, step30109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30110 : Forces 15 137 14 [1,3,11,0,6,0,9,12,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30111 : Forces 15 137 14 [1,3,11,13,6,0,9,12,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step30112 : Forces 15 137 14 [1,3,11,0,6,13,9,12,10,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step30113 : Forces 15 137 14 [1,3,11,0,6,0,9,12,10,13,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30114 : Forces 15 137 14 [1,3,11,0,6,0,9,12,10,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step20113 : Forces 15 137 13 [1,3,11,0,6,0,9,12,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30111⟩, True.intro⟩, step30112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30113⟩, True.intro⟩, step30114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20114 : Forces 15 137 13 [1,3,11,0,6,0,9,0,10,12,8,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step20115 : Forces 15 137 13 [1,3,11,0,6,0,9,0,10,0,8,12,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d31492e520e4c831478c41852082902),(454,p 0x172d49264a0e3c731458841842082102),(455,p 0x5cb524992838f1cc5162106),(454,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10688 : Forces 15 137 12 [1,3,11,0,6,0,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20111⟩, True.intro⟩, step20112⟩, True.intro⟩, step20113⟩, True.intro⟩, step20114⟩, True.intro⟩, step20115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10689 : Forces 15 137 12 [1,3,0,11,6,0,9,0,10,0,8,0,5,2] [] Required := by
  refine priced 10000 [(857,p 0xe9cc59d31492e520e4c8314398834518828c2),(143,p 0xe9cc5972d49264a0e447314398834518828c2)] ?_
  decide +kernel

theorem step20116 : Forces 15 137 13 [1,3,0,0,6,11,9,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step30115 : Forces 15 137 14 [1,3,12,0,6,11,9,0,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step30116 : Forces 15 137 14 [1,3,12,13,6,11,9,0,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step36026 : Forces 15 137 15 [1,3,12,0,6,11,9,13,10,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36027 : Forces 15 137 15 [1,3,12,14,6,11,9,13,10,0,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step36028 : Forces 15 137 15 [1,3,12,0,6,11,9,13,10,14,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step36029 : Forces 15 137 15 [1,3,12,0,6,11,9,13,10,0,8,14,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step30117 : Forces 15 137 14 [1,3,12,0,6,11,9,13,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step36026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36028⟩, True.intro⟩, step36029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30118 : Forces 15 137 14 [1,3,12,0,6,11,9,0,10,13,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc4972d0714830941478c41862083102),(1,p 0x6318)] ?_
  decide +kernel

theorem step30119 : Forces 15 137 14 [1,3,12,0,6,11,9,0,10,0,8,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step20117 : Forces 15 137 13 [1,3,12,0,6,11,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30117⟩, True.intro⟩, step30118⟩, True.intro⟩, step30119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20118 : Forces 15 137 13 [1,3,0,12,6,11,9,0,10,0,8,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x3a731674e524b9483894184a0a34618830c2),(454,p 0x3a731674c524b9483894184a0a34518828c2),(182,p 0x3a731674c524a948389418420a2c518828c2),(182,p 0x3a731664b524a928388418420a2c518828c2),(182,p 0xe98c597294926420e1c318818c2),(182,p 0x1cc615294926420e1c318818c2)] ?_
  decide +kernel

theorem step20119 : Forces 15 137 13 [1,3,0,0,6,11,9,12,10,0,8,0,5,2] [] Required := by
  refine priced 10003 [(807,p 0x1d398b3a62922d4814a38f34518828c2),(63,p 0xe9cc5992d4914a40f2c518828c2),(248,p 0x74e62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step20120 : Forces 15 137 13 [1,3,0,0,6,11,9,0,10,12,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step20121 : Forces 15 137 13 [1,3,0,0,6,11,9,0,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step10690 : Forces 15 137 12 [1,3,0,0,6,11,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20117⟩, step20118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20119⟩, True.intro⟩, step20120⟩, True.intro⟩, step20121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20122 : Forces 15 137 13 [1,3,0,0,6,0,9,11,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step30120 : Forces 15 137 14 [1,3,12,0,6,0,9,11,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step30121 : Forces 15 137 14 [1,3,12,13,6,0,9,11,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step36030 : Forces 15 137 15 [1,3,12,0,6,13,9,11,10,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36031 : Forces 15 137 15 [1,3,12,14,6,13,9,11,10,0,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step36032 : Forces 15 137 15 [1,3,12,0,6,13,9,11,10,14,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step36033 : Forces 15 137 15 [1,3,12,0,6,13,9,11,10,0,8,14,5,2] [] Required := by
  refine collision 7 9 11 14 21 ?_
  decide +kernel

theorem step30122 : Forces 15 137 14 [1,3,12,0,6,13,9,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step36030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36032⟩, True.intro⟩, step36033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30123 : Forces 15 137 14 [1,3,12,0,6,0,9,11,10,13,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step30124 : Forces 15 137 14 [1,3,12,0,6,0,9,11,10,0,8,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step20123 : Forces 15 137 13 [1,3,12,0,6,0,9,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30121⟩, True.intro⟩, step30122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30123⟩, True.intro⟩, step30124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20124 : Forces 15 137 13 [1,3,0,12,6,0,9,11,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step20125 : Forces 15 137 13 [1,3,0,0,6,12,9,11,10,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step20126 : Forces 15 137 13 [1,3,0,0,6,0,9,11,10,12,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step20127 : Forces 15 137 13 [1,3,0,0,6,0,9,11,10,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step10691 : Forces 15 137 12 [1,3,0,0,6,0,9,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20123⟩, step20124⟩, True.intro⟩, step20125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20126⟩, True.intro⟩, step20127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10692 : Forces 15 137 12 [1,3,0,0,6,0,9,0,10,11,8,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41ca92628f34618830c2),(416,p 0xe9cc58e62873125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step10693 : Forces 15 137 12 [1,3,0,0,6,0,9,0,10,0,8,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a629254a41c990628f2c518828c2),(1,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4807 : Forces 15 137 11 [1,3,0,0,6,0,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10688⟩, step10689⟩, True.intro⟩, step10690⟩, True.intro⟩, step10691⟩, True.intro⟩, step10692⟩, True.intro⟩, step10693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4808 : Forces 15 137 11 [1,3,0,0,6,0,9,0,0,10,8,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x1d398b1cc5195ca41c990628f34518828c2),(645,p 0x1d398b1cc5195ca41c990628f2c518828c2),(322,p 0x18c61321081e318a1c318818c2)] ?_
  decide +kernel

theorem step4809 : Forces 15 137 11 [1,3,0,0,6,0,9,0,0,0,8,10,5,2] [] Required := by
  refine priced 10002 [(455,p 0x7595ca41c990628f34518828c2),(454,p 0x75754941c990628d2c518828c2),(455,p 0x5d54c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step2287 : Forces 15 137 10 [1,3,0,0,6,0,9,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step4802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4803⟩, step4804⟩, True.intro⟩, step4805⟩, True.intro⟩, step4806⟩, step4807⟩, step4808⟩, True.intro⟩, step4809⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
