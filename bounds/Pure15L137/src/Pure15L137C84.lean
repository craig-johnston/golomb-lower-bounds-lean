import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4706 : Forces 15 137 11 [1,3,0,0,6,9,0,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d524e610728f34518828c2),(2,p 0x3aeae5a9255320e60e728d24418820c2),(2,p 0x1d5d529492688e73091c318818c2)] ?_
  decide +kernel

theorem step4707 : Forces 15 137 11 [1,3,10,0,6,9,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(163,p 0x1d75d39492ea92730939478e41862083102),(487,p 0x1d75d31492ea92730939478c41862083102),(82,p 0x1d75d31492a992730939478c41862083102),(81,p 0xeaea94a4934473982108),(244,p 0xeae52944c739c2108),(1382,p 0x657294a2239ce)] ?_
  decide +kernel

theorem step4708 : Forces 15 137 11 [1,3,0,10,6,9,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0x1d75d31492ea92730939441c834618830c2),(577,p 0x1d75d31492ea92730839439c834518828c2),(193,p 0x1d75b2d492aa92730839439c834518828c2)] ?_
  decide +kernel

theorem step4709 : Forces 15 137 11 [1,3,0,0,6,9,10,0,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(204,p 0x1d75d39492e5a0e29061282913c618830c2),(408,p 0x1d75d31492e520e250612828f34618830c2),(102,p 0xebab94a493250710830b1c318818c2),(715,p 0x7595ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step10393 : Forces 15 137 12 [1,3,0,0,6,9,0,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step10394 : Forces 15 137 12 [1,3,11,0,6,9,0,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step10395 : Forces 15 137 12 [1,3,0,11,6,9,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(390,p 0xebae98a48b520a94730939441c834618830c2),(65,p 0xebae98a48b520a92730839439c834618830c2),(389,p 0xebae98a48b520a92730839439c834518828c2),(65,p 0x75d5cb52452904c839839ca34518828c2)] ?_
  decide +kernel

theorem step10396 : Forces 15 137 12 [1,3,0,0,6,9,11,10,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step10397 : Forces 15 137 12 [1,3,0,0,6,9,0,10,8,11,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step19678 : Forces 15 137 13 [1,3,0,0,6,9,0,10,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step19679 : Forces 15 137 13 [1,3,12,0,6,9,0,10,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step19680 : Forces 15 137 13 [1,3,0,12,6,9,0,10,8,0,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step29875 : Forces 15 137 14 [1,3,0,0,6,9,12,10,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step35977 : Forces 15 137 15 [1,3,13,0,6,9,12,10,8,0,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35978 : Forces 15 137 15 [1,3,13,14,6,9,12,10,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step35979 : Forces 15 137 15 [1,3,13,0,6,9,12,10,8,14,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step35980 : Forces 15 137 15 [1,3,13,0,6,9,12,10,8,0,11,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step29876 : Forces 15 137 14 [1,3,13,0,6,9,12,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step35977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35979⟩, True.intro⟩, step35980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29877 : Forces 15 137 14 [1,3,0,13,6,9,12,10,8,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e34518828c2),(2,p 0x3a73165cb524529024418820c2),(2,p 0x398c2a52921c318818c2)] ?_
  decide +kernel

theorem step29878 : Forces 15 137 14 [1,3,0,0,6,9,12,10,8,13,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29879 : Forces 15 137 14 [1,3,0,0,6,9,12,10,8,0,11,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step19681 : Forces 15 137 13 [1,3,0,0,6,9,12,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step29875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29876⟩, step29877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29878⟩, True.intro⟩, step29879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19682 : Forces 15 137 13 [1,3,0,0,6,9,0,10,8,12,11,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step19683 : Forces 15 137 13 [1,3,0,0,6,9,0,10,8,0,11,12,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1d354916a41524e612728f34618830c2),(666,p 0xb94a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step10398 : Forces 15 137 12 [1,3,0,0,6,9,0,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step19678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19679⟩, step19680⟩, True.intro⟩, True.intro⟩, step19681⟩, True.intro⟩, True.intro⟩, step19682⟩, True.intro⟩, step19683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10399 : Forces 15 137 12 [1,3,0,0,6,9,0,10,8,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4710 : Forces 15 137 11 [1,3,0,0,6,9,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10394⟩, step10395⟩, True.intro⟩, True.intro⟩, step10396⟩, True.intro⟩, True.intro⟩, step10397⟩, step10398⟩, step10399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4711 : Forces 15 137 11 [1,3,0,0,6,9,0,0,8,10,0,0,5,2] [] Required := by
  refine priced 10006 [(240,p 0x1d74e5a872d25d528e614729134618830c2),(479,p 0x1d74e5a872d25d524e612728f34618830c2),(119,p 0xeb25ad44d11ce60e72891c318818c2),(300,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step10400 : Forces 15 137 12 [1,3,0,0,6,9,0,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step10401 : Forces 15 137 12 [1,3,11,0,6,9,0,0,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step10402 : Forces 15 137 12 [1,3,0,11,6,9,0,0,8,0,10,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0xe9cc59d31492ea92730939441c834618830c2),(313,p 0xe9cc59d31492ea92730839439c834518828c2),(312,p 0xe9cc59d31492e992730839439c834518828c2),(313,p 0x318c2239ce)] ?_
  decide +kernel

theorem step19684 : Forces 15 137 13 [1,3,0,0,6,9,11,0,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step19685 : Forces 15 137 13 [1,3,12,0,6,9,11,0,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step19686 : Forces 15 137 13 [1,3,0,12,6,9,11,0,8,0,10,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x3a731674e524b9483894184a0a34618830c2),(454,p 0x3a731674c524b9483894184a0a34518828c2),(182,p 0x3a731674c524a948389418420a2c518828c2),(182,p 0x3a731664b524a928388418420a2c518828c2),(182,p 0xe98c597294926420e1c318818c2),(182,p 0x1cc615294926420e1c318818c2)] ?_
  decide +kernel

theorem step19687 : Forces 15 137 13 [1,3,0,0,6,9,11,12,8,0,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step19688 : Forces 15 137 13 [1,3,0,0,6,9,11,0,8,12,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step19689 : Forces 15 137 13 [1,3,0,0,6,9,11,0,8,0,10,12,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d39492e520e250612828f3c618830c2),(1,p 0x5ca524992838b1c318818c2)] ?_
  decide +kernel

theorem step10403 : Forces 15 137 12 [1,3,0,0,6,9,11,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19685⟩, step19686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19687⟩, True.intro⟩, step19688⟩, True.intro⟩, step19689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19690 : Forces 15 137 13 [1,3,0,0,6,9,0,11,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step19691 : Forces 15 137 13 [1,3,12,0,6,9,0,11,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step19692 : Forces 15 137 13 [1,3,0,12,6,9,0,11,8,0,10,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step29880 : Forces 15 137 14 [1,3,0,0,6,9,12,11,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step35981 : Forces 15 137 15 [1,3,13,0,6,9,12,11,8,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35982 : Forces 15 137 15 [1,3,13,14,6,9,12,11,8,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step35983 : Forces 15 137 15 [1,3,13,0,6,9,12,11,8,14,10,0,5,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step35984 : Forces 15 137 15 [1,3,13,0,6,9,12,11,8,0,10,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step29881 : Forces 15 137 14 [1,3,13,0,6,9,12,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step35981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35983⟩, True.intro⟩, step35984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29882 : Forces 15 137 14 [1,3,0,13,6,9,12,11,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step29883 : Forces 15 137 14 [1,3,0,0,6,9,12,11,8,13,10,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step29884 : Forces 15 137 14 [1,3,0,0,6,9,12,11,8,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step19693 : Forces 15 137 13 [1,3,0,0,6,9,12,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29881⟩, step29882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29883⟩, True.intro⟩, step29884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19694 : Forces 15 137 13 [1,3,0,0,6,9,0,11,8,12,10,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step19695 : Forces 15 137 13 [1,3,0,0,6,9,0,11,8,0,10,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10404 : Forces 15 137 12 [1,3,0,0,6,9,0,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19691⟩, step19692⟩, True.intro⟩, True.intro⟩, step19693⟩, True.intro⟩, True.intro⟩, step19694⟩, True.intro⟩, step19695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10405 : Forces 15 137 12 [1,3,0,0,6,9,0,0,8,11,10,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cc58e62873125d524e612728f34618830c2),(370,p 0x398c2688e73091c318818c2)] ?_
  decide +kernel

theorem step10406 : Forces 15 137 12 [1,3,0,0,6,9,0,0,8,0,10,11,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a72925d524e612729134618830c2),(1,p 0x2e52924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step4712 : Forces 15 137 11 [1,3,0,0,6,9,0,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step10400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10401⟩, step10402⟩, True.intro⟩, True.intro⟩, step10403⟩, step10404⟩, True.intro⟩, step10405⟩, True.intro⟩, step10406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4713 : Forces 15 137 11 [1,3,0,0,6,9,0,0,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 11 13 15 ?_
  decide +kernel

theorem step2268 : Forces 15 137 10 [1,3,0,0,6,9,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4707⟩, step4708⟩, True.intro⟩, True.intro⟩, step4709⟩, step4710⟩, True.intro⟩, step4711⟩, step4712⟩, step4713⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
